(*  Author:  Daniel Matichuk, Galois *)

theory Unfold_Consts
imports Main
begin

ML\<open>                 
signature UNFOLD_CONSTS =
sig
  val get_defs : theory -> (string * typ) -> thm list 
  val unfold_consts_tac : Proof.context -> (string * typ) list -> int -> tactic
end

structure Unfold_Consts : UNFOLD_CONSTS =
struct

fun unoverloaded_const thy (nm,T) = 
  let val nm' = Axclass.unoverload_const thy (nm,T)
  in if nm = nm' then NONE else SOME (nm',T) end

fun dest_def t = case try Logic.dest_equals t of
  SOME (t',_) => SOME (Term.head_of t')
| NONE => NONE

fun get_defs thy (nm,T) =
  let
    val defs = Theory.defs_of thy
    val specs = Defs.specifications_of defs (Defs.Const,nm)
    
    fun get_of_spec spec = case try (Thm.axiom thy o the o #def) spec of
       SOME def => (case dest_def (Thm.concl_of def) of
          SOME (Const(nm',T')) => if nm = nm' andalso 
            (Type.could_match (T,T')) then SOME (T', def) else NONE
         | _ => NONE)
     | NONE => NONE

    val def_thms = map_filter get_of_spec specs

    val unoverloads = map_filter (fn (T', _) => unoverloaded_const thy (nm,T')) def_thms
    val unoverload_thms = List.concat (map (get_defs thy) unoverloads)

  in (map snd def_thms) @ unoverload_thms end

fun unfold_consts_tac ctxt consts i = 
  let
    val def_thms = List.concat (map (get_defs (Proof_Context.theory_of ctxt)) consts)
  in if List.null def_thms then no_tac else
     CHANGED (Raw_Simplifier.rewrite_goal_tac ctxt def_thms i) 
  end
end
\<close>

method_setup unfold_consts = \<open>
let
  fun const_of_term ctxt (Const(nm,T)) = (nm,Logic.varifyT_global T)
    | const_of_term ctxt t = error ("Not a proper const: " ^ Syntax.string_of_term ctxt t)

in 
Scan.repeat (Args.term) >> (fn ts => fn ctxt =>
   SIMPLE_METHOD (HEADGOAL (Unfold_Consts.unfold_consts_tac ctxt (map (const_of_term ctxt) ts))))
end\<close>
  \<open>Unfold constants using their primitive definition\<close>

end