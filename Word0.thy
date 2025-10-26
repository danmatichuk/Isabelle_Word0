(*  Author:  Daniel Matichuk, Galois *)

theory Word0
  imports "Word_Lib.Word_Lib_Sumo" Unfold_Consts
begin

class semiring_bit_operations0 = one + plus + zero + minus + times + divide + modulo + dvd + power

instance semiring_bit_operations < semiring_bit_operations0
  by standard

text \<open>We effectively move the signature functions from @{class semiring_bit_operations} to
@{class semiring_bit_operations0}, which has no assumptions. This is in line with similar classes
(e.g. @{class plus}), where assumptions are only added in sub-classes.\<close>

setup
\<open>
let 
 val constraints = 
   [(@{const_name bit}, @{typ "'a :: semiring_bit_operations0 \<Rightarrow> nat \<Rightarrow> bool "})
   ,(@{const_name "and"}, @{typ "'a \<Rightarrow> 'a \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name "or"}, @{typ "'a \<Rightarrow> 'a \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name "xor"}, @{typ "'a \<Rightarrow> 'a \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name "mask"}, @{typ "nat \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name semiring_bit_operations_class.set_bit}, @{typ "nat \<Rightarrow> 'a \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name unset_bit}, @{typ "nat \<Rightarrow> 'a \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name flip_bit}, @{typ "nat \<Rightarrow> 'a \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name push_bit}, @{typ "nat \<Rightarrow> 'a \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name drop_bit}, @{typ "nat \<Rightarrow> 'a \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name take_bit}, @{typ "nat \<Rightarrow> 'a \<Rightarrow> 'a :: semiring_bit_operations0"})]
   @
   (* Weaken constraints on constants defined in classes
      to instead only require the operations used in the definition. *)
   [(@{const_name shiftl}, @{typ "'a \<Rightarrow> nat \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name shiftr}, @{typ "'a \<Rightarrow> nat \<Rightarrow> 'a :: semiring_bit_operations0"})
   ,(@{const_name unsigned}, @{typ "'a::len0 word \<Rightarrow> 'b :: {one,plus,zero}"})
   ,(@{const_name of_nat}, @{typ "nat \<Rightarrow> 'a :: {one,plus,zero}"})
   ,(@{const_name Word.of_nat}, @{typ "nat \<Rightarrow> 'a :: len0 word"})
   ,(@{const_name Word.of_int}, @{typ "int \<Rightarrow> 'a :: len0 word"})
   ,(@{const_name of_bool}, @{typ "bool \<Rightarrow> 'a :: {zero,one}"})
   ]
in fold (fn (nm,tp) => Sign.add_const_constraint (nm, SOME tp)) constraints end
\<close>

lemma shiftl_def: "a << n = push_bit n a"
  apply (unfold_consts shiftl semiring_bit_operations.shiftl)
  by simp

lemma shiftr_def: "a >> n = drop_bit n a"
  apply (unfold_consts shiftr semiring_bit_operations.shiftr)
  by simp

lemma of_nat_def: "of_nat \<equiv> (\<lambda>n. ((+) 1 ^^ n) 0)"
  apply (unfold_consts of_nat semiring_1.of_nat)
  by simp

lemma of_bool_def: "of_bool p = (if p then 1 else 0)"
  apply (unfold_consts of_bool zero_neq_one.of_bool)
  by simp

instance word :: (len0) "{zero,one,power,plus,times,minus,uminus,divide,ord,modulo,power}"
  by standard

instance word :: (len0) "semiring_bit_operations0"
  by standard

lemma pcr_word_def2: "pcr_word x y \<equiv> Word.Word x = y"
  unfolding cr_word_def pcr_word_def
  by (simp add: relcompp_apply)

context includes lifting_syntax 
  fixes a_it :: "'a::len0 itself"
  notes rel_funI[intro!] 
        word.abs_eq_iff[simp]
begin

private abbreviation (input) pcr_word :: "int \<Rightarrow> 'a word \<Rightarrow> bool" where
  "pcr_word \<equiv> Word.pcr_word"

private abbreviation (input) Word :: "int \<Rightarrow> 'a word" where
  "Word \<equiv> Word.Word"

private abbreviation (input) rep :: "'a word \<Rightarrow> int" where
  "rep \<equiv> Word.rep"

lemma take_bit_Word_rep[simp]:
  "take_bit LENGTH('a) (rep (Word j)) = take_bit LENGTH('a) j"
  unfolding Word.Word_def Word.rep_def
  apply (unfold_consts quot_type.abs quot_type.rep)
  apply (subst word.Abs_word_inverse)
   apply clarsimp
   apply fastforce
  by (metis (mono_tags, lifting) mem_Collect_eq
      someI)


lemma lift_word_op:
  assumes A:"\<And>a b. take_bit LENGTH('a) (f (take_bit LENGTH('a) a) (take_bit LENGTH('a) b)) = take_bit LENGTH('a) (f a b)"
  shows "(pcr_word  ===> pcr_word ===> pcr_word ) f ((rep ---> rep ---> Word) f)"
  apply (auto simp: pcr_word_def2)
  by (metis assms take_bit_Word_rep)

lemma zero_word_def: "0 \<equiv> Word.Word 0"
  apply (unfold_consts "0 :: 'a word")
  by simp

lemma zero_word_transfer[transfer_rule]: "pcr_word 0 0"
  unfolding zero_word_def
  by (simp add: pcr_word_def2)

lemma one_word_def: "1 \<equiv> Word 1"
  apply (unfold_consts "1 :: 'a word")
  by simp

lemma one_word_transfer[transfer_rule]: "pcr_word 1 1"
  unfolding one_word_def
  by (simp add: pcr_word_def2)

lemma plus_word_def: "(+) \<equiv> map_fun rep (map_fun rep Word) (+)"
  apply (unfold_consts "(+) :: 'a word \<Rightarrow> 'a word \<Rightarrow> 'a word")
  by simp

lemma plus_word_transfer[transfer_rule]:
  "(pcr_word ===> pcr_word ===> pcr_word) (+) (+)"
  unfolding plus_word_def
  apply (rule lift_word_op)
  by (rule take_bit_add)

lemma minus_word_def: "(-) \<equiv> map_fun rep (map_fun rep Word) (-)"
  apply (unfold_consts "(-)")
  by simp

lemma minus_word_transfer[transfer_rule]:
  "(pcr_word ===> pcr_word ===> pcr_word) (-) (-)"
  unfolding minus_word_def
  apply (rule lift_word_op)
  by (simp add: take_bit_diff)

lemma times_word_def: "(*) \<equiv> map_fun rep (map_fun rep Word) (*)"
  apply (unfold_consts "(*)")
  by simp

lemma times_word_transfer[transfer_rule]:
  "(pcr_word ===> pcr_word ===> pcr_word) (*) (*)"
  unfolding times_word_def
  apply (rule lift_word_op)
  by (rule take_bit_mult)

lemma divide_word_def: "(div) \<equiv> map_fun rep (map_fun rep Word) 
       (\<lambda>a b. take_bit LENGTH('a) a div take_bit LENGTH('a) b)"
  apply (unfold_consts "(div) :: 'a word \<Rightarrow> 'a word \<Rightarrow> 'a word")
  by simp

lemma divide_word_transfer[transfer_rule]:
  "(pcr_word ===> pcr_word ===> pcr_word) 
      (\<lambda>x y. (take_bit LENGTH('a) x) div (take_bit LENGTH('a) y)) (div)"
  unfolding divide_word_def
  apply (rule lift_word_op)
  by simp

lemma modulo_word_def: "(mod) \<equiv> map_fun rep (map_fun rep Word) 
       (\<lambda>a b. take_bit LENGTH('a) a mod take_bit LENGTH('a) b)"
  apply (unfold_consts "(mod)")
  by simp

lemma modulo_word_transfer[transfer_rule]:
  "(pcr_word ===> pcr_word ===> pcr_word) 
      (\<lambda>x y. (take_bit LENGTH('a) x) mod (take_bit LENGTH('a) y)) (mod)"
  unfolding modulo_word_def
  apply (rule lift_word_op)
  by simp

lemma unsigned_def: "unsigned \<equiv> 
  (rep ---> id) (of_nat \<circ> nat \<circ> take_bit LENGTH('a::len0))"
  apply (unfold_consts unsigned of_nat semiring_1.unsigned semiring_1.of_nat)
  by simp

lemma unsigned_transfer[transfer_rule]:
  "(pcr_word ===> (=)) (of_nat \<circ> nat \<circ> take_bit LENGTH('a)) (unsigned)"
  unfolding unsigned_def of_nat_def
  by (auto simp: pcr_word_def2)

lemma less_word_def: "(<) \<equiv> (rep ---> rep ---> id) 
   (\<lambda>a b. take_bit LENGTH('a) a < take_bit LENGTH('a) b)"
  apply (unfold_consts "(<)")
  by simp

lemma less_word_transfer[transfer_rule]:
  "(pcr_word ===> pcr_word ===> (=)) (\<lambda>a b. take_bit LENGTH('a) a < take_bit LENGTH('a) b) (<)"
  unfolding less_word_def
  by (auto simp: pcr_word_def2)

lemma less_eq_word_def: "(\<le>) \<equiv> (rep ---> rep ---> id) 
   (\<lambda>a b. take_bit LENGTH('a) a \<le> take_bit LENGTH('a) b)"
  apply (unfold_consts "(\<le>)")
  by simp

lemma less_eq_word_transfer[transfer_rule]:
  "(pcr_word ===> pcr_word ===> (=)) (\<lambda>a b. take_bit LENGTH('a) a \<le> take_bit LENGTH('a) b) (\<le>)"
  unfolding less_eq_word_def
  by (auto simp: pcr_word_def2)

lemma take_bit_word_def: 
  "take_bit \<equiv> map_fun id (map_fun rep Word) (\<lambda>n. take_bit (min LENGTH('a) n))"
  apply (unfold_consts take_bit)
  by simp

lemma take_bit_word_transfer[transfer_rule]: 
  "((=) ===> pcr_word ===> pcr_word) (\<lambda>n. take_bit (min LENGTH('a) n)) (take_bit)"
  unfolding take_bit_word_def
  apply (clarsimp simp: pcr_word_def2)
  by (metis min.commute take_bit_Word_rep take_bit_take_bit)

lemma push_bit_word_def: 
  "push_bit \<equiv> map_fun id (map_fun rep Word) push_bit"
  apply (unfold_consts push_bit)
  by simp

lemma push_bit_word_transfer[transfer_rule]: 
  "((=) ===> pcr_word ===> pcr_word) push_bit push_bit"
  unfolding push_bit_word_def
  apply (clarsimp simp: pcr_word_def2)
  by (metis bintrunc_shiftl diff_le_self take_bit_Word_rep
      take_bit_tightened)

lemma drop_bit_word_def: 
  "drop_bit \<equiv> map_fun id (map_fun rep Word) (\<lambda>n. drop_bit n \<circ> take_bit LENGTH('a))"
  apply (unfold_consts drop_bit)
  by simp

lemma drop_bit_word_transfer[transfer_rule]: 
  "((=) ===> pcr_word ===> pcr_word) (\<lambda>n. drop_bit n \<circ> take_bit LENGTH('a)) drop_bit"
  unfolding drop_bit_word_def
  by (clarsimp simp: pcr_word_def2)

lemma shiftl_word_transfer[transfer_rule]:
  "(pcr_word ===> (=) ===> pcr_word) (\<lambda>k n. push_bit n k) (<<)"
  unfolding shiftl_def
  by transfer_prover

lemma shiftr_word_transfer[transfer_rule]:
  "(pcr_word ===> (=) ===> pcr_word) (\<lambda>k n. drop_bit n (take_bit LENGTH('a) k)) (>>)"
  unfolding shiftr_def 
  apply (clarsimp simp: pcr_word_def2)
  apply transfer
  by simp

lemma bit_word_def:
  "(!!) \<equiv> (rep ---> id) (\<lambda>k n. n < LENGTH('a) \<and> k !! n)"
  apply (unfold_consts bit)
  by simp


lemma bit_word_transfer[transfer_rule]:
  "(pcr_word ===> (=)) (\<lambda>k n. n < LENGTH('a) \<and> k !! n) (!!)"
  unfolding bit_word_def 
  apply (clarsimp simp: pcr_word_def2)
  by (metis bit_take_bit_iff take_bit_Word_rep)

lemma set_bit_word_def:
  "semiring_bit_operations_class.set_bit \<equiv>
    (id ---> rep ---> Word) semiring_bit_operations_class.set_bit"
  apply (unfold_consts semiring_bit_operations_class.set_bit)
  by simp

lemma set_bit_word_transfer[transfer_rule]:
  "((=) ===> pcr_word ===> pcr_word)
 semiring_bit_operations_class.set_bit semiring_bit_operations_class.set_bit"
  unfolding set_bit_word_def
  apply (clarsimp simp: pcr_word_def2)
  by (simp add: take_bit_set_bit_eq)

lemma unset_bit_word_def:
  "unset_bit \<equiv>
    (id ---> rep ---> Word) unset_bit"
  apply (unfold_consts unset_bit)
  by simp

lemma unset_bit_word_transfer[transfer_rule]:
  "((=) ===> pcr_word ===> pcr_word)
   unset_bit unset_bit"
  unfolding unset_bit_word_def
  apply (clarsimp simp: pcr_word_def2)
  by (simp add: take_bit_unset_bit_eq)

lemma flip_bit_word_def:
  "flip_bit \<equiv>
    (id ---> rep ---> Word) flip_bit"
  apply (unfold_consts flip_bit)
  by simp

lemma flip_bit_word_transfer[transfer_rule]:
  "((=) ===> pcr_word ===> pcr_word)
   flip_bit flip_bit"
  unfolding flip_bit_word_def
  apply (clarsimp simp: pcr_word_def2)
  by (simp add: take_bit_flip_bit_eq)


lemma and_word_def: "(AND) \<equiv> (rep ---> rep ---> Word) (AND)"
  apply (unfold_consts "(AND)")
  by simp

lemma and_word_transfer[transfer_rule]:
  "(pcr_word ===> pcr_word ===> pcr_word) (AND) (AND)"
  unfolding and_word_def
  apply (rule lift_word_op)
  by simp

lemma or_word_def: "(OR) \<equiv> (rep ---> rep ---> Word) (OR)"
  apply (unfold_consts "(OR)")
  by simp

lemma or_word_transfer[transfer_rule]:
  "(pcr_word ===> pcr_word ===> pcr_word) (OR) (OR)"
  unfolding or_word_def
  apply (rule lift_word_op)
  by simp

lemma xor_word_def: "(XOR) \<equiv> (rep ---> rep ---> Word) (XOR)"
  apply (unfold_consts "(XOR)")
  by simp

lemma xor_word_transfer[transfer_rule]:
  "(pcr_word ===> pcr_word ===> pcr_word) (XOR) (XOR)"
  unfolding xor_word_def
  apply (rule lift_word_op)
  by simp

lemma mask_word_def: "mask \<equiv> (id ---> Word) mask"
  apply (unfold_consts mask)
  by simp

lemma mask_word_transfer[transfer_rule]:
  "((=) ===> pcr_word) mask mask"
  unfolding mask_word_def
  by (clarsimp simp: pcr_word_def2)

lemma Word_of_nat_def:
  "Word.of_nat \<equiv> (id ---> Word) (int \<circ> take_bit LENGTH('a))"
  apply (unfold_consts "Word.of_nat")
  by simp

lemma of_nat_transfer[transfer_rule]:
  "((=) ===> pcr_word) (int \<circ> take_bit LENGTH('a)) Word.of_nat"
  unfolding Word_of_nat_def
  by (clarsimp simp: pcr_word_def2)


lemma Word_of_int_def:
  "Word.of_int \<equiv> (id ---> Word) (take_bit LENGTH('a))"
  apply (unfold_consts "Word.of_int")
  by simp

lemma of_int_transfer[transfer_rule]:
  "((=) ===> pcr_word) (take_bit LENGTH('a)) Word.of_int"
  unfolding Word_of_int_def
  by (clarsimp simp: pcr_word_def2)

lemma of_bool_word_transfer[transfer_rule]:
  "((=) ===> pcr_word) of_bool of_bool"
  unfolding of_bool_def
  by transfer_prover

end

instance word :: (len0) semigroup_add
  apply standard
  apply transfer
  by (simp add: ab_semigroup_add_class.add_ac(1))

instance word :: (len0) semiring
  apply (standard;transfer)
     apply (simp add: add.commute)
    apply (simp add: mult.assoc)
   apply (simp add: distrib_right)
  by (simp add: distrib_left)
 
instance word :: (len0) mult_zero
  by (standard;transfer;simp)

instance word :: (len0) linorder
  by (standard;transfer;fastforce)

instance word :: (len0) monoid_add
  by (standard;transfer;fastforce)

instance word :: (len0) semiring_0
  by (standard;transfer;fastforce)

instance word :: (len0) cancel_semigroup_add
  apply standard
   apply transfer
  subgoal by (metis add.commute add_diff_eq diff_add_cancel
      take_bit_diff)
  apply transfer
  by (metis add.commute add_diff_eq diff_add_cancel
      take_bit_diff)

instance word :: (len0) semiring_0_cancel
  by (standard;transfer;simp add: diff_diff_eq)

instance word :: (len0) comm_semiring
  by (standard;transfer;simp add: mult.commute int_distrib)

instance word :: (len0) comm_semiring_0_cancel
  by (standard;transfer;simp add: mult.commute int_distrib)

instance word :: (len0) monoid_mult
  by (standard;transfer;simp add: mult.commute int_distrib)

end