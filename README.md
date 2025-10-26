# Zero-length words from HOL-Library.Word

This is a post-hoc extension of the word type from HOL-Library.Word to support zero-length words. It requires
a single change to `src/HOL/Library/Word.thy`: relaxing the class constraint on the `quotient_type` command
(line 24) to `len0` instead of `len`.

With this change, we can prove that most of the existing properties for nonzero-length words also hold on
zero-length words. This requires retrieving the underlying foundational axioms for any existing definitions 
(rather than via the normally-accessible theorems), which do not have any class constraints.

## Unconstrain_Consts.thy

Provides a proof method that will unfold constants using their definitional axioms. Notably this does not
introduce any additional axioms, but uses theorems that are not typically accessed.
Constants given as arguments may be given type constraints, which will constrain the unfolding to only
matching constants in the goal.

TODO: This is not properly localized: any free type variables in provided signatures are generalized into schematics,
regardless of the local context.

## Word0.thy

Provides an alternative class `semiring_bit_operations0` and "moves" the existing word definitions into this class
by relaxing their type constraints (i.e. `len` to `len0`, `zero_neq_one` to `{one,zero}`, etc). 
Using the `unconstrain_consts` method, their definitions are re-proven with this relaxed signatures, as well as
their normal transfer rules.
