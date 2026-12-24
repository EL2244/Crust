# Mutation testing of the definitions under the claims

These tests look for clauses that no proof uses, and that may therefore have no effect, in the Lean definitions under the claims (the theorems of [SOUNDNESS.md](../../SOUNDNESS.md)). Each mutant in the `*.mut` files alters a definition under a claim or under a theorem of lean/Sylvanite/Witness (instances of premises, attacks on weakened schemes), and run.py recompiles everything downstream of it. Mutants exist for some of the definitions only, and most of the modules in results/reading.md have none. Changes to translated Rust whose leakage traces are derived again are handled by [tools/mutate/traces.py](../mutate/traces.py).

The header of run.py documents the format of mutants. results/mutate-spec.tsv of the note has a row for every mutant; among the failed proofs in a row, "(missing)" marks a generated theorem that the mutant keeps from being generated.

If a proof under a claim or under such a theorem fails, the mutant is *killed*, and if all affected files compile, it *survives*. A kill shows only that some proof uses the definition, since the run stops at the first failure, whose cause may be a resource limit or a missing name. Even a mutant whose only listed failure is `witness` may break claims.

A mutant marked *weaker* makes a claim say less, so the proofs of that claim may pass as before or be repaired in a few lines. Such a mutant is refused by a *control*, a theorem of Witness/ whose name follows `?` in the mutant. A control is an attack that wins the security game, an object satisfying a premise, a bound evaluated at small counts or a statement of the single clause. The table's last column gives the name of the control whenever that control's proof fails; without one, only reading guards the clause.

Mutants marked `$` change a parameter and skip the files that relate to translated code, and with them all claims. Some mutants contain hand-written repairs (`~`). Lines beginning with `!` record an assessment of the mutant that tools do not check.
