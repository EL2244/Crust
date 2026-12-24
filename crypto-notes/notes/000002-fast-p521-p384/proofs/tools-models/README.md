# Generators for NistP/Models

These programs write rules for the [checker](../NistP/Models/Link/README.md) in `NistP/Models/Link`, which shows that a list of field operations computes the multiple of a point for every scalar not listed as exceptional. In [this note](../../README.md) on P-384 and P-521, one such list is made up of the steps read from the assembly of a P-521 [routine](../NistP/Routines/README.md). Each rule describes what a formula or a lemma does to points and comes with its proof, which Lean checks. Python 3 is all the generators require.

* `gen_spec.py` builds `NistP/Models/Specs` from the theorems listed in `rules.txt`.
* `at_scale.py` restates the rule for a table of 32 multiples, and `NistP/Models/P521Ifma256/scaled.py` restates the theorem on the tables for paired windows, for a point with a denominator.

`sh NistP/Models/Specs/regen.sh` runs all three.
