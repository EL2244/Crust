# Mutation testing of the translated crates

mutate.py changes the Rust of the library's translated crates, in one place at a time, and records whether the proofs and the tests detect the change. Mutants from gen/, which parses and prints Rust with the crates syn and quote, alter one operator, constant, condition, statement, cast, match arm, variant, named constant, field, parameter, argument or called function, also inside the bodies of `avx2!` and `avx512!`. Mutants from cargo-mutants alter a function body. The file `hand` holds mutants written by hand. Charon and Aeneas translate each mutant. Its translation replaces the original's, and the theorems that mention the item or its callers are rechecked.

`tools/mutate/mutate.py all` runs for days on one core when started from scratch. The work can be split by giving the step `list` a shard `I/N`; `proofs`, `refused` and `tests` then work on that shard, and `merge` and `report` follow. Verdicts can be reused. With `MUT_FROM` set to the folder of an earlier run, `list` keeps the verdicts of the items that differ in comments at most. In the folder of a finished run, `renew` drops the verdicts that depend on changed proofs and `again` drops all that Lean reached; `proofs` then tries first the theorem that refused a mutant before.

## Results

The results are in results/mutate of the note. items.tsv gives every mutant that compiles two letters, one for the proofs followed by one for the tests. open.tsv collects the mutants marked S, U, L or k, plus those marked K that escape all tests.

| Proofs | Meaning |
|---|---|
| K | breaks the proof of a lemma under a claim or a coverage list, in some cases through a resource limit |
| L | breaks only a leakage theorem |
| k | breaks only a theorem that no claim or coverage list uses |
| R | the translation is refused |
| = | the translation is identical to the original's |
| S, U | survives; U means that no claim or coverage list depends on the item |

| Tests | Meaning |
|---|---|
| E | the result for some input at an entry point changes (fast_* cases of tools/cosim, API tests, known answers) |
| C, T | detected by another case of tools/cosim, whose results vectors/cases.txt stores, or by a test of one function or module |
| - | detected by no test of the selection (cosim, tests under 6 s, those of the translated crates under 30 s and of the applications under 90 s, known answers of two suites) |
| 0 | no test runs the item |
| n | not tested (R) |
| X | a constant that fails to compile in place; excluded from the counts |

`report` fails if
- the file `equivalent` gives no reason for a mutant marked S, U, L or k, or gives one that starts with "tested" for a mutant marked neither E nor T;
- a test distinguishes a mutant marked = from the original;
- the file `missed` gives no reason for a mutant marked K that escapes all tests. These reasons begin with one of [the shared tool's classes](../../../../tools/mutate/README.md#mutants-survivorstxt).

If a file's proofs cannot be checked this way even for the unchanged item, the file is excluded for that item; this can only lower a mutant's mark. Mutants marked KE or KC both break a proof and behave differently on some input. The operator `?`, local variables and types are not mutated. The constants of code/core are tested against params/suites.json, known answers and their stored values. Section 6 of [SOUNDNESS.md](../../SOUNDNESS.md#planted-faults-and-mutation) describes what else the mutants omit and what a refusal shows.

## Flaws in the token client and the hosts

`tokens.py` plants known flaws in a copy of the token client and checks that the attack tests named for each flaw fail while that flaw is present. `host.py` does the same with faults in code/sylvanite and its examples, which mutate.py leaves out, and a few in code/tokens. Their records are results/mutants-hand-tokens.txt and mutants-hand-hosts.txt.

Generated mutants of code/sylvanite, ct, reduce and wasm run against the tests through [the shared tool](../../../../tools/mutate/README.md). The sets are named in mutants.toml. For every mutant that the tests miss, mutants-survivors.txt records why.

## Changes with traces made again

mutate.py keeps the traces of the original. `traces.py` changes the translated code or lean/Meta/Instrument.lean in one place, builds traces and simulators again, and checks that the named proof on leakage fails; results/mutate/traces.tsv has the outcome.
