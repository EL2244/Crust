# Testing the Verus specification

Verus proves that the code meets its specification without executing the specification, and `rustc` drops it from the build. To test it, [verus.py](verus.py) turns the `spec fn` definitions in the files of [code/src](../../code/src) that it lists into Python functions, and [test_answers.py](test_answers.py) runs them on independently obtained values:

- AES on the FIPS 197 examples, and SHAKE against Python's `hashlib`;
- the sampler on every one of the 65,536 words against Table 4 of the [FrodoKEM draft](https://datatracker.ietf.org/doc/draft-longa-cfrg-frodokem/), and the sizes against Table 6 of the same draft;
- the encodings and the matrix operations against plain integers and strings;
- key generation, encapsulation, decapsulation and rejection on the first of Botan's [known answers](../../code/tests/vectors/README.md) for each of the twelve sets ([frodo.txt](../../code/tests/vectors/frodo.txt));
- the statements about the assembly routines on a small matrix, each statement accepting the output of plain loops and rejecting it once a byte that the statement covers is changed.

The lemmas in [math/correct.rs](../../code/src/frodo/math/correct.rs) have their `requires` and `ensures` translated likewise. The noise hypothesis of the correctness lemma ([C9](../../SOUNDNESS.md#rust-code)) is satisfied in all twelve cases, and the test prints the largest noise entry next to the margin, the bound in that hypothesis. The tests exercise both branches of the lemma on implicit rejection (C10). Removing the re-encryption check from decapsulation, or removing either half of it, makes that lemma fail, and a decapsulation that always rejects violates correctness.

[test_lemmas.py](test_lemmas.py) exercises cases beyond the reach of the draft's parameters. Taking q = 2¹⁰ and n = 8 or 16 puts the noise on both sides of the margin, and decapsulation is correct if and only if it falls inside. When messages are one byte long, the search for an encapsulation that produces a ciphertext is exhaustive.

```
python3 -m unittest discover -s tools/spec
```

The whole-operation and lemma tests call `hashlib` for SHAKE, and use AES from the `cryptography` package when it is installed. Setting `SPEC_ALONE=1` switches them to the specification's definitions. Parameter sets can be selected by name with `SPEC_SETS`, a regular expression.
