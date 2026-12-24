# Test vectors for SHRINCS verifiers

[`verify.csv`](verify.csv) has 156 vectors for version 0.2.0 of SHRINCS: 66 valid and 90 invalid. It needs none of the code here. [Chapter 14](../../14-testing.md) explains how the vectors are built.

| Column | Contents |
|---|---|
| `pubkey`, `message`, `ctx`, `signature` | The verifier's inputs in hexadecimal, named as in the specification's own vectors |
| `result` | `TRUE` if the verifier must accept, and `FALSE` if it must reject |
| `comment` | What the row tests |

Some invalid rows have fields of the wrong length, so a test harness should pass each field on as it is. [`verify_long.csv`](verify_long.csv) adds ten rows that each have a field of $2^{16}$ bytes or more. Reading them with Python's CSV reader requires raising `csv.field_size_limit`.

The programs here make the vectors and measure them. Both Python verifiers, the reference one and [ours](../shrincs/shrincs.py), agree with every row.

| Program | What it does |
|---|---|
| `generate.py` | Writes both files, and checks every row against a Python verifier |
| `verify.c` | A verifier in C |
| `faults.py` | Plants faults in `verify.c` and in either Python verifier, counts those that `verify.csv` catches, and explains why each of the rest passes. `faults.out` covers the reference and `faults_own.out` ours. |
| `wider.py` | Makes other kinds of change to `verify.c`, and gives reasons in the same way |
| `changes.py` | Generates the automatic changes to the C and Python verifiers, which `faults.py` and `wider.py` run against several sets of tests |
| `fuzz.py` | Compares `verify.c`, under AddressSanitizer and UndefinedBehaviorSanitizer, with either Python verifier on 40,000 random inputs |
| `fuzz.c` | A target for libFuzzer |
