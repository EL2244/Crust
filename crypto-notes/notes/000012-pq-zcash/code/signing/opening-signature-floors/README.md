# Scripts for the lower bounds on openings, one-time signatures and unions

These scripts compute and check the tables in section F of [the lower bounds](../../../notes/signing/opening-signature-floors.md). They need Python with numpy, scipy and mpmath. Run each from this folder. The output of `NAME.py` is stored in `NAME.out`.

Three searches look for parameters that meet the conditions of the theorems. They run over grids in double precision, so an entry need not be the best that its theorem allows, and they save the parameters of each entry. A negative length or slack in their output means that the search did not obtain that entry.

| Search | What it finds | Parameters |
|-|-|-|
| [opening_floors.py](opening_floors.py) | The longest proofs that Theorem 1 rules out, the longest signatures that Theorem 5 rules out, and the lengths of the subset scheme. It ends by evaluating Corollary 2 on a grid, for comparison with the constants of Corollary 3. | [openings.json](openings.json) |
| [union_floors.py](union_floors.py) | The calls needed to check a union, by Theorem 6. | [unions.json](unions.json) |
| [advice_floors.py](advice_floors.py) | The longest advice that Theorem 7 rules out. | [advice.json](advice.json) |

[value_array.c](value_array.c) tunes the shares and exponents of the value arrays in Theorem 6. Build it before running `union_floors.py`:

    cc -O2 -shared -fPIC -o value_array.so value_array.c -lm

[check_entries.py](check_entries.py) reads the three files of parameters and, for each entry, checks every condition of the theorem behind it, with integers, fractions and 200-bit intervals. It bounds binomial tails by finite sums with a geometric remainder. It builds each value array from below, using the convexity of the recursion in $I$, and bounds the chance of too many retries by a series of positive terms. It takes about a minute of processor time.

[further_cases.py](further_cases.py) computes the figures of section F that its tables do not give: Theorems 1 and 5 with steering rounds and against a claim of $T^2/2^{128}$, the lengths that Corollary 2 rules out for the polynomial, and the subset scheme at other lengths. It checks each positive length in 200-bit intervals itself.

[inequalities.py](inequalities.py) uses interval arithmetic to prove conditions (HC) and (F) for the pairs that `check_entries.py` gives it. Run alone, it checks (F) for the pairs of Lemma 5(d). Its last pair, $(2.0039, 0.1)$, lies just below $(2.004, 0.1)$, and fails.

Three further scripts test steps of the proofs by full enumeration over tiny oracles: [toy_flags.py](toy_flags.py) for flags and naming, [toy_retry.py](toy_retry.py) for the retry and the ratio between the tilted and nominal processes, and [toy_budgets.py](toy_budgets.py) for Lemma 7.
