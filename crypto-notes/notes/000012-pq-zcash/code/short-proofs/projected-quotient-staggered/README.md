# Code for the staggered test

These programs evaluate the bounds of [the staggered test](../../../notes/short-proofs/projected-quotient-staggered.md), and run its proof over small fields. They need Python 3 with numpy, and g++. Run each in this folder; `NAME.out` holds the output of `NAME`.

## The parameter sets

`layers.txt` lists the 54 parameter sets of section S5. Each line opens with an index, after which come $n,k,\log_2Q,A,e,e',c'$ and then two triples. The first triple holds the certified bits for $`\epsilon_1,\epsilon_{-},\epsilon_{+}`$. The second has the slightly smaller bit counts that the set's target demands of them before grinding, for uniform challenges. After the triples come the number of query points, then the value $t$, which sets the fraction $t/2^{64}$ of nonces that pass that round's grinding, and finally the target in bits. These programs do not count the inner protocol. The page defines types, cells and their prices in section S2, and items and their odds in section S4.

- `certificate.cpp` computes the three errors of Theorem 5 for every set, in logarithms rounded outward. Its first line gives the commands. Each line of output shows the bits needed, the margin in $\epsilon_1$, the parameters chosen and the bits obtained.
- `table_check.py` rebuilds the certificate's tables of binomial coefficients by the same recurrences, and compares sampled entries with exact integers.
- `exact_rows.py` computes the errors of the three sets in S5's tables in rationals, rounded up. An argument from 0 to 2 selects one set. Its cells put the larger norm first, fix the type of $\varphi_2$, start their ranges of common points at 0, 1, 2, 4, 8 and the multiples of 16, and take the least count. Cells more than 60 bits below the dearest are found in floating point and charged a flat bound.
- `saving.py` compares each set's $e$ with the least that Theorem 1G allows with two projections, which it prints as `general`. It also checks the query round, gives the ranges and margins that both pages quote for these sets, and finds the least value of the first term of $`\epsilon_{\gamma}`$ with one projection. It imports [`bounds.py`](../projected-quotient-testing/bounds.py).
- `lean_rows.py` writes the certificates that [Lean](../../../lean/short-proofs/projected-quotient-testing) checks for these sets: free parameters, tables of logarithms and a tree of cells.

## The proof over small fields

`staggered_toy.sh` builds `staggered_toy.cpp` and runs the settings in `toy_jobs.txt`, which takes a long time. For fields of 3 to 11 elements, the program draws random tables, most of them with fractions planted in them, and compares the quantities in the proof with their bounds. It redraws any table with more than 260 candidates. The second projection is tried on a sample of transcripts and final claims. For cells whose $\varphi_2$ may have several norms, only the number of partners is checked.

In the output, `name 600/0.47` means that a quantity was nonzero 600 times and reached at most 0.47 of its bound. A name with no ratio mostly counts how often a case arose, and `VIOL` counts violations.

The first 36 settings have no violation. The last seven are controls, which make one step wrong on purpose, and six of them end in `FAIL` as they should. The seventh names the fraction before $`g_{-}`$, and passes because on its tables the name never depends on $`g_{-}`$.

| Label in the output | What it checks |
|-|-|
| `list L`, `Omega`; `whole rank` | Lemma 3(ii) of the main page, and its sum over high types; Lemma 4 there, where 0 means no mismatch |
| `plane price` | Lemma 9(iv) |
| `common points`, `two planes`, `norm<=degree` | Lemma 10(i), (ii), (iii) |
| `count m1` to `count m3`, `planes per fraction`, `partners per fraction`, `wide cell partners` | The counts $`\mathrm{ct}_1`$ to $`\mathrm{ct}_3`$ and their factors |
| `sum S0`, `sum S1`, `sum H`, `sum B`, `sum P` | The means behind B1 to B5 |
| `classes split`, `classes B`, `triples`, `cluster CL` | The weight outside the main plane, the main fraction and $`\mathcal{H}^{*}`$, and that of a congruence class |
| `item row 1` | The first odds of a high item of kind 4 |
| `one plane`, `one fraction B`; `high plane` | Case (b); case (c) |
| `others<2mu` | The alive low candidates that are not named |
| `END TO END` | The probability over $`\gamma_{+}`$ that the conclusion fails, against cases (e) to (g) |

## Letters

| In the code | On the page |
|-|-|
| `i`, `u` | A type $(p,m)$ |
| `L`; in the toy program, `p` | $\log_2Q$; $Q$ |
| `ep`, `cp` | $e'$, $c'$ |
| `r1`, `r2`, `n0` | $\rho_1$, $\rho_2$, $\nu_0$ |
| `mu`, `eps` | $\epsilon'$, $\epsilon''$ |
| `S0`, `S1`, `H`, `B`, `P` | The five terms of $\epsilon_1$, in order |
| `eps1`, `g1`, `g2` in `certificate.out` | The bits of $\epsilon_1$, $`\epsilon_{-}`$, $`\epsilon_{+}`$ |
| `gamma1`, `g1`, `gamma2` in the toy program | $`\gamma_{-}`$, $`g_{-}`$, $`\gamma_{+}`$ |
