# Lean proofs for the field-challenge lattice proof

These files prove the balance theorems of [the page on stateless balance with a lattice proof](../../../notes/commitments/field-challenge-stateless-balance.md) for classical queries, from the verifier's equations to the bounds at the seven parameter sets. They also prove the exact and counting steps that hiding and non-malleability use. Names are in the namespace `FieldChallenge` unless another is given.

## The model

The ring is $R=\mathbb{Z}[X]/(X^d+1)$ inside $\mathbb{R}[X]/(X^d+1)$, with the Euclidean norm of the coefficients (`OneWordPerRow.Neg` in [OpeningNorms.lean](OpeningNorms.lean), with the instance `std`). [ProofSystem.lean](ProofSystem.lean) defines parameters, rows, statements, proofs, the values that Verify computes, answers and openings as Section B does. `Params.Valid` lists the conditions on the parameters: $d$ is a power of two, $q\equiv 5\bmod 8$ is prime and nonzero in $F=R/gR$, and the inequalities of Section B.3 hold. Words are defined on plain rows too, where no relation reads them.

A probability is the share `dens` of a finite set. An attacker is a decision tree of oracle queries (`Alg` in [BadOutputs.lean](BadOutputs.lean)), which sees the setup and has unlimited time. Its coins are fixed, which loses nothing for an upper bound. The oracle is uniform on any finite set of inputs that holds all the queries. `Alg.Within` says that there are at most $Q$ queries in every run, and that these include Ver's queries on the attacker's output in the domains that have bad outputs. This excludes no attacker: one that runs Ver on its own output meets the condition (`within_bind` in [VerifierQueries.lean](VerifierQueries.lean), with `Close.ver` and its counterparts for the other forms).

[Balance.lean](Balance.lean) defines adverts, the domains of the oracle, the closes in both forms and Ver. `Scheme.Valid` adds the conditions of Section C: $p_0>2^{64}$, $K\le 2^{11}$, no row of $t_2$ is a list row, and the rows for $v$, $w$, pads and blinders have $`4\tau'\beta<1`$. The model differs from Section C.2 in these ways.

- The early proof is its extracted witness. The attacker outputs the values $v_i$ with the close, and wins only if `Early` holds for them. The bounds are therefore those of the page without $`\varepsilon_{ext}`$.
- The shape checks are the types of the closes. The general form has $k\ge 3$, and the forms with ties have no lower limit on $k$. Ver omits the range checks in step 1 of Verify, the order of the identifiers, canonical encodings and the recomputation of $st$, so it accepts at least what the page's Ver accepts.
- The input of $c$ holds the system $L\mu=U$ as a linear map and a vector, in place of a string. The fixed string $pp$ is left out of all inputs, and the mode is left out of $lab$.
- The generator $\mathsf{G}$ is any pair of functions on 192-bit seeds, fixed before the setup and the oracle.

## Sections A and B

| On the page | File | Theorems |
| --- | --- | --- |
| Lemma A1(a) for the cosets of $\mathcal{Y}$, and the upper end of A1(e) | [RejectionSampling.lean](RejectionSampling.lean), [SparseMatrix.lean](SparseMatrix.lean) | `ExactRejection.Setup.C_le`, `theta` |
| Lemma A2(a), (b), (c) | [ClosePairBound.lean](ClosePairBound.lean), [RankinCount.lean](RankinCount.lean), [SparseMatrix.lean](SparseMatrix.lean) | `OpeningExtraction.close_pair`, `OpeningCounts.rankin`, `separated` |
| Lemma A2(d), (e) | [RingModQ.lean](RingModQ.lean), [UniformKey.lean](UniformKey.lean), [RankinCount.lean](RankinCount.lean) | `RingModQ.ideals`, `short_unit`, `OpeningCounts.uniform_ideal` |
| Lemma A2(f) | [RowCount.lean](RowCount.lean) | `SlopeRowCount.boxes`, `SlopeRowCount.short`, `SlopeRowCount.cov_ideal` |
| Lemma A3(a) | [BadOutputs.lean](BadOutputs.lean) | `bad_outputs` |
| The representative $\mathrm{rep}(r)$, and $`\vert\hat{t}/q-u/D\vert_{\infty}\le 1/2D`$ | [Rows.lean](Rows.lean), [UniformKey.lean](UniformKey.lean) | `rep_lift`, `frac_close` |
| Correctness | [Rows.lean](Rows.lean) | `correct` |
| Lemma B1 | [Rows.lean](Rows.lean) | `row_functions`, `words_uniform`, `no_rep` |
| Lemma B2 | [RejectionSampling.lean](RejectionSampling.lean) | `exact_rejection`, `rejection_const` |
| Lemma B7 | [ProofSystem.lean](ProofSystem.lean) | `extraction` |
| Lemma B8(a) | [SparseMatrix.lean](SparseMatrix.lean) | `not_sparse` |
| Lemma B8(b), (c) | [Slopes.lean](Slopes.lean) | `few_openings`, `not_straight` |
| Lemma B9 | [ProofSystem.lean](ProofSystem.lean) | `one_word` |
| Lemma B10 | [Ties.lean](Ties.lean), [ChallengeTies.lean](ChallengeTies.lean) | `list_size`, `ties` |
| Lemma B11 | [UniformKey.lean](UniformKey.lean) | `no_opening` |

`RingModQ.ideals` states what the counts use: a nonzero ideal of $R_q$ has index at most $q^{d/2}$, and a proper one lies in one of two ideals whose nonzero elements have norm at least $\sqrt{q}$. `correct` says that the proof made from an honest response answers its challenge if it passes the norm checks. `words_uniform` treats all word rows at once, and the data $\mathcal{V}$ of Lemma B1 is fixed. `exact_rejection` is for the Gaussian weight on $\mathcal{Z}$ and any kernel on the cosets $x+gRS$, and its `kap` is $`\delta_{clip}`$, which is 0 exactly when no ratio exceeds 1 (`ExactRejection.Setup.kap_eq_zero`). `no_opening` assumes $M>0$. The overwriting of $H$ in the last sentence of Lemma A3(a) is not modeled. [RingModQ.lean](RingModQ.lean) takes the factorization of $X^d+1$ modulo $q$ from [the lattice commitment's folder](../lattice-value-commitment/README.md).

## Balance

Each theorem has a deterministic part: if Ver accepts, the early proofs hold and none of Ver's queries has a bad output, then the values balance over the integers. In each file `bad` defines the bad sets, `bad_density` bounds them, and `bad_update` shows that a bad set does not depend on the output that it judges.

| On the page | File | Deterministic part | Bound |
| --- | --- | --- | --- |
| The term $`\delta_{cw}`$ | [BalanceTheorem.lean](BalanceTheorem.lean), [BalanceSumStep.lean](BalanceSumStep.lean) | | `not_binding` |
| Theorem 1 | [Balance.lean](Balance.lean), [BalanceTheorem.lean](BalanceTheorem.lean) | `Close.balance`, `Close2.balance` | `balance` |
| Theorem 4 | [Assets.lean](Assets.lean) | `Assets.CloseA.balance`, `Assets.CloseA2.balance` | `Assets.balance` |
| Theorem 5 | [TiedBalance.lean](TiedBalance.lean), [TiedForms.lean](TiedForms.lean) | `Tied.CloseT.balance` | `Tied.balance_ties` |
| Theorem 6 | the same, and [Digits.lean](Digits.lean) | `Tied.CloseD.balance` | `Tied.balance_digits` |

Values range over $[-2^{51},2^{51})$. With assets, indices are below $2^{32}$ and the row for $\alpha$ also has $`4\tau'\beta<1`$. The list $V$ is a finite set of indices with their amounts. A list with increasing indices gives the set of its own entries, and different lists give different sets (`Assets.Public.mem_ofList`, `ofList_injOn`). Without the order, two lists give one set (`order_needed`). The two-party $X$ holds $\bar{V}$ beside $V$ and $\gamma$, which determine it. List rows have $`\beta_{\infty}<1/4`$, and digits are taken in a basis $(1,\theta)$. With ties, the attacker may also close in the two forms of Section C.2, and the bounds hold for every layout of the pads and blinders on the list rows. The algebra over the field is in [BalanceAlgebra.lean](BalanceAlgebra.lean) and [HiddenAsset.lean](HiddenAsset.lean). The quantum bounds, and a setup picked from several tries, are proved on the page.

## Parameters

[Fields.lean](Fields.lean) proves that $q$ and the three $p_0$ are prime (`Fields.primes`), and that $R/gR$ is a field of order $p_0$ or $p_0^2$ for the three $g$ of Section F.1 (`Fields.fieldA`, `fieldB`, `fieldC`, with `RingModQ.IsQuot.card` and `Fields.sizes`). The kernel checks Lucas certificates and a polynomial $h$ with $gh=X-r$ or $X^2-r$. These numbers are in [Certificates.lean](Certificates.lean), which [tools/certificates.py](tools/certificates.py) writes.

[Parameters.lean](Parameters.lean) holds the seven sets, without the widths of the masks, and with $T_0=4$ and $n_A=16$. `python3 tools/check_tables.py` [compares them](tools/check_tables.py) with the prototype's. For each set, `sets128`, `sets64` or `set64sq` proves the conditions above, $\delta_A\le 2^{-131}$, $\delta_2\le 2^{-132}$ and $`\delta_{op}\le 2^{-938}`$, by rational arithmetic in the kernel with the exact count $n_c$. The classical balance bounds of the page's opening theorem follow.

| Sets | Theorem | Bound, without $`\varepsilon_{ext}`$ |
| --- | --- | --- |
| 2, 3 and 5 | `balance_2_3_5` | $2^{-130}+Q2^{-129.2}$ |
| 8 and 16 | `balance_8_16` | $2^{-130}+Q2^{-129.2}+Q^22^{-256}$ |
| 2 and 5 with assets | `balance_assets` | $2^{-130}+Q2^{-128.2}$ |

[certify.py](../../../code/commitments/field-challenge-stateless-balance/certify.py) computes the zero-knowledge constants, including $`\mathcal{M}^{*}`$ and $\varepsilon_W$, in ball arithmetic.

## Hiding and non-malleability

| On the page | File | Theorems |
| --- | --- | --- |
| The last step of Theorem 2 | [HidingBijection.lean](HidingBijection.lean) | `HidingBijections.law_adverts`, `HidingBijections.law_k2` |
| The counts in Theorem 3: a uniform key has no opening, and then fewer than $`n^{*}`$ challenges have an answer | [UniformKey.lean](UniformKey.lean) | `no_opening`, `few_answers` |
| Assets: the honest $\omega$ is free of $c$, and the sum depends only on the net amounts | [HiddenAsset.lean](HiddenAsset.lean) | `Asset.om_correct`, `Asset.net_eq` |
| Digits: the values $T_b$ and $h_b$ | [Digits.lean](Digits.lean) | `trace_checks_complete`, `trace_checks_hide` |

`law_adverts` takes uniform words and one roster. The view holds the tags, the offsets, everything published about the edges, all $Z_i$ and the words of corrupt members. Its law is the same for any two vectors of values that agree on the corrupt members and have the same sum. The words of corrupt members are uniform in the statement, but the view holds them. Conditioning on their values therefore gives the same result for corrupt members who choose their words from what they have seen. The challenges $x_0$ and $x$ are arbitrary functions of the public values that they hash. The view shows the sum, and the value of a lone honest member (`HidingBijections.view_shows_sum`). Words that meet two challenges differ by the difference of the challenges times a pad or a value (`HidingBijections.two_challenges`). Lemmas A1(b) to (d), A3(b) and B3 to B6, the lock and the hybrid steps of Theorems 2 and 3 are proved on the page.

## Evidence that the statements are not empty

[Witnesses.lean](Witnesses.lean) shows that Ver accepts an honest close whose proofs pass the norm checks, in both forms of Section C.2 (`Close.complete`, `Close2.complete`), with ties (`Tied.CloseT.complete`) and with digits (`Tied.CloseD.complete`), and that the product check accepts an honest proof (`Assets.complete`). The rate at which sampled secrets and masks pass the norm checks is measured in the prototype. Each set has a sparse matrix (`exists_sparse`). The setting of Lemma B2 has an instance at the set of class 2, with the kernel that does not move (`prover_exists`). Without the bound of Lemma B9, one slope can give a row two words (`two_words`).

[ZeroKey.lean](ZeroKey.lean) runs the prover whose secret, noise and mask are 0. It passes the norm checks for every challenge, under conditions that all seven sets meet (`ready`).

- For every matrix and oracle, and all balanced values in range, Ver accepts a close and the early proofs hold. If the oracle returns $x_0=0$, Ver also accepts rows that hold other values than $cw$, and an imbalance then wins the game. Both hold in each form: `plays_general`, `plays_two`, `plays_ties`, `plays_digits`, `plays_assets` and `plays_assets_two`. With assets, the oracle must not return a $\gamma$ or $x$ that Ver refuses.
- So each game can be won within the budget of Ver's own queries (`can_win`), and a bound on it is positive at 16 or 20 queries (`Bound.pos`, `BoundTied.pos`, `BoundAssets.pos`).
- If the key, the rows and the target $U$ are zero, every challenge has an answer at one input, with any $z_1$ that leaves room for rounding (`all_answered`). Six of the sets leave that room for $`|z_1|^2\le 1000s_z^2`$.
- In the two-party form, Ver accepts any values against any $V$ in range if $x$ does not depend on $\Upsilon$, or $x_0$ on the offsets (`late_choice`). For every oracle it accepts $V=0$ with tags that fit the values $p_0$ and 0, which only the range of $v$ excludes (`FieldChallenge.range_needed`).
- The conditions of the theorems hold together, each at one of the page's sets. Those of Theorems 1, 4, 5 and 6 hold with a generator that reaches every word and an attacker that can win (`balance_premises`, `assets_premises`, `ties_premises`, `digits_premises`). Those of correctness, Lemma B9 and `two_words` hold with a nonzero secret (`secret_premises`, `two_words_premises`), and those of Lemma B7 with the zero key and with a nonzero secret (`extraction_premises`, `extraction_secret`). Those of `few_answers` hold under a key with no opening (`few_answers_premises`), and those for honest closes with ties and with digits hold under the zero key (`ties_honest`, `digits_honest`).
