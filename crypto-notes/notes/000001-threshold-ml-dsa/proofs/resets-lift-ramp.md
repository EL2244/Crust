# Rime on a ramp under copies: quantum queries and later corruption

The argument below extends the bound for Rime on a ramp to quantum random-oracle queries and to adaptive corruption. Its starting points are [the proof under copies](resets-glaze.md#3-rime-on-a-ramp-with-bound-sessions), [Theorem QW](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates) with [the lift](resets-lift-rime.md) cited there, and [the file on adaptive corruption](rime-wider-adaptive.md).

The design is Rime on a ramp with bound sessions and the padded opening. Theorems 1 and 2 alter none of its rules, and Theorem 3 is for the veiled form of section 2, which adds rules. The proof is for keys output by key generation, and no dealer is involved. As in [Theorem QW](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates), the proof reduces to MLWE with continuous errors and to SelfTargetMSIS, with ML-KEM-1024 and the identity signatures as further assumptions. Key-only forgery of stock ML-DSA-65, the unmodified FIPS 204 signer, with its own MLWE instance may stand in for SelfTargetMSIS.

Cloning or resetting a signer can leave several copies of one process running on the same secrets. By [the proof under copies](resets-glaze.md#3-rime-on-a-ramp-with-bound-sessions), the bound then holds whenever key generation and each list of signers contain a good party. That proof has static corruption and classical queries. Below, *copies* means that proof, *adaptive* means [the file on adaptive corruption](rime-wider-adaptive.md) and *classical* means [the proof on the ramp](rime-wider.md). Their notation is used throughout.

The form in use is the bound form with [the padded opening](rime-wider-quantum.md#a-padded-opening), in which the pad is seeded with H("draw", [run, "commit-fresh", the view of step 4], 32). With quantum queries, copies alter the counts, the address of the salt and the time at which a secret opens.

A good party under adaptive corruption has two jobs: signing one chain of views, and binding one session on each list. A job is over once no process can advance it further. The party needs to stay uncorrupted only until its jobs are over, except in one case with veils. It does not have to be among the parties whose pieces the proof hides.

The bound is lost if a copy can still run at the point where the last good party is corrupted. In two cases that corruption surrenders the key or plants one (Proposition 4):

- signers copied between Commit and Reveal, or between Offer and Commit if their bytes of Commit repeat or the new states are copied again after Commit;
- parties copied before step 6 of key generation.

Section 7 walks through this attack and a variant in which the good party erases a signature key.

| Result | Corruption | Queries | What it gives | Evidence |
|-|-|-|-|-|
| Theorem 1 | static | quantum | the factors of Theorem QW, at counts that copies raise | proof |
| Theorem 2 | at any time | classical, quantum | a guess of the set on the lattice terms; a good party may fall once its list or run has ended | proof |
| Theorem 3 | the same, with no waived release; the guard of a list with two bound tokens of one signer never falls | classical, quantum | no guess, for gates joined with veils | proof, with constants in double precision and $`\eta_{\rm chk}`$ in a normal model |
| Proposition 4 | | | if copies from between Commit and Reveal (also from between Offer and Commit, on repeated bytes or on new states copied again after Commit), or from before step 6, outlive the last good party, its corruption gives the key or plants one | proof; [measured](../code/calc/security/resets-lift-ramp-play.py), both parts played at 7 of 10 on three seeds each |

**Table 1.** The results.

*Words.* A party *falls* when it is corrupted adaptively; a *copy* is a cloned or reset party.

## 1. Model and counts

**Static corruption** is the game of section 3.2 of copies, with the counts defined there. $`Q_{\rm off}`$, $`Q_c`$ and $`Q_s`$ bound, for each gid, the counts under it. A draw of Offer (a name together with its bytes) enters the count once for each own key that it meets. Commit takes bytes as well, so copies of an offer can leave several tokens on one list, and $`Q_c`$ counts every one of them. The oracles, the problems and the letters $`h_0`$, $`k`$, $`s`$, $`n'`$, $`B`$, $`\varepsilon_{\rm col}`$ and $`\varepsilon_{\rm rp}`$ are those of Theorem QW. The count $`n`$ holds the calls of all processes, and one more for each step.

Against quantum queries ML-DSA-87 and ML-KEM-1024 are fixed functions. Theorem 1 keeps its terms if they call SHAKE128 and SHAKE256, as the code does, with these calls in $`n`$, the challengers of EUF and CCA on the oracles and SHA3 fixed. The four items of [the proof on shared oracles](rime-carried.md#1-shared-oracles) serve: all labels of the bound form lie in cSHAKE256, which no such call reaches, and the solvers for EUF and CCA run before the matrix is set and before any write. The bound by Lemma G at the end of section 5 follows, since the members of the guessed set make these calls as classical queries.<sup>proof</sup> The quantum bounds of Theorems 2 and 3 are proved for fixed functions only.

**Adaptive corruption.** Add the query Corrupt($`i`$) and the four wins of [adaptive section 2](rime-wider-adaptive.md#2-the-game). The leak is the seed with all bytes and inputs of all processes of $`i`$, so nothing rests on erasure. A party *stands* until it is corrupted. Processes, *good* and *hit* concern standing parties. A party has bound or sent if one of its processes did so while the party stood. A session is *complete*, and a label (lb, $`k`$) *closes*, once each standing signer has bound it or responded under it, which comes about by a message or by a fall. A view is *confirmed* when a process passes (V2) on $`N`$ entries that are signed on it. A request that a process takes is a step, also if the process then refuses, and a list *ends* with the last step on it. A *guard* of a list is a signer that is good for it and is not corrupted before the list ends. A guard of a view of step 1 is a good party that stands at each of the steps 2 to 8 above it. A key is *guarded* if its view of step 1 and each list on which a process commits have a guard, and wins count for guarded keys. With a fixed $`C`$ these are the covered keys. Let $`n_{\rm fld}`$ be the most pieces that one party holds, which is $`\binom{N-1}{T-1}`$ with all holder sets.

## 2. The theorems

**Theorem 1** (static corruption, quantum queries). Under the premises of copies Theorem 3, with its $`R`$, its $`\Lambda_{\rm s}`$ and its calls in $`\mathsf{Adv}_{\rm EUF}`$ and $`\mathsf{Adv}_{\rm CCA}`$,

```math
\Pr[\text{win}] \le \varepsilon_{\rm once} + \Big(\sqrt{3n\varepsilon_{\rm open} + 2^{-1000} + RZ} + x\Big)^2, \qquad Z = \varepsilon_A + Q_{\rm off}^22^{-385} + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{\,1 - 2^{-14}},
```

```math
\begin{aligned}
\varepsilon_{\rm once} &= h_0\mathsf{Adv}_{\rm EUF} + R_0\tbinom{h_0}{2}\mathsf{Adv}_{\rm CCA} + R_0h_0^2\varepsilon_{\rm kem} + \varepsilon_{\rm col} + \varepsilon_{\rm hid} + (R_0N)^22^{-256}, \\
\varepsilon_{\rm hid} &= B(2R_0h_0, 256) + B(R_1h_0^2, 256) + B(R_0, 256) + B\big(R_1\tbinom{h_0}{2} + R_1, 256\big) + B(h_0, 512) + B(R_0h_0, 512) + B(Q_{\rm off}, 512) + B(R_1Q_c, 512), \\
\varepsilon_{\rm open} &= \max(1.01R_02^{-256}, R_12^{-256}, Q_c2^{-384}), \qquad x = 2\sqrt{DQ\,\varepsilon_{\rm open}} + 2\pi\sqrt{6ks\,2^{-512}}\,\big(2\sqrt{kDQ} + kn\big) .
\end{aligned}
```

Here $`\varepsilon_{\rm core}`$ is that of classical Theorem 2, with $`\varepsilon_{\rm rp}`$ in place of both $`\varepsilon_2`$ and $`\varepsilon_4`$. In each bound of this file a short stream of SampleInBall or ExpandA under the group's key adds $`(2\sqrt{DQ} + \sqrt{n})^22^{-425}`$, or $`Q_h2^{-425}`$ for classical queries, to the terms that are paid once ([caps on streams](rime-carried.md#2-caps-on-streams)). All solvers are pointwise. The strong win and the ending at stock ML-DSA go as in Theorem QW.

A variant: step 5 may send a bare digest on 32 bytes that name no view. Then the bound holds for $`Q, n \le 2^{256}`$, with two changes: $`\mathsf{ST}^+`$ of that section replaces $`\mathsf{Adv}_{\rm ST}`$, and $`2^{-7000}`$ is added to $`Z`$.<sup>[proof](#3-proof-of-theorem-1)</sup>

**Theorem 2** (adaptive corruption, by a guess). Let the premises of Theorem 1 hold at each set of $`f`$ parties. Put $`R = \min(R_1, NR_0)`$. The factor $`n_K`$ depends on the win:

- for the weak and the UF-1 win, $`n_K = \binom{N}{f}`$;
- for the bound and the released win, $`n_K = \sum_{j \le f}\binom{N}{j}`$, and only the released win takes its $`Y`$.

In $`\varepsilon_{\rm core}`$ add $`2^{-460}`$. In $`\Lambda`$ read $`n_{\rm rel} = 1.01Q_a(p + py)^{T-f} + 2^{14}`$ for $`4Q_s`$, with $`y`$ of [Lemma 3 on masked sums](moment-matching.md#2-the-rule). If wins count only where each list has a guard that is never corrupted, $`4Q_s`$ stays. The calls in $`\mathsf{Adv}_{\rm EUF}`$ and $`\mathsf{Adv}_{\rm CCA}`$ are those of copies, and each term is read at its largest over sets of at most $`f`$ parties.

For classical queries, a win has chance at most $`\varepsilon^{\rm F}_{\rm once} + n_KR\big(\varepsilon_{\rm run} + \varepsilon_A + \varepsilon_1 + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{1 - 2^{-14}}\big)`$. Here $`\varepsilon_{\rm run}`$ and $`\Lambda_{\rm s}`$ are those of copies, and

```math
\varepsilon^{\rm F}_{\rm once} = N\mathsf{Adv}_{\rm EUF} + R_0\tbinom{N}{2}\big(\mathsf{Adv}_{\rm CCA} + 3Q_h2^{-256}\big) + R_0N^22^{-174} + (R_0 + R_1)n_{\rm hid}Q_h2^{-256} + (R_0N)^22^{-257} + 5Q_h^22^{-513} + N(R_0 + 1)Q_h2^{-512},
```

where $`n_{\rm hid}`$ is read with all parties honest.

For quantum queries, a win has chance at most $`\varepsilon_{\rm col} + \big(\sqrt{e_{\rm F} + n_KRZ} + x_{\rm F}\big)^2`$. Here $`Z`$ is as in Theorem 1, $`x_{\rm F} = x + 2\sqrt{DQ\,\varepsilon_{\rm open}} + x_K + x_{\rm hid}`$, and

```math
e_{\rm F} = N\mathsf{Adv}_{\rm EUF} + 2\,\mathrm{Kem} + E + R_0N^2\varepsilon_{\rm kem} + \big(R_0\tbinom{N}{2}\big)^22^{-256} + NR_0^22^{-257} + e_{\rm hid} + 4n\varepsilon_{\rm open} + 2^{-1000} .
```

Here $`\varepsilon_{\rm open}`$ has $`1.01NR_0`$ for $`1.01R_0`$. Kem, $`E`$ and $`x_K = c_D\sqrt{\mathrm{Kem}} + 4\sqrt{DA}`$ are those of [Theorem K1](adaptive-quantum-kem.md#1-the-setting-and-the-theorem) in general form, at $`N_{\rm pair} = \binom{N}{2}`$, $`r = R_0`$ and $`\nu = 2`$. The terms $`x_{\rm hid}`$ and $`e_{\rm hid}`$ are sums over seven pairs $`(m, \kappa)`$:

- $`(N, 512)`$ and $`(NR_0, 512)`$;
- $`(R_1N^2, 256)`$, $`(R_0n_{\rm fld}, 256)`$ and $`(R_1\binom{N}{2} + R_1, 256)`$;
- $`(Q_{\rm off}, 512)`$ and $`(R_1Q_c, 512)`$.

Each pair gives $`2\sqrt{DQm2^{-\kappa}}`$ to $`x_{\rm hid}`$ and $`3nm2^{-\kappa}`$ to $`e_{\rm hid}`$.

The [strong win](rime.md#3-the-model), a released win or two accepted signatures on one challenge input, takes the released bound with $`R(Q_h2^{-256} + \mathsf{Adv}_{\rm MSIS})`$ added for classical queries, and with $`R\,\mathsf{Adv}_{\rm MSIS}`$ beside $`n_KRZ`$ for quantum queries. This term has no factor $`n_K`$. Split the win after the steps of section 4. For two signatures the solver plants $`\mathbf{A}`$ at the numbering there, which reads no guessed set, and runs all parties on values that the game holds, so it answers each fall. The ending at stock ML-DSA replaces $`\mathsf{Adv}_{\rm ST}`$ as in the static proofs, which section 5 reads with $`K`$ for $`C`$.<sup>[proof](#5-proof-of-theorem-2)</sup>

The *veiled form* adds items 3 and 5 of [rule B1](rime-wider-adaptive.md#5-the-late-binding-form) to the bound form. It uses the tag H("image", [gid, $`S`$, hds]), rows 2, 3 and 5 there at the first byte 129 and the version 1 or 2, and rows 11, 14 and 32. It may add B2, with rows 15, 18 and 23 to 25, and rows 7, 13 and 17 for the clock. The version in the digest of the row tells these forms apart, as there. Rule 1 holds the other items of B1. Read the opening $`\tau_{\rm o}`$ of a tag as the first completion of a session on its list. The tag is sound if two things hold: this session completes alone, and, for classical queries, each digest that it lists has a preimage under the tag.

**Theorem 3** (falls, no guess). Take the veiled form on a row with all holder sets. Let wins count only under keys where each list on which a standing signer binds sessions with two tokens has a guard that never falls. A bound win under a guarded key with no waived release has the bound of [adaptive Theorem 3](rime-wider-adaptive.md#53-the-theorem), with four changes:

- $`\varepsilon^{\rm F}_{\rm once} + Q_h^22^{-512}`$ replaces $`\varepsilon''_{\rm once}`$;
- $`R`$ of Theorem 2 replaces $`R_0`$;
- $`\varepsilon_{\rm run}`$ of copies is added beside $`\varepsilon_1`$;
- $`\Lambda'_{\rm s}`$ counts $`KT^2Q_s`$ masks.

For quantum queries the bound is

```math
\varepsilon_{\rm col} + \Big(\sqrt{e_{\rm F} + R\,\eta_{\rm chk}Z^+} + x_{\rm F}\Big)^2, \qquad Z^+ = \big(\sqrt{Z' + s2^{-512}} + \sqrt{s2^{-512}}\big)^2,
```

with $`Z' = \varepsilon_A + Q_{\rm off}^22^{-385} + e^{\Lambda'_{\rm s}}\varepsilon_{\rm core}^{1 - 2^{-14}}`$ and $`\varepsilon_{\rm rp}`$ for $`\varepsilon_2`$.

A release is waived only by the corruption of a signer with the due bit 0. With B2, the bound also holds for each bound win under a guarded key in two cases, with $`RQ_h2^{-256}`$ more for classical queries:

- (a) Whenever a party $`j`$ is corrupted, each list that holds $`j`$ and has a complete session has ended, or has a good signer that is never corrupted and holds no pending state on it.
- (b) Corruption is delayed by $`\delta`$, a party stands until it is named, and all counts run until the leak. Each list has a good signer that is never corrupted and drops a pending state less than $`\delta`$ after its Reveal. Here the terms that are paid once count twice, with $`RQ_c^22^{-385}`$ more for classical queries. For quantum queries this adds $`\varepsilon_{\rm col} + (\sqrt{e_{\rm F}} + x_{\rm F})^2`$.

(c) With or without B2, and under any corruption, a bound win under a key whose guards are never corrupted has at most $`\sum_{j \le f}\binom{N}{j}`$ times the bound.<sup>[proof](#6-proof-of-theorem-3), with the constants of that theorem</sup>

The lattice terms have the same factors as in the lifted proofs, apart from the released win of Theorem 2, which costs $`\sum_{j \le f}\binom{N}{j}`$. In part (c) of adaptive Theorem 1 the cost is $`\binom{N}{f}`$.

A list counts as guarded while fewer than $`T`$ of its signers are hit or corrupted before it ends. A corruption that occurs after the list has ended does not weigh against it. Lists with two tokens in Theorem 3 are the exception.

Corruptions that come later open the responses sent by copies on further attempts. $`n_{\rm rel}`$ puts these at 2.2 to 7.5 releases per session, or 11.4 on the family, while the static proof has four. The extra loss is 0.3 bit at 17 of 25, 0.42 bit on the family and under 0.1 bit elsewhere.<sup>[computed](../code/calc/security/resets-lift-ramp.py)</sup>

$`R_1`$ is the raised count that matters among the small terms, and copies push it up without an approval. The step that hides pair keys calls for this count where only queries are counted. An attacker exploits it like this:

1. A dealer is resumed on $`R_1`$ views of step 1.
2. A cheater holds some seeds of this dealer, so it reads their pads toward honest holders on each view.
3. An input under seal names no view, so one guess of a pair key meets $`R_1(N - T - 1)`$ pads.
4. A key that is found opens hidden seeds that the dealer also deals on the target.

This search falls 5 to 6 bits below the sum of Theorem 1.<sup>[computed](../code/calc/security/resets-lift-ramp.py)</sup> At 7 of 10, with pair keys cut to 16 bits, it needs 493 calls on average over 64 views. On one view, or with an input that names the view, it needs 26,369. The key it finds opens 10 of the 35 hidden seeds.<sup>[measured on cut keys](../code/calc/security/resets-lift-ramp.py)</sup> The search narrows the hidden sum, and on its own it is not a forgery.

The small terms are in Table 2. "Void from" is the $`Q`$ at which the sum exceeds 1.

| $`T`$ of $`N`$ | $`R_0`$; $`R_1`$ | static: $`\varepsilon_{\rm hid}`$; $`x^2`$; sum | void from | search in ST | falls: $`x_{\rm hid}^2`$; $`x_K^2`$; sum; with CCA | void from | search in ST, times the sum over sizes |
|-|-|-|-|-|-|-|-|
| 7 of 10 | 1; 1 | −79.6; −86.0; −79.6 | $`2^{207.6}`$ | −55.0 | −76.6; −77.5; −74.1; −71.4 | $`2^{202.1}`$ | −47.5 |
| | 1; $`2^{24}`$ | −55.9; −62.0; −55.8 | $`2^{183.8}`$ | −52.2 | −53.9; −77.5; −53.5; −53.5 | $`2^{181.5}`$ | −44.2 |
| 17 of 25 | 1; 1 | −77.2; −86.0; −77.1 | $`2^{205.1}`$ | −55.0 | −66.4; −74.8; −66.1; −65.5 | $`2^{194.1}`$ | −34.2 |
| | 1; $`2^{24}`$ | −53.3; −62.0; −53.3 | $`2^{181.3}`$ | −50.9 | −51.2; −74.8; −51.0; −51.0 | $`2^{179.0}`$ | −29.6 |
| | $`2^{10}`$; $`2^{40}`$ | −37.3; −46.0; −37.3 | $`2^{165.3}`$ | −40.9 | −35.2; −64.8; −35.1; −35.1 | $`2^{163.1}`$ | −19.6 |

**Table 2.** $`\log_2`$ of the small terms, rounded to the nearest tenth, at $`Q = 2^{128}`$, $`D = 2^{40}`$, $`n = 2^{90}`$, $`Q_c = Q_{\rm off} = 2^{68}`$ and $`Q_s = 2^{64}`$, with all advantages and $`\varepsilon_{\rm kem}`$ at 0. "With CCA" prices ML-KEM by a search for 32 bytes, at $`4DQR_02^{-256}`$ for a cell. The [search among challenges](quantum-lift.md#7-what-does-not-lift), at the price of [the margins](../security/margins.md#five-cost-models), is $`4DQR\,2^{-225}`$. At $`D = 2^{64}`$ all entries move by 24 bits, except the sums with CCA at $`R_1 = 1`$ under falls, which are −46.6 and −41.2.<sup>[computed](../code/calc/security/resets-lift-ramp.py)</sup> At this depth the last column passes 1 from $`R = 2^{23.5}`$ at 7 of 10 and from $`R = 2^{10.2}`$ at 17 of 25, which $`R_0 = 48`$ reaches once copies raise $`R_1`$ to 1,200. So the quantum bound of Theorem 2 says nothing in the last row at $`D = 2^{64}`$, where this entry is +3.7 with $`n_K = \binom{N}{f}`$ and +4.4 with the sum over sizes.<sup>[computed](../code/calc/terms/lift_graupel.py)</sup>

With one run string for each party, the sums with CCA pass the search in ST at these values of $`R_1`$:<sup>[computed](../code/calc/security/resets-lift-ramp.py)</sup>

| Theorem | 7 of 10 | 17 of 25 |
|-|-|-|
| Theorem 1 | $`2^{28}`$ | $`2^{27}`$ |
| Theorem 2, with the sum over sizes | $`2^{34}`$ | $`2^{46}`$ |
| Theorem 3 | $`2^{26}`$ | $`2^{25}`$ |

The factor on ML-KEM under adaptive corruption is $`\binom{25}{2}(c_D + \sqrt{2})^2`$. It stands on the advantage with $`R_0`$ challenges under one key. On one challenge, as in Theorem 1, a hybrid multiplies it by $`R_0`$. Without $`R_0`$ it is 16.1 bits at $`D = 2^{40}`$ and 17.3 at $`2^{64}`$.<sup>[computed](../code/calc/security/resets-lift-ramp.py)</sup>

## 3. Proof of Theorem 1

We follow the steps of Theorem QW and list what copies and the four rules change. One table serves all processes, since each value follows from a run string and a view, or from a token and a request.

1. *Steps 1 to 4* stand, with no stop at equal bytes. A supplied string is an input under the symbol of a seed, an own key or a value $`v_i`$. A run string has one coin, one list of dealt seeds and one ciphertext for each peer. By rule 4 the forger signs once for each run string and message, so Lemma R1 on copies holds. Further decapsulations are classical calls, and no step uses that a ciphertext is new.
2. *Step 5.* Levels (i) and (iii) count run strings. In (ii) a party forms keys on at most $`R_1`$ views, and a view of step 1 fixes the one seed under each pad. In (iv) the labels are noise, mask, gate and offer. A process forms these keys in step 8, above a view of step 2 on which each honest party took step 3. This view fixes the seeds of all honest parties, and (V3) makes members agree, so each group has at most $`R_1`$ keys. Then hide the values $`v_i`$, with a list for each stem (gid, $`i`$), and the tokens of at most $`R_1`$ certified records. Handles and gates between honest parties are now private entries.
3. *Step 6.* First let a process refuse a test of rule 3 while an honest gate in its sum is unsent, and count as a win that the test would have passed. Rename also under cover, where the input holds the gate of a listed key of its pair at (ssid, $`l`$, $`j`$), and count as a win that a gate in use equals that of another listed key there. A gate opens when it is sent. A coin opens at its first step 4 in any process, the seed of a stem (view of step 4, $`i`$) at its first step 7, and sd at the first completion of a session that a process with its token has bound. A cover serves one sd, since ssid lists the own cm and cm is a mark. Two equal seeds in use count as a win in this step, so cm also fixes the token, and the term $`Q_c^22^{-385}`$ of copies lies inside $`3n\varepsilon_{\rm open}`$. A pad of step 5 serves one value, since its view fixes run string, salt and masks. So replies and entries are uniform strings until their secrets open, and the last cover or the pad is set then. An input under cover meets $`R_1`$ gates, which gives the new $`\varepsilon_{\rm open}`$. Tests, equal gates and equal seeds each fall on a call of their own, so all additive terms stay under $`3n\varepsilon_{\rm open}`$.
4. *Step 7.* A run string now lies on many views, so we fix the address of the salt for each view. Let a process be the first to take step 2 on a view, while a coin that the view lists for an honest party is unopened. All entries under salt on this view with the listed symbols are then unread, and we index them by the values $`g`$ of the corrupt coins, at the ciphertexts that the view lists. Other entries read strings.
5. *Step 8.* Number and split as in section 3.3 on copies, and abort at forks. These aborts read messages and moves. At the numbering a coin is unopened, so the address is the one of item 4, and salt, $`\rho`$ and $`\mathbf{A}`$ are drawn ahead. By Lemma R1 each party has one opening and one verdict above the target, and one seed of it opens there. Stop at equal handles under the target, which are uniform entries of the game.
6. *Steps 9 to 11.* A token fixes its list and a list has one complete session, on which alone Flag runs. This session lists one cm at each place, so the other tokens of a signer never open. So steps 12 to 15 of the lift go in the reading of its Theorem 1: at the completion draw the nonces of all honest signers, take any of them as the last, and read *unsent* over all processes. All who open in step 7 hold the one complete view of step 5, which is what step 11 reads.

*A bare digest.* Leave contributions out of step 6, and take two steps for the target alone.

- At the numbering the masks of honest pairs are unread. So draw all honest openings $`\mathsf{op}_i`$ and write fresh values at all cells (did, any view, $`i`$, $`\mathsf{op}_i`$). The first 28,160 bits of each are uniform, so Reprogram lists applies with the mass $`2^{-28160}`$, whatever the length of the list.
- Then let the oracle show these values only for parties that have opened, and hand out estimates only after this step. While two honest parties have not opened, their mask keeps both openings uniform. For the last one, these bits are a hidden piece modulo $`2^{10}`$ plus values that we may give away.

The view reads this piece only through the verdict of its draw and under one mask, whose masses modulo $`q`$ move the bound by $`2^{-45}`$ bit. An exact piece has masses under $`2^{-18000}`$ on all five rows. The divergence of Sample at order $`2^{14}`$ keeps them under $`2^{-16000}`$. So Hide applies, and both steps cost under $`2^{-7000}`$.<sup>[computed](../code/calc/security/resets-lift-ramp.py)</sup> Extraction then reads the one complete view of step 5. $`\square`$

## 4. Steps under falls, taken once

For classical queries, take step 1 of [adaptive Lemma 2](rime-wider-adaptive.md#51-keys), at the counts of copies. It gives $`\varepsilon^{\rm F}_{\rm once}`$, and each hidden value stays uniform until it is sent or a holder is corrupted. The aborts on handles, seeds, values $`v_i`$ and gates in Game 3 on copies read all standing signers. They come before the aborts that follow Lemma 1.

For quantum queries, take the steps above for all standing parties, with the changes below.

- A string in use is *exposed* once its party has been corrupted, or an end of its pair, or a member of its group or holder set. If this corruption came before a seed's first use, the seed is exposed from that use.
- Keys of pairs and groups that are first formed after such a corruption are not listed, and processes use them as strings. Listed strings that are not in use stay hidden.
- To hide a level, rename each field that holds a listed string. This is exact while the strings in use differ.
- In the second game the oracle reads exposed strings as symbols and all other fields as strings.
- Count as wins a logged call on a hidden string, and equal strings in use.

Hide then gives $`2\sqrt{DQm2^{-\kappa}}`$ and $`3nm2^{-\kappa}`$, where an input meets at most $`m`$ listed strings over all its fields. The particular steps follow.

- *Order.* Collisions are paid in the real game. Seeds and run strings come next, then signatures, where the forger stops when its party is corrupted.
- *ML-KEM* takes part 1 of Theorem K1, with a cell for each pair of a lesser sender and a greater receiver. Equal secrets cost the second Kem and the term in $`2^{-256}`$, as in [Lemma N0-Q](adaptive-tools.md#8-quantum-queries). By then keys and coins are private entries. No later step uses a ciphertext but as a string, and all later reductions hold all places and run the tests.
- *Seeds of pieces.* The static step picks the first field for a hidden piece, and under falls this field moves. A reader of the whole table would see which inputs change at a fall, and so learn a seed that is not exposed.<sup>[computed on a toy](../code/calc/security/resets-lift-ramp.py)</sup> So all fields count, and $`m = R_0n_{\rm fld}`$. For the same reason an input under salt meets $`NR_0`$ coins.
- *Counts.* A party that never falls takes step 3 on each view of step 2 that leads to step 8, and step 8 for each certified record. So $`R_1`$ serves as before. By the premises of the rows, a standing group lies in a holder set with no fallen party, so its key is hidden until a member falls.
- *Openings.* Coins, seeds of pads and sd also open when their party is corrupted. Pads under seal, covers and pads of step 5 are set at that time to fit what was sent.
- *Gates.* Corrupting either end of a pair opens the pair's gates at all strings ssid. From then on, processes read gates and covers of this pair on strings, so equal gates count only where a gate is first read while both ends stand. A solver should not test each query against all these gates, so we take this renaming back:
  1. Let covers that a process reads under an unopened gate come from a table of their own. This is exact.
  2. A second use of Hide shows the other covers at unopened gates too, and they then merge with the table for strings.
  3. The oracle now differs from one table only on a list.

  This costs $`2\sqrt{DQ\,\varepsilon_{\rm open}}`$ and $`n\varepsilon_{\rm open}`$.
- *Step 7.* A fallen party can hash an opened coin beside other ciphertexts, or an opened sd under another tag. So Small range acts on all cells but those that a process made. Each cell is named as the oracle reads it, by a string or an opened symbol. A process makes its cell under an unopened symbol, so the split is exact. In item 4 of section 3, read *corrupt* as the places whose body no process of their party made. A view has at most $`f`$ of them, and their parties have fallen before it is indexed.

All games stay still, since a fall only changes which entries show.

**Lemma 1** (guards). Up to the stops for collisions, signatures, unopened values and tests of rule 3, a guarded key has these properties.<sup>proof; (c) [computed on all schedules of a toy](../code/calc/security/resets-lift-ramp.py)</sup>
- (a) Above its view of step 1, at most one view of each step 2 to 6 is confirmed, and Lemma R1 holds with *confirmed* for *complete*.
- (b) The last coin that this view lists for a standing party shows no sooner than a view of step 2 above it is confirmed.
- (c) Each test of rule 3 that passes on a list is on the session that its guard bound, and this session completed first and alone.

*Proof.* (a) The guard stands at both confirmations, so its one process signed on both views. The proof of Lemma R1 reads only views on which (V2) has passed. (b) A party that never falls took step 5, on an entry of step 4 from the guard, which stood then. So the coin of the guard first showed in its one step 4, which confirms a view of step 2. (c) The guard stands at the test, so it sent its gate on this session, and so did each standing signer. An earlier or equal completion came while the guard stood, so it is on the one session that the guard bound. $`\square`$

Number a view of step 1 just before the first moment at which two things hold: a view of step 2 above it is confirmed, and all coins that it lists for standing parties have shown, by a message or a leak. Views that one corruption numbers are taken in the order of their digests. Abort in three cases:

- if all coins had shown already;
- at a second confirmed view;
- at a test that passes on a session that did not complete first and alone on its list.

By Lemma 1 these aborts are free. A party that is never corrupted took step 3 above each numbered view, so $`R_1`$ numbers suffice. Or follow the run string of the first guard, in $`NR_0`$ games.

## 5. Proof of Theorem 2

Split the win by a set $`K \supseteq C`$, chosen as in parts (a) and (b) of [adaptive Theorem 1](rime-wider-adaptive.md#3-the-guess), with $`K = C`$ for the bound and the released win. Abort when a party outside $`K`$ falls. Read the proofs for static corruption with $`K`$ for $`C`$ and $`H`$ for the parties outside it: hidden pieces are those whose holders miss $`K`$. Members of $`K`$ run honest code on values that the game holds, their key checks included, and a guard may lie among them. Three steps read the standing parties in place of $`H`$.

*Key generation.* The numbering above makes the input of the salt new. Members of $`H`$ open on the one confirmed view of step 5. There each digest has the pad of an entry of the game if a process made it under this stem, and otherwise a pad from the log or from $`\Pi`$. So the game reads all openings outside $`H`$. Masks inside $`H`$ give classical Lemma 7 (b).

*Completions.* The aborts of Game 3 on copies, or item 3 of section 3, cover gates between all standing signers. So no sd of $`H`$ opens before the first completion on its list, which opens the tokens that it lists. Three cases follow.

- If one session completes, the pads at all other places are known, and the game draws the nonces of $`H`$ and plants as in the static proof.
- If several complete at once, at a corruption, no test passes on this list. Then its images are uniform draws, and nothing is written.
- A later completion may open other tokens of $`H`$. No test passes on its session, so their images are uniform draws too.

A value ssid lists one token at each place, so $`\Lambda`$, $`\Lambda_{\rm s}`$ and the factor of Game 10 count all these images.

*Releases.* The masks of a label are a label of [the system Pad](adaptive-tools.md#6-zero-sums-show-a-sum-and-nothing-else) among its signers, with one value of each. In Game 6 draw a mask as a value and then its string given the value, which keeps the ratio of masses. By Lemma Z the sum over $`H`$ is read only at the closing, and a corruption asks only for values of $`K`$.

A guard that is never corrupted answers two attempts, so an abort at a third closing in a session is then free. In general, a closing needs the bits 1 of all signers in $`H`$, each with chance at most $`p + py`$ given the past. So an abort at more than $`n_{\rm rel}`$ closings costs $`2^{-460}`$, by Chernoff's bound as in Game 9 of the adaptive proof. It reads no unsent bit.

Each input that the games write holds the $`\mu`$ of a session that all of $`H`$ bound. By the choice of $`K`$, a weak, UF-1 or bound win lies elsewhere. For $`K = C`$ the flip moves a coin of $`H`$ that no process has sent. $`\square`$

With guards that never fall, part 3 of [Lemma G](adaptive-tools.md#3-guessing-the-set) also serves. It puts $`\sum_{j \le f}\binom{N}{j}`$ on the whole bound of Theorem 1, and it needs neither Theorem K1 nor $`n_{\rm fld}`$.

## 6. Proof of Theorem 3

We follow sections 5.1 and 5.3 of the adaptive file, after the steps above, where tags are marks and enter the stems under commit, and the labels veil and bits join level (iv). *One state* becomes one open token of a standing signer under a tag. By the stop at equal handles a tag has one offer of each signer. Abort just before a second token of a standing signer would open under a tag of the key. This is free, since a guard that never falls lets one session of its list complete, which lists one cm at each place, and cm fixes the token. So each label of veils, masks and bits has one value of each standing party that shows, which copies repeat. The other tokens send uniform strings and never pass rule 3. When their party is corrupted, the game draws their nonces on fresh strings, given no failure, or takes the strings kept for a failed draw, before the openings that the fall brings. The nonces read no veil, so this is exact. It sets their pads and covers after the veils.

*Keys.* Steps 1 and 2 of adaptive Lemma 2 are the steps above. A hit party may have shown its coin elsewhere, so it need not have passed (V3) at the numbering. Let $`X`$ hold the standing parties that differ from a standing holder in a seed on the confirmed view of step 2. The guard takes step 4 by then, on a view of step 3 that holds their true digests, and only this view can be confirmed. A member of $`X`$ fails (V3) on it, so in a win all of $`X`$ fall before anyone takes step 5. Count $`X`$ beside $`F`$ as fallen from the numbering on, for draws, masks, the closing and the abort at more than $`f`$. Lemma 1 keeps the true falls, since the guard may lie in $`F`$. The others agree on all common seeds, and steps 3 to 5 stand, with one verdict and one opening for each party by Lemma 1 (a). At a fall the pads of entries on other views of step 4 are set to fit the one opening. Against quantum queries, before level (iv) is hidden, let the game form the key of each group of standing parties outside $`X`$ at each numbering, so that it is listed also if a member falls before step 8. A group keeps at most $`R_1`$ keys, and these calls count in $`n`$. Only $`\rho`$ and $`\mathbf{A}`$ are drawn ahead. The salt is drawn at the numbering, where its entry is unread, and the cells under piece and noise at this salt get fresh values, by Reprogram lists at the mass $`2^{-512}`$. This gives $`Z^+`$, and the split by $`F`$ acts on draws of the game.

*Releases.* A signer that never falls has responded, so it passed rule 3 and (V10) on the first session, which completed alone, and no preimage is late. (For quantum queries Lemma 1(a) of the lift fixes all pads, and due bits read them.) Hence the tag is sound and all of $`H = S \setminus C(\tau_{\rm o})`$ bound this session. All processes of a member have one bit there, and (V11) stops a bit 0. This is adaptive Lemma 1, without its second kind of waiver.

*Games 5 to 10.* A reply to Reveal is uniform until $`\tau_{\rm o}`$, when the listed sd of each member of $`H`$ shows, so all of $`H`$ send their veiled images then. A signer that falls earlier shows nonces from fresh strings. The opening is fresh if it comes by a message, or by the fall of a signer at whose place the digest of one of its tokens on this list is listed. Else the veils with the fallen signer make the images of $`H`$ uniform and independent of $`\Omega`$, which is the second case of Game 8. If several sessions complete at once, the tag has no due bit, and $`\Omega`$ and later falls cost what $`\Lambda'`$ counts. Bits come once for each token, and $`\Lambda'`$ counts hot attempts and no responses, so further responses of copies add nothing. Against quantum queries Games 6, 7, 9 and 10 change draws of the game and set entries that are hidden until a fall, so they hold against the shadow. Game 8 is step 13 of the lift at fresh openings, and other picks are read by classical calls within $`n'`$. Pads at places outside $`H`$ are entries of the game or lie in $`\Pi`$. The solver for MLWE is that of [claim K7](pingo-adaptive-keys.md#2-the-lemma), and the solver for ST puts $`\mathbf{t}^\circ = \mathbf{t} - \mathbf{t}'`$ at the closing of key generation and keeps all writes.

*With B2.* Refuse a value of B2 that a standing sender has not sent. Each step of Respond makes one such test, at $`2^{-256}`$, which $`e_{\rm F}`$ holds. In a waived release a member $`j`$ of $`H`$ with the due bit 0 has fallen, and each signer that never falls responded after this fall. So the list had not ended. A good signer among them bound the session by $`\tau_{\rm o}`$ in its one process, so its state was pending. This gives (a). Part (b) follows as there, where the first game reads falls at the naming and stops at a false value that passes before the leak. Until then the code of $`j`$ has one bit. A party that never falls confirms each view of step 2 that leads to step 8, so by Lemma 1 (a) all copies of $`j`$ hold the same seeds. Two tokens of $`j`$ under one ssid need equal digests cm, and the second game stops at a collision and at equal seeds. For classical queries it first stops at a foreign query on a value $`v_j`$ or a token, at $`Q_h^22^{-512}`$ over all keys, which takes the place of the late preimages of signing in $`\varepsilon^{\rm F}_{\rm once}`$. It then counts equal seeds for each key, split as in the numbering. For (c) take $`K = C`$: an adversary whose falls all come at the start makes no waived release. $`\square`$

## 7. A later fall

**Proposition 4.** (1) Take a list with a nonempty set $`E`$ of signers that are copied between Commit and Reveal, or between Offer and Commit if their bytes of Commit repeat or the new states are copied again after Commit, with one approval. Let the seeds of pieces of all other signers of the list be read at any later time, while these copies can still run. Then the adversary gets the key. (2) Let all parties but those of a nonempty set $`G`$ be copied before step 6 of a run that ends with a certified key, and let the identity keys of $`G`$ be read later, while the copies can still run. Then the copies certify a key that the adversary alone holds, above the same view of step 1.<sup>proof, [measured](../code/calc/security/resets-lift-ramp-play.py)</sup>

*Proof.* (1) The seeds give the shares of the others and their pair keys, and so all gates and masks between them and $`E`$. Run copies of $`E`$ through sessions on the approved message with different sums. All use one token, so one nonce for each attempt, while picks and bits are new each time. Take two sessions in which all of $`E`$ accept one attempt $`k`$, with picks $`c \ne c'`$ whose difference is a unit. Masks inside $`E`$ cancel in each sum of responses, so the two sums differ by $`(c - c')\sum_E\mathbf{x}_i`$ in the first part, modulo $`q`$. With the other shares and $`\pmb{\phi}`$ this gives $`\mathbf{s}_1`$, and $`\mathbf{t}`$ gives the rest. (2) The opening of a party is fixed by the view of step 1, and the first run has shown it. A member of $`G`$ sends an entry of step 5 that cancels these openings and adds the image of a key of the adversary, which signs steps 5 to 8 for $`G`$. $`\square`$

We ran this on a model at 7 of 10 with the true ring. Two signers were corrupt, four were copied, and the good one was corrupted after its session. One or two resumed sessions gave all 1,280 coefficients of $`\mathbf{s}_1`$ on three seeds, and the stock verifier accepted a forgery. Copies from before Commit served as well on their old bytes. On new bytes they gave no key while each new state ran once, and the key in 2 or 3 sessions once the new states were copied again after Commit. With no fall of the good signer, copies passed Flag once the test of rule 3 was left out. With a later corruption, copies from before step 5 or step 6 had the planted key certified on three seeds of three, also with nobody corrupt at the start and one identity key read; copies from before step 7 were refused at (V5). With no fall of the good party, copies from before step 5 or step 6 stopped at the echo.<sup>[measured](../code/calc/security/resets-lift-ramp-play.py)</sup>

A good party cannot therefore be defined as one that merely stands until it has bound or certified. At $`\lvert E\rvert = T - f`$, with $`f - 1`$ cheaters, the static budget is met throughout the session, and yet one fall afterwards puts the key in the attacker's hands.<sup>[measured](../code/calc/security/resets-lift-ramp-play.py)</sup> By Theorem 2, the record and the leak are worth no more to an attacker than the fall of any party. Unlike [unaided Moulin](resets-lift-moulin-unaided.md#6-the-corollaries-and-a-later-fall), the ramp shows no response on a branch its guard has not bound. The risk comes from a copy that can still run on another session.

Copies from before step 3 also reach the first key. After the corruption, cheaters deal them new seeds under the known salt, so their key checks read the old hidden pieces beside pieces of the cheaters' choice. In the steps of the specification, with the best of $`2^{15}`$ hashed seeds for each of 49 pieces, 0.53 of the checks of one party failed, and 2,000 verdicts gave the direction of the sum of its 20 hidden pieces, in the second part at one root, with a cosine of 0.93. With no fall of the good party the copies stopped in step 4. On normal draws, 98,304 replays of all seven copies at each of the 128 roots, $`2^{23.6}`$ in all, gave $`\mathbf{s}_2`$ to an error of 0.18, then all 1,280 coefficients of $`\mathbf{s}_1`$ and a forgery under the first key. A quarter of the runs left an error of 0.34 and no key with this solver. The search draws $`2^{22.1}`$ pieces for each replay. The replays run no protocol steps and draw the best seed from its distribution anew each time.<sup>[measured on a model](../code/calc/security/resets-lift-ramp-verdicts.py)</sup> [A journal of replies](resets-glaze.md#35-a-journal-for-runs) at all honest parties removes this move and part (2) of the proposition.<sup>[proof](resets-glaze.md#35-a-journal-for-runs)</sup>

**A variant: gates that a fall does not give.** The mend is a signature key that the good party erases. We take the bound form with no veils. A fall now shows the seed, the seeds of pieces, all supplied bytes and the memory of each process and stored copy at that time, and no value that was erased. Bytes are *secret* if they are uniform, were not supplied, serve no other step, and the fall of their party does not show them, also not through a state of their source in a memory or stored copy, as for [link draws](resets-general.md#2-link-keys). We take that no other fall shows them and that the source does not serve them again after the fall, so the game knows at each fall what stays hidden. The variant adds 64 more to the first of the row's five bytes wherever they stand, as bound sessions add 128, so did and gid hash it, and a group that moves to it needs new seeds.

*Signing.* Let the handle be the digest of a one-time hash-based signature key that is drawn from $`v_i`$. **Offer also sends the *tag* H("handle-tag", [$`k_{il}`$, gid, $`\mathit{hd}_i`$, $`i`$, $`l`$], 32) for each other party $`l`$ of the key, and Commit refuses unless 32 more bytes are the exclusive or of the tags toward it on the listed handles.** Without tags the coordinator lists a handle of its own at the place of the good signer, and part (1) of Proposition 4 works again. At 5 of 7 this gave the key and a forgery, and under the test of tags the copies refuse at Commit.<sup>[measured on a toy](../code/calc/variants/ramp_gates_inputs.py)</sup> Reveal also signs ssid under the one-time key, and Flag tests these signatures. The signer erases the bytes of its offer in the act of Offer, and $`v_i`$ and this key in the act that binds, refuses, fails a draw or drops. **The key has a *tweak* of 32 bytes from $`v_i`$, which stays secret until the signature carries it. Each chain step, the handle and the signed digest hash gid, $`i`$ and this tweak,** and a chain step also the numbers of chain and step. The signed digest also hashes the handle, so that a call under it names one key before the tweak has shown. So a call on a chain or a digest meets one place of one key once the tweak has shown, as in [the lemma on one-time signatures](certificates.md#3-fewer-bytes), which follows [Hülsing, Rijneveld and Song, 2016](https://eprint.iacr.org/2015/1256). Before that it needs a guess of the tweak beside a chain value or a collision of digests. The chains are Winternitz chains on a digest of 48 bytes, which gives 96 digits of 4 bits and a checksum of 3 digits, for 99 chains of 15 steps. With values of 32 bytes a signature has 3,200 bytes, the tweak included, and the tags of an Offer have 288 bytes at 7 of 10 and 768 at 17 of 25.<sup>[computed](../code/calc/variants/ramp_gates_inputs.py)</sup> In each session a signer sends one signature and receives $`T - 1`$, which are 19,200 and 51,200 bytes, where [the bound form](resets-glaze.md#31-four-rules) adds 368 and 848 to the bytes received. Each Offer takes 1,485 chain steps.

*Key generation.* A signature key from secret bytes does the same, if step 1 lists it, it signs steps 2 to 7 in place of the identity key, (V2) takes it from the signed entries of step 1, and the party erases it with the run string in the act that signs step 8 or drops the run. **This *run key* is drawn from the run string,** so the 32 bytes of the run are the secret ones. The party erases them in step 1, and an abort counts as a drop.

Tables A and B are [tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). They list each step whose inputs change, and *the base* is [the specification](../specs/rime-wider.md#bound-sessions) with bound sessions, whose tests all stay. (The theorems above add no step to this base but those of the veiled form, which [the adaptive file](rime-wider-adaptive.md#5-the-late-binding-form) prints.) As there, a message that fails (V2) or (V8) changes nothing, and any other refusal ends the run or uses up the offer or state.

**Table A.** Signing. To *wipe* an offer or state is to erase $`v_i`$ and all values of the one-time key but the handle and a signature that was sent, and each state of a hash call that has read $`v_i`$ or the bytes of the offer.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each step | the form | formed | **the row in the record of the key;** no request names it |
| Offer | gid, name | as the base | a repeated request gets the stored reply or none |
| | 48 bytes | trusted | **its own source, never a request;** uniform and secret, so **no memory or stored copy, older or later, holds a state of the source that fixes them, and the source never serves them again, also after a fall;** they serve no other step and are **erased in this act** |
| | $`v_i`$, one-time key, tweak, handle, tags | formed | **each start of a chain and the tweak is an output of its own,** H("once-key", [gid, $`i`$, $`v_i`$, number], 32); the handle hashes the whole public key; one tag for each other party; **all lie in memory only** |
| Commit | offer, $`S`$, handles, 48 bytes | as the base | (V8) and (V12); **an offer enters one Commit,** and $`v_i`$ moves to the state |
| | 32 bytes | tested | **the exclusive or of the tags toward it from all other members of $`S`$, each on the handle at the place of its sender,** under its own pair keys, in constant time; a tag names no list, since it comes first; co-signers may commit on several lists that hold this handle, and its owner signs on one |
| Reveal | state, digests, sum, approval | as the base | (V8) and (V9) |
| | ssid, gates, covers, signature | formed | it signs this ssid, **and wipes in this act;** a repeated request gets the stored reply or none |
| Flag | state, seeds, 32 bytes of gates | as the base | (V8), (V13), and (V10) after the next row |
| | signatures | tested | **one from each other member of the kept $`S`$,** in order and of the fixed length, **on the ssid that it bound, under the kept handle at this place,** before all work on seeds; it forms gid and the place, and takes the tweak from the signature; ssid names key, list and session; the key signs in Reveal alone and its one signature goes to all signers, so the digest names no step and no receiver |
| Respond | all | as the base | (V8) and (V11) |
| a refusal or a failed draw at Commit or Reveal | none | formed | **it wipes in this act,** unless (V8) has left all as it was |
| drop | time, or a word of its host | trusted | a clock outside the image; **it wipes each offer and state that waits too long or is dropped** |
| start again | none | | no offer or state comes back; a generated key has no store, and a dealt key lies outside |
| the coordinator | record, message | as the base | |
| | handles, tags, signatures | free | one reply from each party that it asked, of the length that it forms; it hands each signer the sum of its tags and all other signatures, and a failed test of either names nobody |
| | all other replies, the signature | as the base | |

**Table B.** Key generation. To *wipe* a run is to erase its run string, each value rnd, each state of a hash call that has read the run string or the 32 bytes, and all secret values of its run key, such as the seed, the expanded key, and the nonces, their seeds and all products of its signatures. Each signature takes rnd by rule 4. Each entry goes to all, so its signed string names no receiver, and an entry of step 1 names no run, since it comes first.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| 1 | description, with the form | trusted | its caller, as the base, with (V1); **did hashes the form, and no request names it;** a repeated command starts a new run on new bytes |
| | 32 bytes | trusted | as the bytes of Offer; **one draw, erased in this act** |
| | run string, run key, body | formed | ML-DSA-87.KeyGen_internal on Draw("run-key", 0, 32), a sixth name under draw, whose input has a length of its own; **the body ends with the public key, and the identity key signs all of it;** all lie in memory only |
| 2 | entries of step 1 | tested | (V2) under the identity keys of the description |
| | run keys of the others | free | 2,592 bytes in each body that passed; kept with the view of step 1, which hashes them |
| 3 to 8 | entries of the step before | tested | **(V2) under the kept run keys, and under no other key** |
| 2 to 8 | all other fields | as the base | (V3) to (V5) and (V7); each step once, and a repeated reply gets the stored entry or none |
| 2 to 7 | its signature | formed | under its run key |
| 8 | its signature | formed | **under its identity key,** on kid; **it wipes in this act** |
| last delivery | entries of step 8 | as the base | (V2) under the identity keys |
| an abort | none | formed | **it wipes in this act** |
| drop | time, or a word of its host | trusted | a clock outside the image; **it wipes** |
| start again | none | | no run comes back |
| the coordinator | entries | as the base | lengths only, with 2,592 bytes more in step 1 |
| CheckRecord | description | trusted | the relying party's own, with the form; **all keys come from it** |
| | record, certificate | as the base | no run key enters |

*What it should give.* Call a signer a *safe* guard of a list if it is good for it, stands at the first Commit on it that passes, the bytes of the offer with the handle at its place are secret, and at its fall this offer or state is wiped. Call a party a safe guard of a view of step 1 if it is good for it, stands at the first step 2 on it that passes, the bytes of the run with the body at its place are secret, and at its fall this run is wiped. A stored copy counts as a process, also if it never runs. **Conjecture.** Under the rules of this variant (tags on handles, a one-time signature key with a secret tweak under each handle and a run key in key generation, drawn from secret bytes and wiped in the act that binds, certifies, refuses or drops), the classical bound of Theorem 2 holds where each list and view has a guard or a safe guard, with the $`Y`$ of the released win for all four wins, and with added terms for forgery under one-time and run keys, for calls on erased bytes and for tests of tags. So a good signer whose bytes were secret would guard its list for all time once it has bound and erased.

By the tag and by (V2) the handle or run key at the place of a safe guard is one that it made. It signs once for each step, and nobody signs under an erased key. So parts (a) and (b) of Lemma 1 hold for all time on views that reach step 5, and each Flag that passes is on the session that the guard signed. After the fall this session need not complete first. But it was fixed before any seed on the list opened, so the game can plant when the last token of $`H`$ that it lists opens, if all are tokens on this list (else no Flag passes). The game picks this session with no guess. If a signer of the list has fallen as a safe guard before a seed of $`H`$ opens there, it takes the session that this signer signed, or none. Else it takes the first completion. It aborts at a Flag that passes on any other session, in place of the abort after Lemma 1. A preimage at a place outside $`H`$ is late from the signature of the guard on. Members of $`H`$ need not have bound this session then. So all four wins take the $`Y`$ of the released win, where the flip moves the coin of a member of $`H`$ that sent no bit on it.

At the corruption the game opens all values but the erased ones. Copies can still answer further attempts on the true session, which $`n_{\rm rel}`$ prices. For classical queries the bound gains a term near $`Q_h2^{-255}`$ for forgery under a one-time key, with $`Q_{\rm off}^22^{-257}`$ for equal tweaks, a term near $`Q_{\rm off}Q_h2^{-383}`$ since a call under the handle meets all handles of $`i`$, a term for forgery for each run string, where the forger goes on after a corruption that finds the run wiped, terms for calls on erased bytes, and $`2^{-256}`$ for each test of tags.

*Free fields.* A run key at a place whose party has fallen may be any string, since the proof reads only the keys of standing parties and of safe guards, which their signed entries fix. The coordinator holds no secret. A refused (V2) or (V8) reads public values only, and all other refusals end what they test. A proof needs erasure, which no theorem here uses.<sup>sketch</sup>

*What it does not give.* The coordinator can keep an offer, a state or a run waiting until the clock drops it. A fall in this time shows the one-time key or the run key, and Proposition 4 applies. A signer that carries its next handle always holds such an offer. Copies from before Commit whose bytes of Commit repeat, or from before step 2, can start after the fall on a list or view with a key of the adversary, which has no guard. So can copies on new bytes that are copied again after their Commit, and after the fall each new list needs a guard of its own. A source that repeats makes an erased key again. While the party stands it then counts as hit, and after its fall the adversary reads the bytes. A repeat after a fall lies outside the sketch also beside another guard, since two signed sessions can then wait when the seeds open.

*What dropped rules give away.* In the model above the attack of part (1) of Proposition 4 still works under the one-time signatures when the bytes of the offer are known: it found the key on 3 of 3 seeds, and with erased bytes the copies were refused at the signatures.<sup>[measured](../code/calc/security/resets-lift-ramp-play.py)</sup> [A toy](../code/calc/variants/ramp_gates_inputs.py) at 5 of 7, with chains of full size, plays the attacks of Table 3: each of the 40 drops gives what the table says, and its play fails under all rules, on one seed each. One party is corrupt, all others that take part but one are copied, and a fall shows each string in the memory and on the disk of the good one. The moves of the last paragraph work under all rules, each on 3 of 3 seeds, but for the repeat beside another guard, which has no play; so do known bytes.<sup>[measured on a toy](../code/calc/variants/ramp_gates_inputs.py)</sup>

| Rule dropped | What showed |
|-|-|
| Offer: the form from the record; own bytes; their erasure; a source outside the image; memory only | the key |
| starts apart from the tweak | the key |
| the tweak in the signed digest; in chain steps | the key, on a digest cut to 3 bytes; a value one step below a signature, on chains cut to 20 bits |
| Commit: the test of tags; the handle in a tag; tags of all members | the key, on a handle of the adversary |
| one Commit for an offer | the key, since 40 signatures under one key gave a further one |
| the wipe at Reveal; at a refused Commit or Reveal; at a drop of an offer or state; of $`v_i`$; of the chains | the key |
| Flag: the test of signatures; from all members; the own ssid; the kept handles | the key |
| step 1: the form from the description; own bytes; their erasure; a source outside the image; memory only | a planted key |
| one draw | if all sources repeat the 32 bytes of a run, with no corruption: the salt before step 2, on a body that one process holds |
| the run key under the signature of step 1; the kept run keys; no identity key on steps 6 and 7, both dropped | a planted key |
| no identity key on steps 3 to 7, all dropped | a copy signed step 8 on other seeds under the known salt |
| the identity key at step 8 | an honest certificate was refused |
| the wipe at step 8; at an abort; at a drop; of the run string; of the run key | a planted key |
| CheckRecord: keys from the description | a key of the adversary passed with no party |

**Table 3.** What each drop, of one rule or of a named set, gives away. Each row with a play works without its rule and fails under it.<sup>[measured on a toy](../code/calc/variants/ramp_gates_inputs.py)</sup> The plays on the tweak in digest and chains are searches: on six more seeds each, a search works on all six without the rule and on none under it.<sup>[measured on a toy](../code/calc/variants/ramp_gates_inputs.py)</sup>

The ends in a tag serve the step on handles, and completion still rests on (V13), since the signature of a hit signer proves nothing. In the toy accept bits are coins, nonces are narrow, identity keys, run keys and ML-KEM are ideal, and there is no key check.

## 8. Limits

- The count $`R_1`$ is a premise. A cap on runs does not enforce it (a resumed copy starts no run), but [a journal outside the image](resets-glaze.md#35-a-journal-for-runs) does. A possible variant makes pair keys, group keys and own keys 64 bytes long and adds nothing to the traffic. The proof's steps are unaffected, and 512 is substituted for 256 in the terms $`B(R_1h_0^2, 256)`$ and $`B\big(R_1\tbinom{h_0}{2} + R_1, 256\big)`$ of $`\varepsilon_{\rm hid}`$. With $`R_0 = 1`$, the term for gates now dominates from around $`R_1 = 2^{8}`$ upward. The search in ST stays larger than the small terms of Theorem 1 until $`R_1 = 2^{34}`$ for 7 of 10 and $`2^{36}`$ for 17 of 25.<sup>proof, by the same steps; [computed](../code/calc/security/resets-lift-ramp.py)</sup>
- A stored copy holds its list or run open, and no step shows that a list has ended.
- The tokens a signer has on a list all share its veils. Should the guard fall after the list has ended, a second token of a standing signer can open, and the difference between its two images becomes visible. Were this signer to fall later, the game would need two short nonces with this difference of images. In consequence, Theorem 3 imposes more on such lists, but nothing extra if Commit takes no bytes. We have found no attack here, since the second nonce meets no test. In the bound form, which has no veils, Theorem 2 covers the same schedule.
- The bound form keeps the guess, as cells still open one by one and [a part of it is forced](rime-wider-adaptive.md#4-a-part-of-the-guess-is-forced). The veiled form is not in the specification or the code, so Theorems 1 and 2 are the ones that apply to them. For the veiled form, the only bound on waived releases is the guess of part (c) of Theorem 3. That form has no bound for the released or the strong win, and none on the family.
- Theorems 2 and 3 are stated for the padded opening. A bare digest is followed through for Theorem 1 only. Under adaptive corruption, then, all it has is Lemma G, with guards that are never corrupted. Opened points and rewinding are left aside. With group estimates, Theorems 1 and 2 hold with the padded opening and $`KT^2Q_s`$ masks, Theorem 2 read at $`f = T - 1`$, and at $`f = T - 1`$ a list with one honest signer tolerates no hit on that signer.<sup>[proof, Theorem 2 (d)](rime-wider-groups.md#6-quantum-queries-adaptive-corruption-and-cloned-state)</sup>
- For keys from a dealer who is honest and never corrupted, [Theorem 4 (b) and (d) on dealt keys](rime-wider-dealt.md#2-the-theorems) proves Theorems 1 and 2 with deals for views and with its own form of the terms that are paid once. In the case where seeds serve further descriptions, [Theorems 2.3 to 2.5 on second committees](second-committees-rime-nunatak.md#23-the-theorems) prove them for keys from key generation, under duties of the hosts and at larger counts.<sup>proof</sup> Both results are stated for the ramp, and the veiled form has no dealer.
- Not addressed: a dealer or a second description with [group estimates](rime-wider-groups.md#7-limits), a second description for the veiled form, time, faults and unequal builds. Solvers precompute up to $`R_0N^2`$ encapsulations and compare each field of a query with lists that grow with $`n`$. This is cheap only in quantum-readable memory.

The Lean development formalises the rules as games. It proves [Small range with depth](../lean/Quantum/Statement/SmallRangeDepth.lean) at a weaker constant, with the calls of a host unrolled in sequence, and it proves Theorem K1 in [a near form](adaptive-quantum-kem.md#how-the-lean-model-differs). There are no Lean results on copies of this design.

ML-KEM (NIST, FIPS 203) encapsulates the pair keys. The one-time signatures in the variant are built from Winternitz chains, and Chernoff's bound underlies the abort at more than $`n_{\rm rel}`$ closings.
