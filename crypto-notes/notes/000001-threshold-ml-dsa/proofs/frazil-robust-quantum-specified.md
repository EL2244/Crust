# Robust Frazil as specified, against quantum queries

Here we bound the probability of a forgery against the parties of [robust Frazil](../specs/frazil-robust.md), cited as [S], on sections 1 to 6 of [the specification of its tools](../specs/exact-robust.md), cited as [R], for an adversary that can query all hashes in superposition, under both static and adaptive corruption. The argument draws on sections 3, 5 and 8 of [the adaptive proof](robust-seeds-adaptive.md) [A], on [its form for the specification](frazil-robust-adaptive-specified.md) [C], on [Frazil as specified against quantum queries](frazil-quantum-as-specified.md) [Q], on [the lift of the engine](seed-engine-quantum.md) and on section 2 of [the ledger](seed-engine-falls-quantum.md#2-the-ledger), whose notation it adopts.

In Theorem 5 of [A], salts are derived from an own key and fresh bytes and placed inside the name of a batch, while coins come from the chain's answer. At each of these places the parties of [S] insert an extra hash. Because the hashes behind the salts forward 64-byte strings, they can be hidden level by level without visibly affecting the bound. The remaining two forward digests, which the rule for hash chains is able to track. For the two labels that refer to their key only through a digest, the bound counts set-ups.

## 1. The theorem

**The game** is that of [Theorem 1 of [C]](frazil-robust-adaptive-specified.md#1-results), with its premises, the caps $`R`$ on set-ups and $`G`$ on runs of key generation among them. Time shows the lists of refused strings, as there. The adversary is one of [the quantum model](seed-engine-quantum.md#1-model-and-counts), with $`Q`$ queries in depth $`D`$. In the *static* game the corrupt set is fixed ahead. Two duties of [section 1 of [Q]](frazil-quantum-as-specified.md#1-the-theorem) join. Section 9 of [S] lists them, and no step tests them. By (Q1) all set-ups have one list of $`N`$ holders, with one ML-KEM key each, in one order that callers fix before the first set-up and that does not follow from the keys. A corrupt holder may give its key late. So all keys have one profile. Keys for claims are new in each set-up. By (Q3) whoever uses a key tests on the reports that the terms name Keccak.

**Counts.** $`Q_a \lt 2^{65}`$ counts the attempts under one key on which an honest holder sends Commit, and $`n \le 2^{125}`$ all classical calls, strings, showings and writes, those of the wrappers below among them. $`N_s`$ counts the salts of batches and key generations, $`Q_t`$ the tests of Join and Verdict in key generation, and $`n_{\rm r}`$ the roots of tallies. $`R'`$ counts the keys on which an honest holder starts a process. It is at most $`G`$, and at most $`R`$ if a set-up serves one key, as section 1 of [S] asks. Put $`n_{ct} = RN(N - 1)`$, $`N_k = Rn_0`$, $`N_B = R'\sum_{i = 2}^{f + 2}\binom{N}{i}`$, $`N_\ell = R'\binom{N}{2}`$ and $`N' = n_{ct} + N_k + N_B + N_\ell`$. A letter with a holder as its index, such as $`s_j`$ or $`\delta_j`$, is a value of [S].

**Terms.** Let $`\mathsf{luck}(\varepsilon)`$ be the term $`\mathsf{luck}`$ of the lift with $`\mathsf{HC}(\varepsilon)`$ as its only such term and $`NN_s`$ for $`N_s`$. Take $`\varepsilon_{\mathsf{call}} \lt 2^{-249}`$, $`\varepsilon^\circ`$, $`\omega`$, $`\Lambda_{\rm n}`$ and the reading of $`\Lambda_\alpha`$ from [Q], $`\varepsilon_{\mathsf{lay}}`$ and $`\kappa_{\mathsf{key}}`$ from [C], $`\varepsilon_{\mathsf{tal}}`$ from [section 8 of [A]](robust-seeds-adaptive.md#8-quantum-queries), and $`(x_L, e_L)`$ from Lemma 2 of the ledger at $`\varepsilon_L = 2^{-255}`$. Put $`\varepsilon_F = (3 + R + R')\Theta2^{-256} + n\Theta\delta`$ and

```math
x_p = 4\sqrt{DQn\delta} + 2\sqrt{sn\delta}, \qquad e_p = (2n^2 + sn)\delta, \qquad y^+ = \mathsf{Col} + n^2\delta + \Big(x_p + \sqrt{e_p + RN\,\mathsf{Adv}_{\mathsf{EUF}} + y}\Big)^2,
```

```math
x_2 = 2u\big(1 + \sqrt{2} + \sqrt{R} + \sqrt{R'}\big) + v\big(\sqrt{n_{ct}} + \sqrt{N_k} + \sqrt{N_B} + \sqrt{N_\ell}\big) + x_0,
```

```math
e_2 = \big((4 + R + R')n + sN' + N'^2\big)2^{-256} + e_0 + \mathsf{Col}, \qquad \varepsilon_\ast = \varepsilon^\circ + \varepsilon_{\mathsf{tal}} + \varepsilon_{\mathsf{lay}} + e_L + v^2,
```

```math
\mathsf{B} = \mathsf{Col} + \Theta\delta + G\kappa_{\mathsf{key}}e^{\Lambda_{\rm n}}\Big(2^{-216} + \big(\sqrt{Y' + 2s\omega} + \sqrt{2s\omega}\big)^2\Big),
```

```math
Y' = \mathsf{luck}(n_12^{-319}) + n\delta + Q_a2^{-370} + 2Q_a2^{-160} + n_0^{1/\alpha}e_{\rm s}^{3Q_a}e^{Q_a\Lambda_\alpha}\big(\mathsf{Adv}_{\mathsf{KO}} + 2^{-320}\big)^{1 - 1/\alpha} .
```

**Theorem 1.** On each profile of [S], at $`\alpha = 256`$, the chance of a win is at most $`y^+`$, where $`y`$ is $`\mathsf{luck}(\varepsilon_{\mathsf{call}}) + 2^{-256}`$ plus
- (a) *static corruption:* $`\mathsf{W}\big(\mathrm{Kem},\ x_K + x_L + v,\ \varepsilon_\ast + \varepsilon_F + \mathsf{Col} + (5n + n_{ct}^2)2^{-256} + \mathsf{B}\big)`$, with 1 for $`n_0`$ and $`n_1`$ in $`Y'`$;
- (b) *adaptive corruption:* $`\mathsf{W}\big(e'_K,\ x'_K + x_2 + x_L + v,\ \varepsilon_\ast + e_2 + \mathsf{B}\big)`$;
- (c) *the same by a guess,* for keys that a holder stores which is never corrupted: the term of (a) for each set of $`j \le f`$ holders, with $`\mathrm{Kem}`$ among the other $`N - j`$, and $`\mathsf{W}\big(2R\,\mathsf{Adv}^{\text{IND-CCA}}, x_K, 3\Theta2^{-256} + \mathsf{Col} + (5n + n_{ct}^2)2^{-256}\big)`$ for each pair of holders.

In (b) [phases](seed-engine-quantum.md#5-yedoma) may stand for weak tests. All solvers hold a private random function and compare each query with their lists, and the forger of (b) runs the tests of $`\mathcal{A}^\ast`$.<sup>proof</sup>

Leaving aside the roots and $`\log_2G`$, the bound loses 0.69 bit relative to key-only forgery at $`2^{-128}`$ in (a) and between 0.70 and 0.77 bit in (b), as in the classical-query case.<sup>[computed](../code/calc/variants/frazil_robust_quantum.py)</sup>

**Table 1.** Base-2 logarithms of all oracle terms, rounded up, at $`Q = 2^{128}`$ and $`D = 2^{64}`$, for one set-up, one run of key generation and one key, at $`n = 2^{100}`$, $`N_s = 2^{69}`$ and $`Q_t = n_{\rm r} = 2^{76}`$, with the advantages put to zero and the far end left in. *Priced* takes each advantage against ML-KEM or ML-DSA-87 as a search for 32 bytes, at $`4DQ/2^{256}`$. At $`D = 2^{40}`$ all entries are 24 lower, or 25 for priced weak tests. [The search among challenges](quantum-lift.md#510-the-recipe-lifted) that any stock key faces has $`-33`$.<sup>[computed](../code/calc/variants/frazil_robust_quantum.py); priced figures and the search estimated</sup>

| $`T`$ of $`N`$, $`f`$ | (a); priced | (b); priced: weak tests, phases | (c); priced | Frazil, by Corollary 2 (b) of [Q] |
|-|-|-|-|-|
| 3 of 4, 1 | −54.6; −54.5 | −53.2; −48.9, −52.1 | −53.4; −53.2 | −53.6 |
| 5 of 7, 2 | −54.6; −54.2 | −52.2; −47.2, −50.2 | −51.5; −50.9 | −52.5 |
| 9 of 13, 4 | −54.6; −53.6 | −50.8; −45.4, −47.7 | −46.7; −45.0 | −51.0 |
| 13 of 19, 6 | −54.6; −52.9 | −49.9; −44.3, −46.1 | −41.4; −38.9 | −50.0 |
| 17 of 25, 8 | −54.6; −52.3 | −49.2; −43.5, −45.0 | −36.1; −32.8 | −49.2 |

In (a) the dominant term is the check's, $`2^{-55.0}`$; in (b) it is the one for the ML-KEM secrets, $`2^{-49.7}`$ among 25 holders. Among 25 holders, keys contribute $`2^{-57.7}`$ to (b), shut values $`2^{-61}`$, tallies $`2^{-62}`$, tags $`2^{-128}`$ and the coins of processes $`2^{-216}`$. For up to seven holders, the guess in (c) produces the smaller priced terms. From 4 to 25 holders it loses 2.4 to 20.8 bits relative to key-only forgery. We reuse $`\varepsilon_{\mathsf{call}}`$ from [Q] to keep the columns comparable. Because key generation on $`f + 1`$ slots does not fold, no call here needs more than $`2^{-251.1}`$; with that share, (a) would drop to $`-56.0`$ and (b) by less than half a bit.<sup>[computed](../code/calc/variants/frazil_robust_quantum.py)</sup>

## 2. Labels and strings

By [premise (A1)](frazil-as-specified.md#1-the-theorem) the labels split $`H'`$ and $`F`$ into independent oracles, and an entry is the whole stream of one input. We write a prefix where two labels share a name.

**Table 2.** The labels that holders call, with the hidden string that an input holds.

| Row | Labels | Hidden string | Fields that name it | Step |
|-|-|-|-|-|
| process | start; firm-own; firm-draw, firm-hedge; seed-engine/salt, firm-salt, frazil-robust/salt | fresh bytes; the $`s`$ of a start; $`k \Vert k'`$; a draw, or the fresh bytes of a key generation (64 bytes each) | none is used | Lemma 1 |
| stores | keys, own, stored (both prefixes) | stored forms, shares | | step 0 |
| set-up | setup-salt, setup-coins; setup-pair | fresh bytes; two secrets of ML-KEM | set-up, pair | step 2 |
| L1 | setup-key, cover-key, setup-send, setup-echo, join, seed-engine/pad, verdict | a pair key | set-up, pair | Lemma 3 |
| L2 | source, mask, blind, release, runmask, runblind, firm-word, firm-acct, firm-veil; **firm-key** | a seed | set-up and set; **the set alone** | Lemma 3 |
| L3 | long | a key of pages, 64 bytes | none | Lemma 3 |
| L4 | firm-layer; **firm-pad** | a key $`k_B`$ | $`\mathsf{kid}`$ and $`B`$; **$`B`$ alone** | Lemma 3 |
| L5 | frazil/pad | a layer key | $`\mathsf{kid}`$, pair | Lemma 3 |
| heads | name, keyname, chain of the engine, run, attempt, list, step, beside, pair, sketch; firm-name, -salts, -held, -tally, -spot, -rows, -statement, -account, -account-coins, -summary | none | | Lemma 2 |
| names | digests of the set-up, profile, claims, firm-holders; pieces, move; firm-key-name, -pad-name, -word-name, -acct-name, -veil-name | seeds, inside an echo | | Lemma 3 |
| coins | firm-coins | none | | Lemma 2 |
| tallies | firm-commit, firm-root, firm-lock | a salt; $`s_j`$ | name, digest, sender; $`\mathsf{rid}`$, $`j`$ | Lemma 4 |
| shut | frazil/chain, keeper, reject, lock, body, tag; seed, commit, leaf, the streams of the sampler | Table 3 | Table 3 | Lemma 5 |
| shift | shift | the coin | $`d_1`$ | step 6 |

The labels sums, weights, root and letter take public inputs or leaves, and no step reads them. A step is *free* in the sense of the ledger. The steps that read calls of the adversary are the tests on digests of row *stores* and those in Table 2 of the ledger, which section 4 takes in order. In [C] they also take these forms: the stop at short challenges, Lemma 3, the stops on fresh bytes in [Lemma S1](yedoma-as-specified.md#2-the-engine), the entries under a root in Lemma 2 (a) of [A], the paragraph *Targets* with the event $`\mathsf{E}`$, the stop at $`\zeta`$ and the unread pages behind the margin. Steps 2 and 6 and the lemmas below replace these. All other steps cut entries into values, put parties and programs into the class of [A], change the adversary or count views, so they are free.

Lists of refused strings are classical messages. Up to step 3 honest code forms them from streams that it reads at cells, and from then on those under hidden keys are drawn apart from all values. Lists under term keys are messages in both games of Lemma 5. In the second one a list under a shut key comes from an entry under a symbol, so it is drawn apart too.

[Table A of [A]](robust-seeds-adaptive.md#1-results) holds, with pages for long streams. No program has a link, so $`n_\rho`$ is idle, $`\ell = 256`$, Lemma 2 checks the caps on a batch, $`R`$ and $`G`$ cap the runs, (Q1) gives the one profile, which has no option, and no key is dealt.

## 3. Six lemmas

*Lemma H* is [Lemma 1 for helped Gyre](gyre-helped-quantum.md#3-two-tools), read at the length of the strings as in the ledger. A *wrapper* runs the adversary and answers each query by one call or from its state, so it has the same $`Q`$ and $`D`$. In the *drawn form* of [S] the salt of a batch or key generation is 64 drawn bytes, and the salt of a tally or a leaf, each $`s_j`$ and the 32 bytes of a signature are drawn when they are first used.

**Lemma 1 (coins and claims).** Take a still game on [S] whose event reads no string of row *process*. (a) The pair $`(x_p, e_p)`$ leads to the same game on the drawn form, against a wrapper. (b) There an honest holder takes a signature under the key for claims of a holder that is honest then, on a string that this holder did not sign, with chance at most $`RN\,\mathsf{Adv}_{\mathsf{EUF}}`$. If the game ends as lost at this event and hands over each string that a holder signs, the wrapper may hold the seeds of all these keys.<sup>proof</sup>

*Proof.* (a) The four kinds of [Table 1 of [C]](frazil-robust-adaptive-specified.md#2-the-coins-of-a-process) are four levels, and the fresh bytes of key generations join the last. Use Lemma H (a) once for each level, in order, at $`\varepsilon = \delta`$. The use of a string stands at its draw, so it then gets all inputs under the labels of this use that hold it in the field of its kind. Honest code reads it nowhere else, and a corruption shows it. Honest inputs under one string differ, so after one level the strings of the next are unread entries under symbols, which are fresh draws. A call under `firm-own` also holds the seed. Index this entry by its symbol alone, and write it at the full input at the corruption. This is exact, since the other entries under the symbol are unread. A level with $`N_i`$ strings has $`m \le N_i`$, and $`\sum_iN_i \le n`$ gives $`\sum_i\sqrt{N_i} \le 2\sqrt{n}`$. The additive terms sum to $`(1.5n^2 + sn)\delta`$, which leaves room for $`n\delta`$, the price of dropping a test for zero bytes once its strings are draws.

The last game reads no string before the corruption of its owner. So the wrapper may draw all strings of this holder then, add them to the leak, and list the cells that the code has read, with the drawn values. It answers a query at a cell of a shown string from this list, or else from a table of its own, and passes all others on.

(b) Guess one of the $`RN`$ keys. The solver plays the drawn form with the wrapper, plants its public key and halts at the corruption of the owner. Until then only key generation and signing read the seed, and a signature takes uniform bytes, as the hedged signer does. A signed string holds a digest of row *heads* and values that its signer sends with it or has sent. The summary of a dispute need not follow from messages, since it reads terms in bodies. So let the game keep the list of signed strings and hand each one to the wrapper, which only adds to the view. A string that a holder tests follows from messages. So the wrapper can sign and verify. These calls of SHAKE256 count in $`n`$ and read no hidden value. □

*Clash* is the event that two honest calls under row *heads* have unlike labels or inputs and one digest. So off Clash no digest of a sketch, which stands for $`\mathsf{rid}`$ under `pieces`, is the name of a batch. *Early* is the event that two salts are equal, or that an honest call under `name` or `firm-salts` holds a salt which its party draws later.

The name of a firm batch holds its salts through a digest, so addresses move one entry back. Inputs under `name` keep the addresses of [section 2 of the lift](seed-engine-quantum.md#2-three-lemmas-on-coins). The *address* of an input under `firm-salts` lists each block of 64 bytes that an honest party has drawn as the salt of a batch, with the party, the $`\mathsf{kid}`$ and set-up of the draw and its store. Take an entry under `firm-name`, the entry under `firm-salts` whose digest it holds, and the listed parties whose block stands at their rank among the preparers, with the $`\mathsf{kid}`$ and set-up of the name. The name is *full* if these are $`f + 1`$ or more, agree on profile, $`\rho`$, $`\mathbf{t}`$ and each seed that two of them hold, and hold points of the key of degree $`f`$ **with values in $`\mathbb{Z}_{2^{17}}`$.**

*Lucky* is the event of the lift on honest calls under `chain`, where the coins of a firm batch or run are the entries under `firm-coins` at the digest of the call. It also holds if an honest call under `firm-account-coins` gives $`\zeta \equiv 1`$ modulo 2, for a case of kind 5 that honest calls give behind its $`h_0`$.

**Lemma 2 (luck).** In the drawn form one of these three stops has chance at most $`\mathsf{luck}(\varepsilon_{\mathsf{call}}) + 2^{-256}`$. Off these and the stops of Lemma 3, each tally that closes and each Verdict that completes lies under a full name, and no coin behind it is lucky.<sup>proof; sizes [computed](../code/calc/variants/frazil_robust_quantum.py)</sup>

*Proof.* Follow Lemma 2 of the lift. *The fresh start.* At the draw of a salt for a batch give fresh values to the inputs under `firm-salts` with at most $`N`$ blocks, one of which is this salt. The mass is $`N\delta`$, since such an input names no preparers. The second world reads one table at pairs of an input and its present address, and Early costs $`nNN_s\delta`$.

*The load of coins.* No later point names an entry under `firm-coins`, so it cannot stand in a witness. A digest serves one check, and in each of at most two rings its weights or the coin of one level. Divide the errors of a ring by the largest power of 2 that divides them all, and reduce modulo 2. A *test* lists the check and, for each ring, a nonzero vector over $`\mathbb{K}`$ with one entry for each weight, or a nonzero polynomial of degree 14 or less. A digest is lucky for it with chance at most $`28 \cdot 2^{-256}`$, apart from all others. Each row is a lane of a place, and the first two preparers lie on the wide and the narrow panel of section 3 of [R]. So by section 5 there a round has under $`2^{26}`$ values of pads, and of covers, in each class, and a value of a cover serves at most nine rows. A run has fewer rows than a batch, so a test has under $`2^{60}`$ bits. The proof of Lemma 3 of the lift, on $`2^{512}`$ digests, leaves $`2^{242}`$ nats. So but for $`2^{-256}`$ over this table each test has a share of lucky digests under $`1.02 \cdot 28 \cdot 2^{-256} \lt \varepsilon_{\mathsf{call}}`$.

*One game.* Hand the player all tables outside row *heads* as data. The part holds the points under `chain` and `firm-account-coins`. A witness of the first kind walks from its point down the chain to $`g_0`$, from a run to the last digest of its batch and down that chain, and from $`\mathsf{rid}`$ to the entry of the salts. With no two equal heads these entries are unique. Name and address fix the program, the seeds and the key, the data fix all pieces and the coins at earlier heads, and the points hold the replies. One weight serves 256 lanes along a basis, so a group is zero only if its rows are, as long as all values are integers modulo their power of 2. Pieces, factors and replies are integers, and the clause in bold covers the key. So the share is the one above, and at most $`\varepsilon_{\mathsf{call}}`$ in key generation, as in [Q]. A witness of the second kind adds the entries for $`h_0`$ and $`\mathsf{st}`$. The case in $`\mathsf{st}`$ fixes the place of $`\zeta`$, so the share is $`2^{-256}`$. A batch has under $`2^{16}`$ rounds and carries nothing, and a run has at most 255, so $`w = 2^{20}`$ and $`\nu = 2^{16}`$ serve.

*Closings.* A tally closes after $`f + 1`$ senders that are never corrupted have committed on one digest. Each drew its salt and made all calls behind this digest. All listed parties stored set-up and key while honest. So they agree on seeds, and $`\mathsf{kid}`$ fixes the view of key generation, whose forms $`\bar{e} - r`$ of the key have integer pieces. For key generation this is the paragraph *Tables* in the proof of Theorem 3 of the lift. □

**Lemma 3 (keys).** (a) For static corruption [Lemma 4 of the lift](seed-engine-quantum.md#4-keys) holds at our $`\varepsilon_F`$. (b) After steps 2 and 3 of the ledger, the pair $`(x_2, e_2)`$ takes the place of its Lemma 1. Both lead to a game in which accounts follow Lemma 3 of [A], and all entries under the strings of rows L1 to L5 are read by their owners alone until an owner is corrupted.<sup>proof</sup>

*Proof.* (b) Use the item [*Keys* of the ledger](seed-engine-falls-quantum.md#2-the-ledger) on five levels. An input has one label, so a level takes the largest count of its row.
1. *Pair keys,* with two strings to an input. Then come the stops of Lemma 4 of the lift, where $`\mathsf{Col}`$ reads row *names*, and reads together the labels that give names for one use.
2. *Seeds.* Draw a hidden seed when a first honest holder of this seed stores its set-up, or as a plain string if it is exposed before. This is exact, since section 4 of the lift reads it no earlier. The echoes at this store show that all its honest holders have one copy. All holders that are honest then have joined the set-up, so one that is never corrupted has joined all of them, and they number $`R`$ at most. The cells are the inputs with set-up and set, and under `firm-key` all inputs with the set. So $`R`$ strings share an address. Key generation packs no place, so nothing reads the keys for covers of a set-up before their exposure.
3. *Keys of pages,* at the pair $`(x_0, e_0)`$. When an honest party first forms a name on a set-up, also in step 5 of an account, draw them for all hidden seeds of this set-up, and for a seed that is drawn later at its draw. Now no oracle shows a hidden page or piece, so Lemma 3 of [A] is free, in the form of Lemma 4 of [C]. After it only members of $`B`$ read hidden pieces of $`k_B`$.
4. *Keys $`k_B`$,* owned by all members of $`B`$. If these are honest when one of them first forms the key, it is a fresh draw by its piece at a set $`U \supseteq C(\tau)`$ that misses $`B`$. Draw each piece when it is exposed, and the last ones to fit at the first corruption of a member. This is exact, since one such set is left until then. Off Clash $`\mathsf{kid}`$ fixes the set-up, so $`R'`$ keys share the address $`B`$ under `firm-pad`.
5. *Layer keys,* entries under the symbol of $`k_B`$ that both ends own, with one string to an input.

(a) No hidden key shows. Draw pair keys ahead as there, seeds by their set and the number of the set-up at one honest holder, keys $`k_B`$ by $`B`$ and the ordinal of the key, and layer keys by $`\mathsf{kid}`$ and pair. [Lemma 1 for Nunatak](nunatak-quantum.md#2-proof) serves each level in the same order, at the same counts. □

**Lemma 4 (tallies).** Lemma 7 of [A] holds for the tallies and locks of section 3 of [R], in the game of Lemma 3.<sup>proof</sup>

*Proof.* A party draws a salt at its commit, when name and digest stand, and $`s_j`$ when it forms its note. So it adopts the entry for $`(\text{name}, g, j)`$ or $`(\mathsf{rid}, j)`$ in this draw. Off Clash a name fixes $`g_0`$ and the check, and a party takes each $`g_0`$ once, so it commits once under a name. An input under `firm-commit` starts with name, digest and sender and ends with the salt, so it has one key field whatever its rings are, and an honest commit may be indexed by these three fields. A root names at most $`N`$ heads. The blinds under $`\mathsf{rid}`$ serve one tally of the batch or of its run, and the words of a commit have positions of their own, in pages that no oracle shows. Each nonzero ideal of $`\mathbb{K}`$ or of a ring over $`2^{n'}`$ has $`2^{256} \gt q^{11}`$ elements or more. The value $`s_j`$ of an opener opens at its corruption, as there. □

*Entry, short value, long value, adopts, open, shut, hit* and $`\mathcal{G}'`$ are those of Lemma 2 of the ledger. Let $`\mathcal{G}_4`$ be the game after step 4 of section 4.

**Table 3.** Entries, drawn before the run for all strings in their index. The owners must be honest at the stated time, and else the entry is never adopted. A piece lies at a set $`U \supseteq C(\tau)`$ without the owners, and $`a`$ is an attempt.

| Entry for | true value | short value under | adopted | in |
|-|-|-|-|-|
| $`(d_1, j)`$ | $`\xi_j`$ | frazil/chain | when $`j`$ starts its chain | a piece |
| a chain value | $`\xi'_j`$; $`\sigma^0_j`$ | keeper; reject | when $`j`$ takes this step; forms its body | a piece |
| $`(d, i, j)`$ | $`\sigma^1_j`$ | lock, and tag of kind 1 | when $`j`$ forms its body | a piece of $`\delta_j`$ |
| $`(\mathsf{rid}, a, j)`$ | $`\eta_j`$; the salt of the leaf | seed; leaf | when $`j`$ forms its root | a piece; the draw |
| $`(\mathsf{rid}, a, j, l)`$ | $`k_{jl}`$ | commit | when a first end forms its root | a piece |

Long values are chain values, also under the tag of kind 2, and private seeds. The first three rows and chain values open as in step 6 of [Theorem 5 of the ledger](seed-engine-falls-quantum.md#5-frazil). The other values open when an owner is corrupted, a salt also when it is sent, and the keys and seeds of an attempt in $`\mathsf{K}`$ also at the first honest pass of the run. A tag of kind 0 holds $`\sigma^0_j`$ at the address $`(d, i, j)`$, while the entry for this key has a chain value as its index. So this tag is written.

**Lemma 5 (shut values).** The pairs $`(v, v^2)`$ and $`(x_L, e_L)`$ lead from $`\mathcal{G}_4`$ to $`\mathcal{G}'`$, cut at the first hit. There the steps of [C] on messages hold with this cut in place of the event $`\mathsf{B}`$ of [A] and of the stops on tags, salts of leaves, noise keys, term keys and private seeds.<sup>proof</sup>

*Proof.* A case, also that of an honest prover, can name an item before its owners read it. But accounts follow Lemma 3 of [A] in $`\mathcal{G}_4`$, and [C] drops the tests of a prover on its rows and of an end on its sketch. So parts, sketches and answers of honest holders read no hidden piece, and masks and veils are set at a corruption on the pieces as they then stand. No claim of a dead batch reads the pieces of Table 3.

*The write.* When an honest $`j`$ forms body $`i`$ on $`d`$, draw the piece of $`\sigma_j`$ at $`U`$ in this act. This is exact. Pads come from the simulator of [Lemma Z](adaptive-tools.md#6-zero-sums-show-a-sum-and-nothing-else), a sum that holds $`\sigma_j`$ closes only after $`j`$ has sent or is corrupted, $`j`$ sends one body on a masked kit, and exposed points read no piece at $`U`$. Give a fresh value to the input of its tag of kind 0, which has mass $`2^{-256}`$ over this draw. Off Clash $`j`$ forms body $`i`$ on $`d`$ once, so the class of $`(d, i, j)`$ serves once. The bodies of one answer follow each other, as Lemma 3 (b) of the ledger allows. Lemma 8 of [A] gives the first pair.

*The hiding.* Follow the proof of Lemma 2 of the ledger, where $`\mathcal{S}`$ also holds each written input while its key is shut, and the oracle of $`\mathcal{G}'`$ shows the written tag once the key is open. Adoption is exact for the first three rows as in step 6 there. A holder joins a name once and forms its root once, and nothing that reads a noise key or term key leaves a party before. At the first honest pass of the run each honest preparer has committed in its tally, off the stop of Lemma 4. So it was ready and has formed its root, and the keys of $`\mathsf{K}`$ are adopted before they open.

For (N1) take a wide view up to $`\tau`$ and an input whose owners are honest. It has one key field, since length and the byte for the kind tell tags apart. Step 6 there makes each shut value of the first three rows uniform on 256 bits or more, unless its address is a shut chain value. A written input has no such address. But while the chain value over body $`i`$ is shut, $`j`$ has not delivered this body, so the sum that holds $`\sigma_j`$ has not closed and the key is uniform. A shut noise key or term key is uniform by its piece at a hidden set without its owners. For points of these keys leave under (A2) and as single keys only, on attempts in $`\mathsf{K}`$ after a pass. A shut salt is read through its symbol only.

For (N2) an honest tag of kind 1 or 2 is an entry under a symbol, and so are the streams of the noise and the pads of Commit, which now pass to Lemma Z. Index a leaf by the symbol of its salt and $`(\mathsf{rid}, a, j)`$, show it with the root in all games from $`\mathcal{G}_4`$ on, and write it at the input with the Commit when the salt opens. This is exact, since the other entries under the symbol are unread. A showing in Show, in (Z1) or (Z2) or in a dispute counts as a call at the input of the lock or the body, so short of a hit it passes on an open value only. A chain over a body opens only after those over all earlier bodies, so the summary of a dispute then reads delivered terms only. □

**Lemma 6 (known errors).** Take the game after the writes of step 6. But for $`2^{-256}`$ over the tables, a live position has a known error above $`\eta/L`$ with chance at most $`\mathsf{luck}(n_12^{-319})`$, with $`n_1 = 1`$ for static corruption.<sup>proof; [computed](../code/calc/variants/frazil_robust_quantum.py)</sup>

*Proof.* This is Lemma 4 of the ledger with three changes. The set $`C_0`$ is the corrupt set when an honest party first forms the name under `pieces`, which fixes the seeds whose pages lie under symbols. A value of $`\mathsf{rid}`$ is bad if the errors of all $`n_0`$ first draws, less any one, pass the margin, which has chance under $`2^{-320.4}`$ by section 5 of [A]. With $`2^{42}`$ readers of a page, the tail bound at twice this mean leaves $`2^{148}`$ nats for the union over lists of seeds, so the share is under $`2^{-319}`$ for each $`C_0`$. And the fresh start acts on inputs under `firm-salts`, as in Lemma 2, but with the stores of Lemma 4 of the ledger, which hold no point of the key, and with *full* read on profile and seeds alone. All tables but those under `firm-name` and `firm-salts` are data, so a witness has two entries. The items of a live position are held from *ready* on, so by Lemma 4 they lie under names that $`f + 1`$ preparers have joined which are never corrupted. □

## 4. Proof of Theorem 1

*Step 0.* Put the front end $`\mathcal{W}`$ of [C] into the adversary. As in step 0 of [Q], [Lemma 1 on salts](seed-engine-quantum-specified.md#3-proof-of-theorem-1) turns the tests on digests of row *stores* into tests of equal inputs, at $`\mathsf{Col} + n^2\delta`$, and no deal counts. Equal names of set-ups count as a win until $`\mathsf{Col}`$ pays them in step 3, and off this event names decide the tests. Only the digest under `keys` reads the own key of a share, so the wrapper draws its 32 bytes at the corruption and calls `own` and `keys` on the points that the leak shows. Lemma 1 now gives $`y^+`$, for a bound $`y`$ on the drawn form with authentic claims. We prove (b) first.

*Step 1.* Give up at Clash, Early and Lucky, by Lemma 2. They read honest calls, seeds through their streams and through the test that holders agree on them, and no other hidden string, as in the proof of Theorem 3 of the lift.

*Step 2.* The pairs $`(x_0, e_0)`$ and $`(x'_K, e'_K)`$ are steps 2 and 3 of the ledger, with [Lemma 5 (a) on salts](seed-engine-quantum-specified.md#4-dealt-set-ups-names-and-labels). The set-up is that of the engine, with another digest in its terms.

*Step 3* is Lemma 3, and then the stop at refused spares, at $`\varepsilon_{\mathsf{lay}}`$.

*Step 4.* Pass to $`\mathsf{G}_0`$ of [A], by Lemma 4 and section 4 of [C]. The tests in key generation cost $`\varepsilon^\circ`$. Lemma 4 bounds an event of this game, so it changes the tests of tallies at $`\varepsilon_{\mathsf{tal}}`$, and the main chain keeps all calls of row *tallies* as the code makes them, on values $`m_j`$ that the view now holds from the commit on. By Lemma 2 the stop at $`\mathsf{B}_2`$ implies an earlier one. Then Lucky leaves the event, but for the stop at $`\zeta`$, which reads the calls of provers on their statements and parts. Words, covers and all pads but those of Commit pass to their simulators, with closings at the send. These steps and Lemma 3 of [A] set words, blinds, covers, pads, veils and masks of accounts and of sketches. No input under row *shut* reads these, and the padded terms in a body are drawn before their pads, as Theorem 1 of the ledger allows. So views in steps 3 and 4 may hold these terms from their send on, and the summary of a dispute follows from them.

*Step 5* is Lemma 5. Closings move to the delivery.

*Step 6.* The bracket is that of Theorem 5 of the ledger, on steps 3 to 6 of Theorem 2 of [A] as [C] reads them, with $`G`$ for the guess of the run and Lemma 6 for the margin. Marks, swaps and the noise change entries that no oracle shows. The coin has 512 bits and is written under `shift`. A set $`S`$ holds $`f + 1`$ members of each attempt that it lists, so an honest Commit precedes each closing, and at most $`Q_a`$ lists close under a key. Pick reads 256 bytes, which costs $`16Q_a2^{-420}`$ inside $`Q_a2^{-370}`$, as in step 5 of [Q]. The last game draws an entry when it is adopted and answers queries from lists, so it is [pointwise](quantum-lift.md#3-pointwise-reductions). Pairs add along the chain, and additive terms join the last root.

*(a)* Take the same steps with $`C(\tau) = C`$. Steps 2 and 3 become Lemma 3 (a), whose solvers for ML-KEM play all honest parties and test the stops from their records. Pad $`C`$ to one set $`C^+`$ and put all marks there. Then one cell holds the win, so [Lemma P](adaptive-tools.md#2-partition-exact-and-ratio-steps-are-free) adds no factor.

*(c)* Take steps 0 and 1 in the adaptive game, and then the first item of [Theorem 3 of the lift](seed-engine-quantum.md#5-yedoma), as in Corollary 2 (a) of [Q]. In the cell of a set the wrapper runs its members until they are corrupted, and the game is that of (a). □

## 5. Counts, fields and limits

| Field of [S] or [R] | What the proof loses without it, among 25 at $`Q = 2^{128}`$ |
|-|-|
| each string of row *process* has 64 bytes | on 32 bytes one input meets all processes: $`2^{-32}`$ for $`2^{30}`$ of them at depth $`2^{64}`$ |
| a tag names $`d`$, position and owner | the masses of all writes add, to $`2^{-57}`$ in any depth |
| seed, commit and leaf name $`\mathsf{rid}`$, attempt and owners; a commit names name, digest and sender | one input meets over $`2^{72}`$ strings, and the bound is void at depth $`2^{64}`$ |

**Table 4.** What three kinds of field save.<sup>[computed](../code/calc/variants/frazil_robust_quantum.py)</sup>

The theorem has the following limits, listed from most to least serious.

1. *Set-ups.* The bound increases with the number of set-ups, including failed ones. Any set-up can be made to fail by one cheater or by the network, and no step limits how many there are. With 25 holders, depth $`2^{64}`$, and one key generation and one key per set-up, bound (b) reaches the search among challenges past $`2^{16}`$ set-ups, or $`2^{10}`$ when priced ($`2^{12}`$ with phases), and bound (a) at $`2^{28}`$, or about $`2^{20}`$ when priced. `firm-key` and `firm-pad` determine the figure $`2^{28}`$. Including the set-up's name in the former and $`\mathsf{kid}`$ in the latter would raise it to roughly $`2^{37}`$ without changing the other figures. Were pair keys to hash both ciphertexts ([option 1 of the lift](seed-engine-quantum.md#8-rules-limits-and-credit)), (b) would stand at $`2^{-54.0}`$ for every size and reach the search at $`2^{27}`$ set-ups.<sup>[computed](../code/calc/variants/frazil_robust_quantum.py); priced figures estimated</sup>
2. *Streams from AES.* The design's costs are priced using streams from AES. These streams fall outside the theorem, and at depth $`2^{64}`$ they [void such bounds](seed-engine-quantum.md#8-rules-limits-and-credit). For classical queries they are bounded in [the file on streams](frazil-robust-streams.md#1-the-theorem).
3. *The model.* The labels are all built on one sponge, yet each is modelled as an independent oracle. In the proof, $`F`$, the pages, $`\mathsf{G}`$ and the labels of rows *process*, *set-up*, *shut* and *shift* are programmed. The proof's solvers read lists in superposition. $`\mathsf{Adv}_{\mathsf{EUF}}`$ is evaluated at as many claims as the service rate permits.
4. *Scope.* The theorem covers forgeries in the ordinary form on unseen bytes, including those of starts, for a single list of holders, with no state reset and no cloning. It concerns the specifications as written. For part (b), Theorem 1 (c) [among committees](frazil-robust-committees.md#1-the-game-and-the-theorem) lifts the restriction to a single list, and [Corollary 5 on names](frazil-robust-names-quantum.md#5-the-specification) bounds names and progress alongside an honest coordinator, under the premises of that part.

**Credit.** Cells given at a draw are taken from [helped Gyre's lift](gyre-helped-quantum.md), keys drawn in advance at their address from [Gyre's](adaptive-quantum-gyre.md#step-4-keys-of-32-bytes), and the fresh start at a salt from [Nunatak's](nunatak-quantum.md). Including a name in every call to defeat multi-target search is due to [Hülsing, Rijneveld and Song, 2016](https://eprint.iacr.org/2015/1256). Credit for the remaining rules is given in the ledger.
