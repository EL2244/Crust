# Soundness

The three theorems of the [paper](hash-based-ppss.pdf) are proved with their constants in Lean, whose kernel accepts them from its three standard axioms. They concern abstract protocols relative to a random oracle, with ideal channels, static corruptions and classical queries.

* **The lower bound for one round** (Theorem 3, both parts) is proved in a restricted game of 93 lines. That every adversary of this game is also one of the paper's game is argued on paper.
* **The security of the two protocols** (Theorems 1 and 5) is proved in a full game with many sessions. The PRF and the commitments enter as the advantages of named adversaries, the reductions of the proofs. The lower bound is also proved in this game, for protocols that have no public output, whose servers draw no coins and whose calls all go to an oracle that the adversary may query.
* **Variants, real channels and the asymptotic statements** are argued. Small programs and a bounded search on symbolic models test the protocols. Nothing is claimed about the programs as implementations.

## Claims

### Terms

| Word | Meaning |
| --- | --- |
| proved | A named theorem that Lean's kernel accepts from its three standard axioms. |
| tested | Run on some inputs. |
| argued | On paper. The tables say whether it is a proof or a sketch; sections are those of the [paper](hash-based-ppss.pdf). |
| assumed | A hypothesis about mathematics or the world. |
| trusted | A tool, model or piece of code whose fault would void a claim. |

A1, A2, … number the [assumptions](#assumptions) and T1, T2, … the [trusted items](#trusted-base). Numbers are computed or quoted. The notation is that of the [README](README.md#model). Lean names lie in the namespace `OneRound`, and the [Lean README](lean/README.md#what-to-read) gives each statement in full.

The *restricted game* is the game of [Model.lean](lean/OneRound/Model.lean): the set $S$ is fixed, the oracle has a finite domain, and the adversary sees the messages of at most one honest client to the corrupt servers, drops its other messages and sends one message to each honest server. The *full game* is the game of [Game.lean](lean/OneRound/Game.lean), with many sessions and honest recoveries that run to the end. It covers protocols that have no public output and whose servers draw no coins, such as the two of this note. On this page a *move* is one action of its adversary, such as an oracle query, a request or a delivery. The *learner* is the algorithm of Lemma 2 that asks for the heavy queries.

### Lower bound

| Claim | Word | Rests on (A, T) | Theorem or program |
| --- | --- | --- | --- |
| For $`f_0<T\le2f_0`$ and $\lvert\mathcal D\rvert\ge2$, some adversary with at most $2^{28}q^3$ queries has advantage at least $(1+1/32)/\lvert\mathcal D\rvert-(1-\pi)-2/\lvert K\rvert$ in the restricted game, where $K$ is the set of keys | proved | A1, T1, T2 | `lower_bound`; Theorem 3(a) |
| The same with $q_U+1+1/32$ in the numerator, for $\lvert\mathcal D\rvert\ge3$ | proved | A1, T1, T2 | `lower_bound_recoveries`; Theorem 3(b) |
| A function of the learner's transcript, with values in $[0,1]$, bounds the success of an honest recovery from above and, from below, that of an adversary that completes a session begun on another password | proved | A1, T1, T2 | `Split.honest`, `Split.attack`, `Split.learner_queries`, `Split.g_nonneg`, `Split.g_le_one`; Lemma 2 |
| The learner of heavy queries rarely runs out of queries, and once it is done a small set of unlearned points was rarely queried; a uniform oracle stays uniform when redrawn off the points read | proved | T1, T2 | `Scene.Pr_not_done`, `Scene.Pr_meets`, `expect_redraw` |
| An adversary of the restricted game is one of the paper's game with the same advantage, $q_S\le T-f$ and $q_U\le1$; a finite domain loses nothing for coins from a finite set | argued (proof) | A1, A2, A3 | [Lean README](lean/README.md#what-to-read); the first part is stated in Section 4.5 |
| Theorem 3 in the full game, for a named adversary with at most $T-f$ requests, $2^{28}q^3$ queries and $q_U\le1$ honest clients, and for protocols of this game whose calls all go to an oracle that the adversary may query | proved | A1–A4, T1, T2 | `lower_bound_full` |
| Session names that the client does not choose, drawn freshly from one distribution, count among its coins | argued (proof) | A1 | Section 4.1 |
| For $`f_0<T\le2f_0`$, polynomial $q$ and polynomial $\lvert\mathcal D\rvert\ge2$, no one-round protocol meets the optimal bound, nor for $\lvert\mathcal D\rvert\ge3$ the weaker one, if $1-\pi$ is negligible or at most $1/128$ | argued (proof) | A1, Theorem 3 | Corollary 4 and Section 4.3 |
| No fully black-box construction of a one-round protocol for $`f_0<T\le2f_0`$ from hash functions or PRFs, if the bound is to hold for every dictionary or for one of polynomial size | argued (proof) | Theorem 3 | Section 4.3 |
| The conditions on the dictionary, on the choice of $S$ and on session names cannot be dropped in the full game | argued (proof) | A1–A4 | Section 4.4 |
| For $\lambda=128$, $\pi=1$ and $q\le2^{10}$, the excess over the optimal bound is larger than $2q_H/2^\lambda$, the term for hash queries in Theorem 1, up to $\lvert\mathcal D\rvert=2^{63}$ | computed | T3 | [oneround.py](code/oneround.py), item 6 |

### One-round protocol

| Claim | Word | Rests on (A, T) | Theorem or program |
| --- | --- | --- | --- |
| A recovery on the right password with honest servers below their cap returns $K$, and for $f\le T-1$ honest clients return only $K$ or nothing, except with probability $(q_H+q_U)/2^\lambda$ | proved; tested | A1–A5, T1, T2 | `Sharing.correct`, `Sharing.right_key`; Theorem 5(a), (b); [oneround.py](code/oneround.py), item 1 |
| For $f\le f_0$ and $T>2f_0$, the [concrete bound](README.md#one-round-for-t--2f₀) on the advantage, with typing errors that the adversary chooses among maps from the password to the typed word that have no fixed point | proved | A1–A8, T1, T2 | `Sharing.secure`; Theorem 5(c) |
| With PRF and commitments from a random oracle, the terms of Corollary 6 for $Q=q(n+1)$ and an adversary of at most $n$ moves | proved | A1–A5, A8, T1, T2 | `Sharing.secure_hashed` |
| With PRF and commitments from a random oracle this is the optimal bound, so for fixed $N$ and polynomial $\lvert\mathcal D\rvert\ge2$ one round is possible exactly when $T>2f_0$ | argued (proof) | A1–A5, Theorem 3 | Corollaries 6 and 7 |
| For an adversary that draws coins from a finite set before its first move, the advantage is at most the mean over fixed coins, and the probability of a false key equals it, in both protocols | proved | T1, T2 | `Scheme.Game.advantage_coins`, `Scheme.Game.wrong_coins` |
| The cap gives $q_S\le B(N-f)$, in both protocols | proved | A8, T1, T2 | `Sharing.capped`, `Tickets.capped`; Section 2 |
| Counts that are reset, more than $f_0$ corrupt servers, contexts that name the session, replayed requests, keys on a covering, many names, hashed passwords | argued (proof) | A1–A7 | Remark 8(2) and (4)–(9) |
| The algebraic core, with values dealt for one attempt and without commitments, hashing or check value, always recovers and has advantage at most $1/\lvert\mathcal D\rvert$ in the restricted game, for $N=T>2f_0$ | proved | T1, T2 | `tight` |
| The identity for the sum of the answers and the rank conditions of the proof hold, over fields of 4 to 101 elements and for $N\le9$ | tested | T3 | [algebra.py](code/algebra.py) |

### Two-round protocol

| Claim | Word | Rests on (A, T) | Theorem or program |
| --- | --- | --- | --- |
| For $f\le T-1$, the [concrete bound](README.md#two-rounds-for-f₀--t--1) on the advantage; honest clients return only $K$ or nothing, except with probability $(q_H+q_U)/2^\lambda$ | proved | A1–A6, A8, T1, T2 | `Tickets.secure`, `Tickets.right_key`; Theorem 1 |
| The same bound with retries after typing errors that the adversary chooses among maps from the password to the typed word, no two of which give the same word | proved | A1–A6, A8, T1, T2 | `Tickets.secure` |
| With the PRF from a random oracle, $\varepsilon_{\mathrm{prf}}\le Q/2^\lambda$ for $Q=n+1+\binom NTL(2T+1)$ and an adversary of at most $n$ moves | proved | A1–A5, A8, T1, T2 | `Tickets.secure_hashed` |
| An undisturbed recovery on the right password succeeds while an index is unmarked at all servers of $S$ and the counts are below the cap, in two or three rounds | proved, the number of rounds argued; tested | A2, A5, A8, T1, T2 | `Tickets.correct`; Section 3.1; [ppss.py](code/ppss.py), items 1 and 2 |
| The cap allows $\lfloor B(N-f)/(T-f)\rfloor$ guesses, and this number is reached directly after set-up, while every set has an unspent ticket | argued (proof); computed | A8 | Sections 2 and 3.2; [ppss.py](code/ppss.py), item 3 |
| Typing errors that depend on coins of the user, many names, and an offline search as the only course for $T$ corrupt servers | argued (proof) | A1–A6, A8 | Section 3.2 |
| Over channels from ML-KEM the bounds of both protocols gain only terms for the primitives of the channel | argued (sketch) | A9 | Section 3.3; Remark 8(6) |
| Refill and the linear variant | argued (sketch), with no theorem; tested | T4 | Section 6; [code/model](code/model/README.md) |

### Models and numbers

| Claim | Word | Rests on (A, T) | Theorem or program |
| --- | --- | --- | --- |
| The bounded search finds no violation of the [goals](code/model/README.md#goals) on 41 parameter sets with $N\le4$ | tested | T3, T4 | [verdicts.py](code/model/verdicts.py), [verdicts.txt](code/model/verdicts.txt) |
| The models of the two protocols and the programs agree on every request, reply, refusal and result, on 29 parameter sets and 73 attacks (5 of them with a context that omits the server), within [the limits of the comparison](code/model/README.md#the-models-against-the-programs) | tested | T3 | [replay.py](code/model/replay.py), [replay.out](code/model/replay.out) |
| The C code of the search gives the results of the Python code, with no report from AddressSanitizer or UndefinedBehaviorSanitizer | tested | T3 | [fastcheck.py](code/model/fastcheck.py), [fastcheck.out](code/model/fastcheck.out) |
| Sizes of messages, channels, keys and storage for the two protocols and the variants, and the size of TOPPSS | computed | T3 | [ppss.py](code/ppss.py), item 5; [oneround.py](code/oneround.py), item 4 |
| The other sizes and levels in the [comparison](README.md#comparison) | quoted | | Table 1 and its notes |

## Chain

The chain ends at abstract protocols; it has no link to source code, a binary or a processor. Links marked "by reading" have no theorem.

| From | To | Word |
| --- | --- | --- |
| Mathlib's uniform measure | `Pr`, the probability in the statements, whose expectations are Mathlib's `Finset.expect` | proved (`Pr_eq_uniformOn`) |
| The definitions of Model.lean | Theorem 3 in the restricted game | proved |
| The restricted game | The full game | proved for the protocols of `lower_bound_full` and for adversaries with a bound on their queries, given an honest client if they read its messages (`Protocol.Adversary.advantage_full`) |
| The restricted game and the full game | The game of Section 2, which is that of JKK14 on ideal channels | argued ([comparison](lean/README.md#differences-from-the-papers-game)) |
| Theorem 3 | The asymptotic and black-box statements | argued |
| Random oracle, PRF and commitments (A1, A6, A7) | Theorems 1 and 5 in the full game | proved |
| The named adversaries against PRF and commitments | Their numbers of queries, if the adversary has at most $n$ moves and each call of a primitive makes one query | proved (`Tickets.queries_keys`, `Sharing.queries_keys`, `Sharing.queries_hider`, `Sharing.queries_binder`) |
| The same adversaries | Their running time | by reading |
| Ideal channels | Channels from ML-KEM (A9) | argued (sketch) |
| The figures of the paper | Tickets.lean and Sharing.lean | by reading |
| The figures of the paper | The symbolic models and the Python programs | by reading; no theorem rests on them |
| The symbolic models of the two protocols | `ppss.py` and `oneround.py` | tested ([replay.py](code/model/replay.py)) |

## Assumptions

The lower bound assumes no hard problem. A1 to A4 describe the model in which its adversary acts. With a trusted set-up that has a public output, the bound holds as well. Section 8 of the paper recasts A2, A4, A5, A7 and A8 as ten conditions on an implementation, each with the attacks that follow if it is dropped.

* **A1, random oracle.** The hash functions are random oracles with independent values, queried classically. In Lean the oracle is part of the game and not an axiom. In the lower bound it is the only source of hardness: the adversary is charged for queries and not for time.
* **A2, channels.** Sessions are confidential and authenticate the server under an authentic key. Between honest parties the adversary can delay or drop messages and sees their number and kind.
* **A3, corruptions.** Servers are corrupted statically, at most $f_0$ of them unless a claim says otherwise. Honest clients are never corrupted, and servers do not communicate with each other.
* **A4, set-up and password.** The owner of the name runs the set-up once and erases all but $K$. The password is uniform in $\mathcal D$ and independent of the passwords under other names. Typing errors meet the conditions of Section 3.2 or 5.2.
* **A5, encodings, tests and coins.** Inputs are encoded injectively and domains are separate, parties make the tests of the figures, and coins are uniform and fresh.
* **A6, PRF.** It enters the bounds as $\varepsilon_{\mathrm{prf}}$.
* **A7, commitments.** Hiding and binding across contexts enter the bound for one round as $\varepsilon_{\mathrm{hide}}$ and $\varepsilon_{\mathrm{bind}}$.
* **A8, state of honest servers.** Marks of tickets and counts of answers are tested and set atomically, across sessions and replicas, and are never rolled back. The bounds in terms of $q_S$ need this of marks only, and the cap needs it of counts.
* **A9, primitives of the channel.** IND-CCA security of ML-KEM, authenticated encryption and nonces that do not repeat.

## Trusted base

The proved claims rely on T1 and T2. T3 and T4 bear only on tests and computed numbers.

* **T1, the kernel.** Lean 4.34.1 with its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the Mathlib definitions that the statements use, at the pinned commit. The proofs contain neither `sorry` nor `native_decide`, and no definition in the development is partial or opaque. The check replays the note's modules in Lean's kernel, but not Mathlib. In the full check, two other kernels, con-leche and nanoda, recheck every declaration with the Mathlib lemmas it depends on. Both accept them and reject the faults that each run plants. They read the proofs through Lean's exporter, from the release of Lean 4.35.0, with [a few lines changed](../../tools/lean/README.md#other-kernels).
* **T2, the statements.** The statements and the definitions under them must say what the paper means, which has to be checked by reading them. The table below lists what to read. [claims.lock](lean/claims.lock) holds a hash of each statement and of the definitions beneath it; the check fails if either changes.
* **T3, Python** with its SHAKE, and the programs in [code/](code/README.md), whose output is compared with stored files.
* **T4, the symbolic models and the search.** The models are hand-written from the paper's figures. Those of the two protocols are tested against the programs; refill and the linear variant have no program. The search decides what a view determines by linear algebra at a random point modulo $2^{61}-1$. It merges states by hashes of 61 or 64 bits; in the largest search a collision hides a state with probability at most about $2^{-16}$. With the optional [fast.c](code/model/fast.c), which is tested against the Python code, the C compiler is also trusted.

| Statement | Definitions under it (T2) |
| --- | --- |
| Theorem 3, the two statements in [Challenge.lean](lean/Challenge.lean) | Model.lean |
| Lemma 2 and the statements on the learner | also definitions from [Oracle.lean](lean/OneRound/Oracle.lean), [Learner.lean](lean/OneRound/Learner.lean) and [Split.lean](lean/OneRound/Split.lean), and `Split.Finds` in [Attack.lean](lean/OneRound/Attack.lean); `Witness.lemma_two` states Lemma 2 from nothing but Model.lean and `Oracle` |
| `tight` and the examples | also the protocols that they name |
| Theorems 1 and 5, the other statements in Challenge.lean | also [Game.lean](lean/OneRound/Game.lean), [Primitives.lean](lean/OneRound/Primitives.lean), [Tickets.lean](lean/OneRound/Tickets.lean), [Sharing.lean](lean/OneRound/Sharing.lean), [HashCommit.lean](lean/OneRound/HashCommit.lean), `Oracle` and `Alg.bind` in Oracle.lean, and `Poly` in Tight.lean |
| The statements on coins in [Coins.lean](lean/OneRound/Coins.lean) | Game.lean |
| `lower_bound_full` | also Game.lean and the definitions in [LowerBoundFull.lean](lean/OneRound/LowerBoundFull.lean) |

### Models

**The paper's game** is that of [Jarecki, Kiayias and Krawczyk](https://eprint.iacr.org/2014/650), Definition 1, over ideal channels, with the optimal bound of [Bagherzandi, Jarecki, Saxena and Lu](https://eprint.iacr.org/2010/561). Section 2 lists where it departs: servers keep state, only the first recovery must be correct, and $q_S$ counts answers to the adversary.

**The two Lean games** are written for this note. Model.lean restricts the adversary, which strengthens a lower bound and limits an upper bound like `tight` to a statement about this game. Game.lean follows Section 2 and [shows the adversary at least as much](lean/README.md#differences-from-the-papers-game). Oracle algorithms are decision trees; a theorem connects probability to Mathlib. [Note 000222](../000222-security-games-against-vcvio/Games/N000009/README.md) proves that oracle algorithms are isomorphic to the programs without coins of the library VCVio, with the same runs, query counts and uniform oracle. VCVio lacks a game for PPSS.

**Coins of the adversary.** The adversary of the full game is deterministic. Note 000222 also proves that coins tossed at any time do not raise the advantage in this game; the adversary without coins that it gives need not be fast. So the bounds on the advantage with primitives from the oracle hold for randomized adversaries whose choices of coins all keep within the bounds on moves, answers, queries and recoveries. For other primitives and for false keys, the bounds hold on average over coins drawn before the first move, if each value of the coins keeps within these bounds and the terms for the primitives are taken at each value (`Scheme.Game.advantage_coins`, `Scheme.Game.wrong_coins`).

**The symbolic models** treat primitives and channels as ideal. [Their README](code/model/README.md#model) lists what they omit.

### Loop bounds

Running an algorithm (`Alg.run`) or a game (`Alg.play`) is a recursion on the decision tree and counts no steps. The game of the statements is never stopped; the adversaries against the primitives stop at the bounds $q_S$, $q_H$ and $q_U$. Two definitions under the claims go by cases on a number, which could act as a limit on steps. The check [searches for such definitions](../../tools/lean/README.md#what-the-checks-do-not-show) and fails on one that [basis.txt](lean/basis.txt) does not list.

| Definition | Number | Behaviour at the bound |
| --- | --- | --- |
| `Alg.Queries` | the number of queries that a statement allows | It is a property of an algorithm and cuts no run short. An algorithm that can ask more does not have it. |
| `Scene.learn`, under Lemma 2 and the statements on the learner | the learner's budget of queries, a parameter of the attack | The learner stops unfinished and the function $g$ of Lemma 2 is 0 (`Split.g_of_not_done`). `Scene.Pr_not_done` bounds the probability, and the error terms of Lemma 2 include it. The statements of Theorem 3 do not mention the learner. |

## Limitations

* **Lean counts queries, not time.** Reading the adversaries against the PRF and the commitments shows that they run in roughly the time of the game. They draw random functions as coins, which an implementation samples lazily.
* **The lower bound counts queries.** It does not exclude protocols that also rely on an assumption such as one-more Diffie–Hellman, dictionaries of superpolynomial size, interacting servers, or session names that count the sessions of a server.
* **The models.** No claim covers quantum queries, adaptive corruptions, corrupt clients, UC security or password-only security. Against quantum attackers, 16-byte values are at most at the level of a key search on AES-128.
* **What the adversary sees.** The paper's game shows it the number and kind of messages, refusals included, and the result of each honest recovery. Timing, faults and other side channels are outside the game.
* **Availability.** Knowing the name is enough to spend tickets and answers; a cheating server can make a recovery fail without being identified.
* **The search.** It covers $N\le4$, a finite list of messages and, for one round, $f_0=1$. It is exhaustive up to a total cost of 4 (3 for one set), after which it runs 2000 random walks of cost up to 7 or 6, so it does not exclude costlier attacks. Finding no violation is not a proof.
* **The programs.** They illustrate the protocols. [oneround.py](code/oneround.py) draws its keys and coins from a seeded generator. None of the programs is written for constant time or erases what it holds.

The [README](README.md#limitations) and Section 7 of the paper describe the limits of the protocols in use.

## Evidence that the statements have content

### The lower bound

| Statement | Evidence | Word |
| --- | --- | --- |
| The hypotheses of Theorem 3 can hold together | A protocol that sends the password in the clear makes no query and always recovers (`clear`). In the full game the hypotheses hold for this protocol with six servers (`Witness.clearSix_meets`). They also hold, with $q=32$ and two corrupt servers, for the one-round protocol for 3 of 3 servers with shares of degree 1, hash commitments and its PRF read as a domain of the oracle (`Witness.opened_meets`) | proved |
| The advantage in Theorem 3 exceeds the two bounds | For every protocol that meets the hypotheses with $\pi=1$ and more than $64\lvert\mathcal D\rvert$ keys, the adversary has advantage above $1/\lvert\mathcal D\rvert$, and above $(q_U+1)/\lvert\mathcal D\rvert$ in part (b) (`Witness.passes_a`, `Witness.passes_b`); in the full game for three servers, three passwords and 128-bit keys (`Witness.full_three`) | proved |
| The theorem applies to named protocols | `three_suffices`, `Witness.clear_*`, `Witness.hashed_*`, `Witness.full_opened`. These protocols also fall to direct attacks, so the instances test the hypotheses and the constants | proved; the direct attacks argued |
| The restricted game cannot be won trivially | Against the protocol that sends the password in the clear, an adversary that leaves one server honest and ignores the honest client has advantage at most $1/\lvert\mathcal D\rvert$ (`clear`); if the key is the hash of the password, $n$ queries give at most $n/\lvert\mathcal D\rvert$ (`hashed`) | proved |
| $T\le2f_0$ is needed | `tight` gives $1/\lvert\mathcal D\rvert$ for $N=T>2f_0$, below the bound of Theorem 3(a) at $\pi=1$ if the field has more than $64\lvert\mathcal D\rvert$ elements | proved; the comparison argued |
| $\lvert\mathcal D\rvert\ge3$ is needed in part (b) | The inequality fails for two passwords, two servers and more than 128 keys (`three_needed`) | proved |
| The bound of `tight` is close, and its hypotheses are needed | For keys in the field $F$, a guess of the password has advantage at least $1/\lvert\mathcal D\rvert-1/\lvert F\rvert$. A corrupt server at the point 0, or more than $f_0$ corrupt servers, give at least $1-1/\lvert F\rvert$. A recovery can fail for $T=2f_0=2$ ([TightPins.lean](lean/OneRound/TightPins.lean)) | proved |
| Lemma 2 does not depend on how the learner is defined | Its five theorems above give the lemma for a protocol of Model.lean and any split of its servers, with the learner and the function left unnamed as in the paper (`Witness.lemma_two`). Without the bound on queries, `Split.honest` fails for error $1/e$ with $e>5$ (`Witness.runs_out`) | proved |
| The bounds on the learner are close in one case | Let one of $N$ points be queried, and let $\theta$ be the learner's threshold. For $\theta=1/N$ the learner is never done after $N-1$ queries, where the bound is $N/(N-1)$; for $\theta>1/N$, $k$ points are met with probability $k/N$, where the bound is $k\theta$ (`Pins.pick_not_done`, `Pins.pick_meets`) | proved |
| Two hypotheses on the learner and on redrawing are needed | The second bound can fail if the query-answer pairs from which the learner starts do not fit the oracle, and redrawing can fail if the set of points that are kept is not determined by the values on it (`Pins.meets_of_not_agrees`, `Pins.redraw_of_not_stopping`) | proved |

### The two protocols

| Statement | Evidence | Word |
| --- | --- | --- |
| The first term of Theorems 1 and 5 is reached in the full game | With $T-f$ answers an adversary has advantage at least $1/\lvert\mathcal D\rvert-1/\lvert V\rvert$, where $V$ is the set of keys, for 2 of 2 servers in two rounds and 3 of 3 in one round (`guess_wins`) | proved |
| The terms after the first are small | For one corrupt server, 128-bit values and $2^{64}$ moves they are below $2^{-60}$ for 2 of 3 servers in two rounds with $L=10$, and below $2^{-47}$ for 3 of 3 in one round with 256-bit commitments and $2^{10}$ honest clients (`secure_hashed_example`) | proved |
| The bounds at concrete parameters | For one round with $T=N=3$, $f=1$, $q_U=2^{10}$ and $\lambda=128$, the term linear in the total number $Q$ of oracle queries is about $Q/2^{116}$ ([oneround.py](code/oneround.py), item 6). A greedy schedule of answers reaches the number of guesses that the cap allows ([ppss.py](code/ppss.py), item 3) | computed |
| Broken protocols lose the full game | Servers without the test of the session, of the mark or of the opening give advantage at least $1-\lvert\mathcal D\rvert/\lvert V\rvert$ (`Tickets.replay_wins`, `Sharing.twice_wins`); a client without the test of $C$ returns a false key (`Tickets.noCheck_wrong`) | proved |
| The rules of the two-round protocol are needed | Without the test of the mark or of the session, the view fixes the password in 20 of 20 runs ([ppss.py](code/ppss.py), item 4) | tested |
| The conditions of the one-round protocol are needed | Short commitments and commitments that bind in one context only give away the password ([oneround.py](code/oneround.py), items 3 and 5); the sum fails at $T=2f_0$ ([algebra.py](code/algebra.py)) | tested |

### The definitions

| Statement | Evidence | Word |
| --- | --- | --- |
| The definitions of the restricted game and the learner say what the text says | Small cases fix how queries and honest recoveries are counted, what each party gets, the advantage and the course of the learner ([Pins.lean](lean/OneRound/Pins.lean), [LearnerPins.lean](lean/OneRound/LearnerPins.lean)), and the definitions under Lemma 2 and `tight` ([SplitPins.lean](lean/OneRound/SplitPins.lean), [TightPins.lean](lean/OneRound/TightPins.lean)) | proved |
| So do those under Theorems 1 and 5 | Statements by cases fix each move and count of the full game, the games of the primitives and each line of the two protocols ([GamePins.lean](lean/OneRound/GamePins.lean), [TicketsPins.lean](lean/OneRound/TicketsPins.lean), [SharingPins.lean](lean/OneRound/SharingPins.lean)) | proved |
| So do the named adversaries | Statements fix what `Tickets.keys`, `Sharing.keys`, `Sharing.hider` and `Sharing.binder` run, which keys and commitments they hand to their challenger and where they stop. No corrupt server holds a replaced key, and `binder` wins exactly if a server has served two requests on one label with different shares ([ReductionPins.lean](lean/OneRound/ReductionPins.lean)) | proved |
| The moves and counts of the full game act as described | Scheduled recoveries, refusals and uncounted queries (`watch_sees`, `Tickets.cut_sees`, `Tickets.starve_sees`, `Tickets.replay_refused`, `Tickets.pub_free`) | proved |
| A changed definition or statement is noticed | Of [2,594 small changes](results/mutants-lean.txt), 712 are ill-formed, 1,691 break the proof of a small case or an example, 188 break only another proof and [three change nothing](lean/survivors.txt) | tested |

A broken proof shows only that it used the old text, so it matters where the 187 changes lie. None of them is in Model.lean, Game.lean, Primitives.lean, HashCommit.lean, the statements of Theorem 3 in Challenge.lean or those of Lemma 2 with their definitions. They lie in:

* the statements on the protocols and `lower_bound_full` (170): 8 tie two parameters together and the rest still give the bounds of the examples;
* the definitions of the named adversaries (5), of which three exchange two equal labels, one changes a default that decides no output, and one sends the requests in another fresh session;
* `tight`, `advantage_full` or a statement on the learner (11): they drop or weaken a hypothesis, or lower the bound;
* the parties of the two protocols (one): it changes a term that no sum reads.

### The programs and the search

| Statement | Evidence | Word |
| --- | --- | --- |
| The search can find attacks | It finds a violation for 152 of 177 changes to the protocols or models, each goal is violated by some change, and [the other 25 are explained](code/model/README.md#changes) | tested |
| The tests of the models can find faults | [replay.py](code/model/replay.py) reports each of 94 edits of the programs, and [fastcheck.py](code/model/fastcheck.py) each of 11 faults planted in `fast.c` | tested |
| The tests notice small faults | Of 1,896 small changes of the servers and clients, the computed numbers, `algebra.py` and `search.py`, the tests refuse 1,735, 29 do not end in time ([results/](results)), and [the other 132 are explained](mutants-survivors.txt) | tested |

The tests use no outside vectors or implementation. No test compares the symbolic models or the Python programs with the Lean definitions.

## Reading guide

1. Section 2 of the paper for the game, and Section 4.1 for one-round protocols.
2. [Model.lean](lean/OneRound/Model.lean), then `lower_bound` and `lower_bound_recoveries` in [Challenge.lean](lean/Challenge.lean).
3. [The step from the restricted game to the paper's](lean/README.md#what-to-read), then the statements in [Tight.lean](lean/OneRound/Tight.lean) and [Examples.lean](lean/OneRound/Examples.lean).
4. [Game.lean](lean/OneRound/Game.lean) with Section 2, [Tickets.lean](lean/OneRound/Tickets.lean) and [Sharing.lean](lean/OneRound/Sharing.lean) with the figures, then the other statements in Challenge.lean and the conditions of Section 8.
5. [The README of the models](code/model/README.md), then [tickets.py](code/model/tickets.py) and [field.py](code/model/field.py) beside the figures.

## Running the checks

[REQUIREMENTS.md](REQUIREMENTS.md) lists what each command needs.

| Command | What it does | Time and memory |
| --- | --- | --- |
| `./check.sh quick` | checks the links, runs the programs and their tests, replays the models on the programs and checks that the records in [results/](results) belong to the present files | 1 to 3 minutes on 8 cores, under 1 GB |
| `./check.sh one` | builds the proofs and fails on `sorry`, a further axiom, an opaque or partial definition, an unlisted recursion on a number or a changed statement; then replays the note's modules in Lean's kernel | 4 minutes after the download of Mathlib, 6 GB, and 7 GB of disk |
| `./check.sh full` | both, the model search compared with `verdicts.txt`, the tests of its C code, a build of the paper, con-leche and nanoda, and planted faults for each check on the proofs | 20 to 45 minutes on 8 cores, by processor and load, half or more of it for the search; 6 GB |
| `./check.sh mutants` | makes the small changes of the programs and of the Lean files, and fails on a change that nothing notices and that has no stated reason | about 4 hours on 8 cores, most of it for the Lean files; 1 GB a core |
