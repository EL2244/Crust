# Lean proofs of the lower bound and of the two protocols

The files here prove, constants included, the three theorems of the [paper](../hash-based-ppss.pdf): Theorem 3, the lower bound for one-round password-protected secret sharing, with Lemma 2 on simulating a recovery with another password; Theorem 1, the security of the two-round protocol; and Theorem 5, the correctness and security of the one-round protocol. The development, around 12,800 lines of Lean 4 on Mathlib, imports nothing from the other notes in this repository. Every proof is checked by Lean's kernel, with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and no step uses compiled evaluation.

[Challenge.lean](Challenge.lean) states Theorems 1, 3 and 5 without proof, and [Solution.lean](Solution.lean) proves each statement by the theorem of the same name in the tables below. Trusting Theorem 3 means reading three things: the 93 lines of [Model.lean](OneRound/Model.lean), which define oracle algorithms, protocols, adversaries and the advantage; the statements of `lower_bound` and `lower_bound_recoveries`; and the argument below that their game is an instance of the paper's. Theorems 1 and 5 add about 820 lines, for the [full game](#the-full-game), the two protocols and the adversaries against their primitives, besides their statements in Challenge.lean.

Section 4.5 of the paper lists the results that have hand-written proofs only, among them the asymptotic statements, the step to black-box constructions and most remarks on the protocols. The programs in [code/](../code) have no formal verification. [SOUNDNESS.md](../SOUNDNESS.md) lists all claims of the note with what they assume and trust.

## What to read

Notation follows the [front page](../README.md#model). Each recovery involves $T$ of the $N$ servers; a protocol has to tolerate $f_0$ corrupt servers, and the adversary corrupts $f\le f_0$ of them. The adversary receives $q_S$ answers from honest servers and initiates $q_U$ honest recoveries. Passwords are elements of $\mathcal D$, and $K$ here denotes the set of keys.

All the definitions behind the two parts of Theorem 3 are in [Model.lean](OneRound/Model.lean). Algorithms are decision trees that branch on the values of oracle queries, so only queries are counted and running time is unbounded. The oracle is a uniformly random function with a finite domain, and every probability is taken under the uniform distribution on some finite set.

The game of Model.lean, the restricted game, fixes which servers take part in the recovery. The adversary is deterministic and corrupts some of these servers. It is given the challenge key, the set-up's public output, the states of the servers it has corrupted, and the messages that one honest client addresses to those servers. It discards the client's remaining messages, sends one message to each honest server and outputs a bit. Such an adversary is also one in the game of Section 2 of the paper, with $q_S\le T-f$, and with $q_U=0$ if it ignores the messages of the honest client and $q_U=1$ otherwise. A session name, if any, is chosen by the client and is part of its message; names that the client does not choose are covered in the paper only.

Random coins are drawn uniformly from a finite set, and with such coins a finite domain loses nothing. Over all passwords, coins and oracle values, the set-up and the first move have finitely many outputs, the servers have finitely many replies on these, and all algorithms query finitely many points on these inputs. An adversary against the protocol restricted to these values and points is an adversary against the original protocol, with the same advantage.

| Theorem | File | Statement |
|---|---|---|
| `lower_bound` | [LowerBound.lean](OneRound/LowerBound.lean) | Theorem 3(a): if $`f_0<T\le2f_0`$, $\lvert\mathcal D\rvert\ge2$, $q\ge1$ bounds the sum of the worst-case numbers of queries, over all inputs and oracle values, of the set-up, the client and each server, and the first recovery returns the key with probability at least $\pi$ for each password, some adversary with at most $f_0$ corrupt servers and at most $2^{28}q^3$ queries has advantage at least $(1+1/32)/\lvert\mathcal D\rvert-(1-\pi)-2/\lvert K\rvert$ |
| `lower_bound_recoveries` | [LowerBound.lean](OneRound/LowerBound.lean) | Theorem 3(b): the same with $q_U+1+1/32$ in place of $1+1/32$ if $\lvert\mathcal D\rvert\ge3$ |
| `Split.honest`, `Split.attack` | [Honest.lean](OneRound/Honest.lean), [Attack.lean](OneRound/Attack.lean) | Lemma 2(a) and (b): for an integer $e\ge1$ and error $1/e$, the learner runs once on the set-up and once on the client's first move, with at most `μ q e` and `ν q e` queries ($4q^3e^4+5q^2e^2$ in all), and a function $g$ of its transcript bounds the success of an honest recovery from above and, from below, that of an adversary that completes a session begun on another password; `Split.learner_queries`, `Split.g_nonneg` and `Split.g_le_one` in [Split.lean](OneRound/Split.lean) bound the learner and $g$ |
| `tight` | [Tight.lean](OneRound/Tight.lean) | for $N=T>2f_0$, the protocol `masked` always recovers and has advantage at most $1/\lvert\mathcal D\rvert$ in this game with at most $f_0$ corrupt servers; it is the [one-round protocol](../README.md#one-round-for-t--2f₀) with values dealt for one attempt, without its commitments, hashing or check value; keys lie in a finite field $F$ that holds the passwords injectively and a distinct nonzero point for each server, and the bound is below that of Theorem 3(a) if $\lvert F\rvert>64\lvert\mathcal D\rvert$ |
| `clear`, `three_needed`, `three_suffices` | [Examples.lean](OneRound/Examples.lean) | a protocol that sends the password in the clear meets the hypotheses; in this game, with two servers and $f_0=1$, it escapes part (b) for two passwords and more than 128 possible keys, and for three passwords and 128-bit keys some adversary has advantage above $(q_U+1)/3$ |
| `hashed` | [Examples.lean](OneRound/Examples.lean) | if the key is the hash of the password, $n$ queries give advantage at most $n/\lvert\mathcal D\rvert$ |
| `Pr_eq_uniformOn` | [Prob.lean](OneRound/Prob.lean) | `Pr` is Mathlib's uniform measure |
| `Pins.*` | [Pins.lean](OneRound/Pins.lean), [LearnerPins.lean](OneRound/LearnerPins.lean), [SplitPins.lean](OneRound/SplitPins.lean), [TightPins.lean](OneRound/TightPins.lean) | small cases that fix what the definitions mean: how queries and honest recoveries are counted, which coins, states and messages each party gets, which points the learner asks for, its thresholds and budgets in Lemma 2, the function $g$ and the steps of `masked`; cases near the bounds on the learner and of `tight`, and cases in which a hypothesis fails and the conclusion with it |
| `Witness.lemma_two` | [Witness/Lemmas.lean](Witness/Lemmas.lean) | Lemma 2 for a protocol of Model.lean and any split of its servers, with the learner and $g$ left unnamed as in the paper; no definition of Split.lean lies under this statement |
| `Witness.runs_out`, `Witness.phase_two`, `Witness.not_done_*`, `Witness.meets_two`, `Witness.redraw_read`, `Witness.tight_five` | the same | `Split.honest` fails for $e>5$ without the bound on queries; $g$ is 0 if either run of the learner uses up its queries; the statements on the learner and on redrawing, and `tight`, at concrete parameters |
| `Witness.clear_*`, `Witness.hashed_*`, `Witness.passes_*` | [Witness/Bounds.lean](Witness/Bounds.lean) | the two parts of Theorem 3 in Challenge.lean, applied to the protocols of `clear` and `hashed` at concrete parameters; for every protocol that meets the hypotheses with $\pi=1$ and has more than $64\lvert\mathcal D\rvert$ keys, they give an adversary above $1/\lvert\mathcal D\rvert$ and above $(q_U+1)/\lvert\mathcal D\rvert$ |

The theorems in Tight.lean and Examples.lean test the model, showing that an adversary cannot win the restricted game trivially and that the hypotheses $T\le2f_0$ and, in part (b), $\lvert\mathcal D\rvert\ge3$ are necessary. They make no claim about the full game, where recoveries by honest clients run to completion and servers answer many requests.

### The proof of the lower bound

Three files, around 620 lines, need no secret sharing and depend on nothing in Model.lean beyond `Pr` (uniform probability on a finite set) and `Alg` (oracle algorithms). [Prob.lean](OneRound/Prob.lean) has the finite probability on which the other two depend. [Oracle.lean](OneRound/Oracle.lean) composes oracle algorithms and records their queries. It also proves that a uniform oracle on a finite domain stays uniform if it is redrawn uniformly off a set of points determined by its values on that set (`expect_redraw`).

[Learner.lean](OneRound/Learner.lean) is based on [Barak and Mahmoody](https://eprint.iacr.org/2008/032). Each outcome is drawn uniformly from a finite set and determines an oracle, an observed value and at most $q$ queried points. The learner requests the points whose probability of being queried is at least $\theta$, conditioned on the observed value and the pairs learned so far. The probability that it is still unfinished after $n$ queries is at most $q/(\theta n)$ (`Scene.Pr_not_done`). For at most $k$ unlearned points that depend only on what the learner has observed and learned, the probability that it has finished and that one of them was queried is at most $k\theta$ (`Scene.Pr_meets`). Barak and Mahmoody's result that two parties' views are nearly independent is not formalized here.

[Split.lean](OneRound/Split.lean) treats the two experiments in the proof of Lemma 2: $W$ uses a single oracle for both the set-up and the client's first move, and $W^*$ resamples the oracle for the first move everywhere except at the points already learned. The case analysis of Theorem 3, on whether messages for one password can replace those for another, is in [Servers.lean](OneRound/Servers.lean), [Dichotomy.lean](OneRound/Dichotomy.lean) and [Adversaries.lean](OneRound/Adversaries.lean), with the adversary for each case.

## The full game

[Game.lean](OneRound/Game.lean) defines the game of Section 2 once, for a protocol of any number of rounds (`Scheme`). The adversary is a decision tree whose queries are its actions in the game, called moves here. It can query the oracle, send a request to an honest server in a session of its own, start an honest client on a set of its choice, deliver a request of that client, reply for a corrupt server, make the client read a refusal, and let the client take its next step. It sees oracle values, the replies to its own requests, whether a delivered request was served, the requests of honest clients to corrupt servers, a part of their other requests that the protocol names (`shown`), and every output, with the random key in place of a key if the challenge bit is 0. `Within A qS qH qU` says that in every run $A$ gets at most $q_S$ answers, makes at most $q_H$ queries to the hash functions of the bound, and lets honest clients test a check value at most $q_U$ times.

[Tickets.lean](OneRound/Tickets.lean) and [Sharing.lean](OneRound/Sharing.lean) transcribe Figures 1 and 2. [Primitives.lean](OneRound/Primitives.lean) defines the advantages against a PRF, against hiding and against binding, relative to a further random oracle from which these may be built. The theorems bound the advantage by those of named adversaries, namely `Tickets.keys` for the two-round protocol, and `Sharing.keys`, `Sharing.hider` and `Sharing.binder` for the one-round protocol. Each runs a game once, stopped at the bounds, drawing as coins the random functions that it simulates. Lean does not measure their time but counts their queries, for an adversary of at most $n$ moves and primitives that make one query per call (`Tickets.queries_keys`, `Sharing.queries_keys`, `Sharing.queries_hider`, `Sharing.queries_binder`).

| Theorem | File | Statement |
|---|---|---|
| `Tickets.secure` | [Secure.lean](OneRound/Secure.lean) | Theorem 1, first claim: for $f<T$ the advantage is at most $\lfloor q_S/(T-f)\rfloor/\lvert\mathcal D\rvert+(2q_H+q_S+3q_U)/\lvert V\rvert+2(N-f)\varepsilon$, where values lie in a finite abelian group $V$ and $\varepsilon$ bounds the PRF advantage of each hybrid of `Tickets.keys`; retries after typing errors are included |
| `Sharing.secure` | [Secure.lean](OneRound/Secure.lean) | Theorem 5(c), for $T>2f_0$ and any set of $f_0$ servers that contains the corrupt ones, with at most $q_U$ honest clients and typing errors as below |
| `Tickets.right_key`, `Sharing.right_key` | [Secure.lean](OneRound/Secure.lean) | Theorem 1, second claim, and Theorem 5(b): for $f<T$ and any typed passwords, an honest client returns a key other than that of the set-up with probability at most $(q_H+q_U)/\lvert V\rvert$; in both protocols keys and check values lie in $V$ |
| `Tickets.correct`, `Sharing.correct` | [Secure.lean](OneRound/Secure.lean) | an undisturbed recovery on the password returns the key if the counts are below the cap and, for two rounds, some index is marked at no server of $S$; the second is Theorem 5(a) |
| `Tickets.capped`, `Sharing.capped` | [Secure.lean](OneRound/Secure.lean) | $q_S\le B(N-f)$ in every run |
| `Tickets.secure_hashed`, `Sharing.secure_hashed` | [Secure.lean](OneRound/Secure.lean), [SecureHashed.lean](OneRound/SecureHashed.lean) | the bounds with PRF and commitments from the random oracle ([HashCommit.lean](OneRound/HashCommit.lean)), for an adversary of at most $n$ moves, with no assumption left: $\varepsilon=Q/\lvert\mathit{Key}\rvert$ for the set $\mathit{Key}$ of PRF keys and $Q=n+1+\binom NTL(2T+1)$, and the terms of Corollary 6, with its $q$, for $Q=q(n+1)$; the two theorems `secure_hashed_example` put the terms after the first below $2^{-60}$ (2 of 3 servers, $L=10$) and $2^{-47}$ (3 of 3 servers, 256-bit commitments, $2^{10}$ honest clients) for one corrupt server, 128-bit values and $2^{64}$ moves |
| `lower_bound_full` | [LowerBoundFull.lean](OneRound/LowerBoundFull.lean) | Theorem 3 in the full game, for a protocol all of whose calls go to a uniform oracle that the adversary may query: the adversary `Protocol.Adversary.full`, with at most $T-f$ requests, $2^{28}q^3$ queries and $q_U\le1$ honest clients, has the advantage of Theorem 3; by its definition it reads only the requests to corrupt servers and causes no refusal, so it is also an adversary of Section 2 |
| `Tickets.guess_wins`, `Sharing.guess_wins` | [EvidenceTickets.lean](OneRound/EvidenceTickets.lean), [EvidenceSharing.lean](OneRound/EvidenceSharing.lean) | with one corrupt server, for 2 of 2 servers in two rounds and 3 of 3 in one round, an adversary with $T-f$ answers has advantage at least $1/\lvert\mathcal D\rvert-1/\lvert V\rvert$ |
| `Tickets.replay_wins`, `Sharing.twice_wins`, `Tickets.noCheck_wrong` | the same | broken variants lose: without the test of the session, of the mark or of the opening, an adversary with at most four answers and $\lvert\mathcal D\rvert$ queries has advantage at least $1-\lvert\mathcal D\rvert/\lvert V\rvert$; a client that does not test $C$ returns a false key with probability at least $1-1/\lvert V\rvert$ |
| `watch_sees` (both), `Tickets.cut_sees`, `Tickets.starve_sees`, `Tickets.replay_refused`, `Tickets.pub_free` | the same | what the adversary sees of scheduled recoveries and refusals, and what counts for $q_S$, $q_H$ and $q_U$ |
| `Pins.*` | [GamePins.lean](OneRound/GamePins.lean), [TicketsPins.lean](OneRound/TicketsPins.lean), [SharingPins.lean](OneRound/SharingPins.lean), [ReductionPins.lean](OneRound/ReductionPins.lean) | what each move of the game does and what is counted, small cases of the games of the primitives, the two protocols line by line, and what the named adversaries run, ask and output |
| `Witness.Tickets.*`, `Witness.Sharing.*`, `Witness.full_*`, `Witness.opened_*`, `Witness.clearSix_meets` | [Witness/Security.lean](Witness/Security.lean), [Witness/Full.lean](Witness/Full.lean) | the statements of Challenge.lean on the two protocols, and `lower_bound_full`, at concrete parameters, among them the edges of their hypotheses; the one-round protocol with its PRF read as a domain of the oracle that the adversary may query (`Witness.opened`) meets the hypotheses of `lower_bound_full` for 3 of 3 servers, shares of degree 1 and two corrupt servers, and the protocol of `clear` meets them for six servers |
| `capped` and `queries` in `Witness.Tickets` and `Witness.Sharing`, `Witness.advantage_full` | [Witness/Counts.lean](Witness/Counts.lean) | the cap and the queries of the named adversaries at concrete parameters; an adversary keeps its advantage in the full game with honest clients, and without them if it ignores their messages |

The adversaries and variants behind `guess_wins` and the two rows after it are defined in [Evidence.lean](OneRound/Evidence.lean).

### Differences from the paper's game

The game departs from Section 2 in the following points. None of them weakens the adversary against the two protocols.

- Servers draw no coins; the set-up has no public output. The oracle's domain and the password set are finite. Public parameters of the commitments come from the further oracle. Counts and marks are never reset.
- The adversary is deterministic; it can take coins from oracle points that no party uses. For coins drawn from a finite set before the first move, [Coins.lean](OneRound/Coins.lean) bounds the advantage and the probability of a false key by their means over fixed coins.
- One move delivers a request to an honest server together with its reply. The client reads its replies when the adversary lets it step. Set-up messages arrive first. A lost reply or a server that lacks its state appears as a refusal, which the adversary can cause at any time. A request is not delivered once its client has read a refusal in its place; in both protocols, after that, the client returns nothing and stops, which lets the adversary postpone the refusal.
- Besides the number and kind of messages, the channels show every request in the two-round protocol and the label of every request in the one-round protocol.
- There is one name, which is left out of the inputs. Points of the hash functions for other names lie in the further oracle.
- Sets and labels are well formed by type, since servers refuse others without a change of count or mark. In the two-round protocol every request names its set, so a server serves a requested index in any session, not only after a first request, and answers on any ticket whose salt it sent in the session.
- $q_U$ also counts a step on a malformed reply. An adversary that causes a refusal in its place gets the same run without this count.
- In the one-round protocol only queries to $H_2$ count for $q_H$.
- Typing errors are maps from the password to the typed word, and the adversary picks among them. For two rounds, two maps never produce the same word. For one round, each map is the identity or has no fixed point. Errors that depend on the user's coins (Section 3.2) are treated only in the paper.

### The proofs of the two protocols

[Play.lean](OneRound/Play.lean) holds the tools of both proofs, for any game against a state: a bound on events that depend on values the run has not read (`Pr_ever`), the comparison of a game with a simulation through an injection of outcomes chosen by the result of the simulation (`Pr_le_of_program`), and the hybrid argument over keys. The files `TicketsProof*` follow the proof of Theorem 1. `SharingSteps*` hold Steps 1 through 4 of the proof of Theorem 5(c), and `SharingHit`, `SharingTest` and `SharingBets` Steps 5 and 6.

## Checking

```sh
../check.sh one
```

The script needs [elan](../REQUIREMENTS.md). It installs the pinned Lean, downloads Mathlib at the pinned commit along with its build cache and compiles the proofs. Next, the [shared checks](../../../tools/lean/README.md) read these files:

| File | |
|---|---|
| [claims.txt](claims.txt) | the theorems that are claimed, and those that are evidence for the statements |
| [basis.txt](basis.txt) | each recursion on a number under a statement, with the reason why it does no harm |
| [claims.lock](claims.lock) | a hash of each statement with the definitions under it |
| [mutants.txt](mutants.txt), [survivors.txt](survivors.txt) | changes written by hand, and the reason for each change that nothing notices |

The script finishes by replaying the note's modules, without Mathlib, in Lean's kernel. `../check.sh full` also checks every declaration, and all it depends on, Mathlib's lemmas included, in con-leche and nanoda. These two kernels ship with the release of [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0). On Linux, with curl and zstd:

```sh
r=lean-4.35.0-linux   # lean-4.35.0-linux_aarch64 on arm64
curl -L https://github.com/leanprover/lean4/releases/download/v4.35.0/$r.tar.zst | tar --zstd -x -C /tmp
LEAN435=/tmp/$r ONLY='^(build$|kernels)' ../check.sh full   # these two stages alone; the last line is INCOMPLETE
```
