# Symbolic models

This directory contains executable models of the protocols and variants of the [paper](../../hash-based-ppss.pdf), with a bounded search for attacks. The models test the protocols and the implementation requirements; none of the theorems relies on them.

The notation follows the [front page](../../README.md), where both protocols are defined. A user holds a name and a password $\mathit{pw}$ and recovers the key $K$ from any $T$ of $N$ servers, of which $f$ are corrupt. At set-up a secret $s$ is drawn, and a hash $H_2$ derives from it both $K$ and a check value $C$, with which the client compares the value $C'$ that it computes in a recovery. For each name a server gives no more than $B$ answers, and $q_S$ is the number of answers that honest servers give to the adversary. The models cover the two protocols and two variants.

- *Two rounds.* Every set $S$ of servers holds $L$ one-time tickets $z$, indexed by $j$. Within a single session, a server marks a ticket and sends its part of the ticket's salt. The client requires the servers to agree on $j$, $C$ and a stored value $c_z$, and sends a digest of salt and password under a hash $H_1$. The PRF answers of the servers unmask $s$ from $c_z$.
- *One round*, which tolerates $f\le f_0$. The answers add up to $s+a(\mathit{pw}-\mathit{pw}')$, where $a$ is a shared random value and $\mathit{pw}'$ is the typed password.
- *Refill*, sketched in Section 6 of the paper, extends the two-round protocol and runs after a successful recovery. It installs a new range of tickets under fresh seeds from the servers and MACs from the client, and resets the servers' counts.
- *The linear variant*, sketched in the same section, replaces $H_1$ and the PRF with affine functions. It needs two rounds, or one if the servers interact.

A *change* is a deliberate alteration of a protocol or model ([below](#changes)), made up of switches whose names are set in code type. A switch's effect shows where `tickets.py` or `field.py` tests its name.

| File | |
|---|---|
| [search.py](search.py) | symbolic values, the knowledge of the adversary, exhaustive search and random walks |
| [fast.c](fast.c) | optional C versions of the inner functions of `search.py`; both hash states with the mixing function of SplitMix64 |
| [tickets.py](tickets.py) | the two-round protocol and refill |
| [field.py](field.py) | the linear variant (two rounds, and one round with interacting servers) and the one-round protocol |
| [verdicts.py](verdicts.py) | runs the search on all parameter sets and all changes |
| [verdicts.txt](verdicts.txt) | the output of `verdicts.py` |
| [test_search.py](test_search.py) | tests of `search.py` on small cases with known answers |
| [replay.py](replay.py), [replay.out](replay.out) | runs the models beside the programs `../ppss.py` and `../oneround.py` ([below](#the-models-against-the-programs)), and its output |
| [fastcheck.py](fastcheck.py), [fastcheck.out](fastcheck.out) | tests `fast.c` against `search.py` ([below](#the-c-code-against-python)), and its output |

## Running

```sh
python3 verdicts.py [-k WORD] [-t]
```

Run without arguments, the program prints the contents of `verdicts.txt`. The option `-k` restricts it to the changes whose name includes the given word, while `-t` prints the attack traces. Since the search runs without a time limit and seeds its random walks with a fixed value, its output is the same on every machine. Using the C code, whose build command sits in the first lines of `fast.c`, a full run on 8 cores needs between ten and thirty minutes, depending on the processor; without it, roughly triple the CPU time. `../../check.sh full` compiles the C code, runs the search and fails if anything differs from `verdicts.txt`, down to the numbers of states.

## Model

PRFs, hash functions, MACs, commitments and the client's channels are ideal, and fields have generic size. Worlds $q=0,\dots,m$ run in parallel, and in world $q$ the password is word $q$. The adversary may guess the words $1,\dots,m$, never word 0. A guess counts as tested once the view in its world is enough to check it, or once an honest party in that world takes a different branch from the one taken in world 0.

The adversary controls the network and the corrupt servers and runs clients of its own. It picks each message from a finite list of options, among them false indices, salts, values, marks, answers, seeds, sets and lists. The models differ in the following points.

- `tickets.py` lets the adversary replay, delay or repeat replies from corrupt servers. In `field.py` a corrupt server sends one reply to every request; in the three parameter sets where the adversary knows the password and $s$, it has no clients running.
- In `tickets.py` the adversary can restart any honest server, except in the parameter set that limits it to a single first-round request, sent to one or more servers (a stray request). In the linear models it can restart only the first honest server. In the one-round protocol, servers keep no volatile state and no server is ever restarted.
- A server executes each step atomically. A request can be interleaved between a test and the write that follows it only under the changes `test-then-mark`, `count-after-answer` and `open-before-mark`.
- The adversary holds a second name in every model but the two-round linear one. Because the protocols keep the state of different names apart, the second name makes a difference only under `session-keeps-index`, `count-over-all-ids`, `id-from-servers` and `keys-not-for-id`.

No model represents probabilities, lengths of values (short commitments are handled in `../oneround.py`), the corruption of clients, erasure, set-up messages or replies from honest servers that arrive late, an identical typing error made a second time, refill in the linear variant, or the paper's lower bound on one-round protocols. In addition, `field.py` does not model malformed values, refusals sent as messages, duplicated messages (other than under `request-replayed`) or the way interacting servers agree on the index, which the adversary chooses at each server instead. For the one-round protocol the search fixes $f_0=1$; there the context of a commitment names neither the set nor the server.

## Parameter sets and search

| Model | Sets | Parameters |
|---|---|---|
| two rounds | 10 | $T\le N\le3$, $B\le4$, $L=2$, except $L=4$ and $L=6$ in two sets without a corrupt server |
| refill | 7 | $T=2$, $N\le3$, $B\le3$, $L\le2$, up to two new ranges of up to two tickets |
| linear, two rounds | 6 | $T\le N\le3$, $L\le2$, $B=1$ or $9$ |
| linear, interacting servers | 7 | as above |
| one round | 11 | $f_0=1$, $B=1$, $2$ or $9$, and $N=T=3$ or $N=4$ |

The adversary has up to two words to guess and runs interleaved with up to two honest clients. Six of the sets in `tickets.py`, two for the two-round protocol and four for refill, check liveness and add one to three undisturbed recoveries. The other three sets for refill check secrecy. No set for refill hands the adversary the password and $s$. For the one-round protocol, the three sets with $N=4$ contain no honest client and admit only certain kinds of request, and one set with $N=T=3$ has $f=2$ corrupt servers, more than $f_0$. In `verdicts.txt`, `U` is the number of honest clients, `m` the number of words, `E` the number of new ranges and `L2` their size; the defaults are given at the start of the classes `PPSS` in `tickets.py` and `Base` in `field.py`.

A move of the honest schedule has cost 0 and a deviation a positive cost: a request sent by the adversary, say, a false field in a reply from a corrupt server, an out-of-order delivery or a restart. All 41 sets are searched exhaustively to a total cost of 4, except set 7 for refill, searched to cost 3. The largest set has 1,482,303 states. After that, 2000 random walks are run, with cost capped at 7 in `tickets.py` and at 6 in `field.py`. States are merged when their 61- or 64-bit hashes coincide, so a collision could hide a state, in the largest search with probability at most about $2^{-16}$.

## Goals

- No more than $\lfloor q_S/(T-f)\rfloor$ guesses are tested; no password is ever tested offline.
- An honest client either returns $K$ or returns nothing, even when the adversary knows both the password and $s$.
- A server provides no more than $B$ answers. Under refill, each successful recovery permits at most one reset of its count, and installing a range requires a successful recovery.
- Typing errors stay hidden: in `tickets.py` no digest repeats, and in `field.py` the view leaves the difference between two typed passwords undetermined.
- A recovery lasts no more than three rounds; an undisturbed recovery lasts two if the servers' marks agree; and a single stray request pushes at most one recovery into a third round (`tickets.py`).
- An undisturbed recovery or refill succeeds if a ticket, an answer, and a range are still available. `field.py` checks this solely for the deviation-free schedule.
- In the two-round protocol, $T$ corrupt servers cannot obtain $K$ without a search. As the change `beyond-T-corrupt` shows, the linear variant with two tickets for a set leaks the password in this situation.
- In the one-round protocol, obtaining $K$ takes $T-f$ answers, for $f_0+1\le f\le T-1$ as well.

The search finds no violation on the 41 sets. In every set that checks the first goal, some explored run tests a guess (`guesses tested` in `verdicts.txt`).

## Changes

Each switch takes out or modifies a single clause of a protocol or of the model. A change consists of one switch, or of several joined by `+`; the suffix `@n` limits it to set $n$. Every switch with the prefix `beyond-`, along with `rollback` and `one-more-corrupt`, steps outside the model considered in the paper. The search for a change covers all sets of its model, first at cost 0, next at cost 1 and so on up to the bound of each set, with no random walks; `verdicts.txt` stores the cheapest attack's cost, set and violated goal.

For 152 of the 177 changes a violation is found, and each goal is violated by one or more of them. The 25 without a violation break down into ten alternative readings of a clause, two pairs whose second switch repairs the first, two controls on a single set, and eleven changes to a clause whose purpose is also served by some other part of the protocol or of the model. That a bounded search on ideal channels finds no violation does not show a change to be safe, and the theorems cover only the protocols and channels as the paper states them.

| Changes without a violation | Reason |
|---|---|
| `serve-any-ticket` (alone and with `empty-value-taken`), `duplicates-on-links` (two rounds and refill), `seed-by-set`, `seed-from-key`, `answers-kept-in-session`, `agree-again`, `adder-last` | Alternative readings of a clause, most of them laxer than the paper. |
| `request-replayed` | An alternative reading of the channel for the one-round protocol: the request of an honest client is served again, and the reply goes only to that client. |
| `second-set-up+old-marks-kept`, `range-mark-by-set+seed-by-set` | The second switch repairs the first. The second set-up is not offered in the sets that check liveness. |
| `agree-no-C@1`, `seed-kept@2` | Controls for the changes `agree-no-C+not-all-answers@1` and `seed-kept+salt-no-range+answer-no-range@2`, which give violations on the same sets. |
| `no-domain-bit+h1-no-ticket` | An empty digest returns only the part of the salt that the session already has. Salts are fresh for each ticket, and the answer binds $z$. |
| `salt-no-range+answer-no-range` | Seeds are fresh for each range. Adding `seed-kept` gives an offline test. |
| `agree-no-j+agree-no-c`, `no-agree-j`, `no-agree-c` | If the indices differ, the server's test that it sent its part of the salt in this session, or the test of $C$, stops the run. If the values $c_z$ differ, the client returns $K$ or nothing. |
| `not-all-answers` | The client tests $C'$ against the value $C$ on which all replies agree. Adding `agree-no-C` lets the adversary test a guess without an answer. |
| `least-unmarked` | The index is the same when all servers are honest. It can differ, without harm, when a corrupt server reports false marks. |
| `mac-no-session+mac-no-S+mac-no-range+mac-no-values` | On ideal channels the adversary never sees a tag under the key of an honest server. |
| `duplicates-on-links+install-again`, `install-clears-marks` | The first installs the same values again, and in the second a range has no marks before it is installed. The three switches together give an offline test, as does `serve-before-install+install-clears-marks`. |
| `h2-no-password` (one round) | The sum of the answers is $s$ only for $\mathit{pw}'=\mathit{pw}$, and a corrupt server cannot cancel $a(\mathit{pw}-\mathit{pw}')$ without knowing $a$. In the linear models the same change gives a violation. |

## The models against the programs

```sh
python3 replay.py [-k WORD] [-v]
```

This test compares the models of the two protocols with the programs [ppss.py](../ppss.py) and [oneround.py](../oneround.py). It runs for roughly a minute on 8 cores and is part of `../../check.sh quick`; `-v` prints the first difference per edit of a program.

Each move of the model is also executed on the program's servers and clients. Each symbol of the model takes its value from the program's hash functions and coins. Hence the two sides must agree bit for bit on the set-up and on each request, reply, refusal and result. Inputs kept apart in the model must hash to different values in the program. After a move of the two-round model, and at the start of the one-round model, further requests are tried on copies of the servers, including requests that the search never sends. The inputs and outputs of the programs' hash functions are checked directly, as is the result of a recovery with one false value at each place.

- The two sides agree on the 10 sets for two rounds, the 11 sets for one round and 8 further sets, which reach $L=4$ with a corrupt server, $N=4$ for two rounds and $f_0=2$ for one round. The runs cover 263,849 states of exhaustive search, to the cost printed for each set, and 200 random walks per set.
- Of the 82 attacks in `verdicts.txt` on these two protocols, 73 also run on the programs. For 60 of them the program is edited as the switch alters the model; the unedited program differs from the altered model. The remaining 13 change the adversary, the channels, the set-up, the parameters or the coins, which `replay.py` supplies.
- Each of 94 edits of the programs (66 counterparts of switches or changes and 28 further faults) shows up as a difference from the unaltered model.

The comparison has these limits.

- No program implements refill or the linear variant. The programs hold one name and process each request atomically. `replay.py` provides the channel, which keeps the first reply to a request, the restart, which clears the sessions, and repeated set-ups and rollbacks. The 12 changes listed in `replay.out` as having no counterpart, 9 of them with an attack, are not replayed.
- `tickets.py` accepts a second encoding of a set (a list out of order) and of an index (17 for 1), which the changes `mark-by-list` and `mark-by-number` need. Both are refused by the program; after checking that refusal, the test sends the ordered list and drops the request for index 17.
- The commitments of `field.py` have no server in their context; those of `oneround.py` do. The test gives the commitment at each place of a list the context of the server at that place. Five attacks move a commitment to another place, so they run on a program whose context omits the server.
- World 0 is the only world replayed. A false key, an answer beyond the cap, a repeated digest, an extra round and a failed recovery are observed in the program. Whether a view tests a password, gives $K$ or shows a typing error is decided by `search.py`, on a view holding the program's values.

## The C code against Python

```sh
python3 fastcheck.py
```

This test needs gcc and the Python headers, runs in roughly two minutes on 8 cores and is part of `../../check.sh full`. It builds `fast.c` once as usual and once with AddressSanitizer and UndefinedBehaviorSanitizer. Both builds must match the Python code on 15,000 rounds of random operations (arithmetic, interpolation, knowledge, copies and hashes of states) and keep reference counts constant. Python and both builds then run 97 lines of `verdicts.txt` (18 small parameter sets and the 79 changes with an attack of cost at most 1), and must print the stored line and the same attack. Eleven faults planted in `fast.c` must be found. The width of the hashes of states is not tested. The recorded output is the same on x86-64 and arm64, with gcc 13.3 and Python 3.12.
