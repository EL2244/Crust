# Symbolic models

This folder holds two executable models and a bounded search for attacks on them. They check the protocol as it is printed in the paper, and no proof relies on them. We follow the notation of Definition 1 and Figure 1 in the [paper](../../paper.pdf) and the terminology of [SOUNDNESS.md](../../SOUNDNESS.md#terms). In short, n holders share a key with threshold t. For m of them the ideal preprocessing F_pre outputs a presignature, carrying a hidden value a and a table x over a field K. Fin completes it on a message. Each signer hides its shares of a and x under one-time pads that it derives from a seed. An untrusted coordinator issues requests that name a session, a quorum and a message. A request is complete when all of the quorum's honest members have replied. A *size* fixes these numbers and says who enforces single use (one message per presignature). An *alteration* weakens a clause of the protocol, and *monitors* test the properties listed below.

- `protocol.py` models Figure 1 (F_pre with the holders' inputs and storage, plus both rounds). The game enforces single use for most sizes. For three sizes the signers' applications (callers) handle it themselves, recording the first message they approve and relying on quorums Q with 2|Q| ≥ m + t. For two, the coordinator behaves as the figure prescribes.
- `preprocessing.py` models the case of two seed trees with two leaves apiece: the stored MQOM key, the tag that detects altered shares, the key check that verifies this tag, the committee that runs the MPC, and the order in which that committee opens values.
- `search.py` contains the values, the adversary's view and two searches: one explores every path up to a bound on deviations from an honest run, the other uses random walks. The optional module `searchfast.c` implements the inner loops in C and hashes states with the mixing function of SplitMix64.
- `model.py` enumerates the sizes and alterations and prints `model.out`.
- `test_search.py` tests the search and the monitors.

## Scope

The sizes cover n = 3 to 5 holders with t = 2 or 3, two messages, one or two sessions and at most three preprocessing runs. In one size there are two keys. The adversary corrupts up to t − 1 holders, chosen statically at the start, and these may or may not be signers of a session. It chooses the requests in both rounds, the inputs of corrupt holders and the offsets they add to their key shares, as well as the ordering of every step. It can suppress outputs, restart holders, name a different key and name the committee.

The monitors check these properties. The values a and x leak nothing beyond what one call to Fin per session reveals, on a message with a complete request. Every x is opened at a single challenge. The key remains hidden, and the key check rejects every other key. If the callers apply their rule, single use holds. An honest coordinator never outputs an invalid signature, and outputs a signature in every run that has no deviation.

The models idealize the PRF, the digest of the message, the hash H in Fin and the choice of the challenge, F_pre or the MPC, and the channels to them. They take K to be a prime field, with one coordinate for a and three for x. Collisions, guesses and probabilities lie outside the models, whose notion of a leak is a linear relation that the view determines. The models also leave out the signature schemes with their trees and simulators, the inner workings of the MPC, parties whose only role is to help in the MPC, key generation, a party that knows the entire key and signs unaided, the other two rules for single use (a log, a fixed quorum), resharing and adaptive corruptions.

## Results

No violation appears in the unaltered models at any of the 24 sizes (58,423 states and 61,246 random steps). For each size, `model.out` records the deviation bound up to which that size is searched exhaustively; three sizes are covered by random walks only.

Each alteration turns on a single switch from the lists `SWITCHES` in `protocol.py` and `preprocessing.py` (or several, in four cases) and is run at the sizes that exercise the clause it targets. The alteration either removes or weakens that clause, or replaces it with an interpretation that the paper rules out. Of the 103 alterations, the search reports a violation for 90; the last lines of `model.out` tally the 53 alterations that weaken a clause of the implementation conditions C1 to C7 (Section 7 of the paper). Condition C8, which concerns other uses of the key, has no counterpart clause in the models. The remaining 13 alterations, named as in `SWITCHES`, where each name is explained, are:

| Alteration | Why no violation appears |
|---|---|
| seed-kept, seed-no-sid; mask-no-pk, digest-no-pk; input-again, sid-not-new | each clause is covered by the other of its pair, and the pair is caught |
| seed-no-i | seeds are fresh for each holder |
| mac-no-beta, no-fifth-power | an attack needs a guess or a collision |
| no-own-in-Q, Q-ordered, check-before-outputs, input-again+input-newest+seed-newest | no leak with ideal primitives at these sizes |

## Running

`python3 model.py -j 8` takes about fifteen minutes of processor time, or five if the C module is used. Because the limits of the search count moves and not time, the output is identical either way. The options `-k WORD -t` print the attack on every alteration with WORD in its name. Building the C module requires the Python headers (`python3-dev`):

    cc -O2 -shared -fPIC $(python3-config --includes) searchfast.c -o searchfast.so
