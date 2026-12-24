# Moulin on a quorum and chained Moulin: measured costs

Here are the measured costs of a signature for four programs that implement Moulin on a quorum and chained Moulin, with bounds that extend to [the binary](../../ideas/methods/machine-code.md). [The page](../../ideas/test-hidden/moulin-quorum.md) explains the designs, and [a section below](#beside-other-designs) compares them with other designs.

At 17 of 25 with eight corrupt parties and all 25 doing the preprocessing, a later signature of Moulin on a quorum costs the busiest party 266 kB sent, 73 ms and 4.56 rounds. Nine tenths of the bytes belong to a batch of 32 nonces, which yields about twenty signatures. The batch must be used up within its lifetime, by default half an hour at the coordinator and an hour at a party. A single message pays for a whole batch, 4.86 MB.

These costs are for a weaker goal than a long-term key. [The forgery bounds](../../proofs/moulin-quorum.md) cover $`2^{59}`$ adversary moves besides hash queries, which on a quorum is around $`2^{52}`$ signatures among 25 parties, and $`2^{50}`$ among 100. They are stated for up to $`2^{252}`$ hash queries on a quorum, and only $`2^{120}`$ for the chained programs. For ML-DSA-65 with a thousand starts of key generation, [the search among challenges](../../proofs/moulin-quorum.md#8-concrete-bounds) makes the main bounds on a quorum trivial from $`2^{215}`$ classical and $`2^{107}`$ quantum queries.

| Program | Design | Parameter set | KEM | Who answers after the message |
|-|-|-|-|-|
| [quorum-65](../../machine/quorum-65), [quorum-87](../../machine/quorum-87) | Moulin on a quorum | ML-DSA-65, -87 | ML-KEM-768, -1024 | any quorum of the batch's holders, $`T`$ of them approving |
| [chained-65](../../machine/chained-65), [chained-44](../../machine/chained-44) | chained Moulin | ML-DSA-65, -44 | ML-KEM-768 | all signers of the batch |

All four run [the lighter layer](../../ideas/test-hidden/moulin-lighter-layer.md).

## What is counted

Each party runs its proved x86-64 binary on fresh keys produced by key generation, with the sealed layer enabled, and an unmodified verifier checks every signature. Costs are counted by [the rules of the benchmarks](../README.md#counting-rules), using our own harness, [a script](moulin-quorum.py) that relays every message. It differs from the common harness in five respects.

- Times come from replays of one recorded run. They are processor times on one core of the processor of the common tables, for a party that both deals and signs and for the coordinator on one thread. Each call of the party is timed as the median of nine [replays](moulin-quorum-replays.txt), and the coordinator as the median of five. On this processor the calling program leaves speculative store bypass on; where it disables it, [a batch takes longer](../../bench/ct/README.md#the-proved-binaries), by 9 to 28% at 17 of 25 on Ice Lake and Granite Rapids. The common tables report medians over runs with fresh keys. No timed coordinator kept records for replaying a failed batch, although both coordinators do so as built.
- All rows are scaled to the pooled yields of Table 4, since single batches give 14 to 24 signatures. The bytes in a row are the bytes of a batch divided by the signatures a batch yields, plus the bytes of an online phase times the number of phases per signature.
- Rounds are given in two counts. The first counts the three rounds of each phase and, on a quorum, the round that follows when Assemble refuses a response. The second adds the rounds the coordinator, as built, waits for around each phase: on a quorum, a poll of approvers before each phase; in chained Moulin, the empty replies to the reclaim request after a phase that produced no signature. The coordinator also waits for these after a phase that produced a signature, once the signature has been output, so a message queued behind another waits one more round. The second count is the one to use for comparison.
- Batches are counted as offline, as for a party holding a spare batch; this doubles the memory given in Tables 1 and 2. As built, the coordinator on a quorum generates the next batch when a message arrives and none is available. That message waits 23 rounds, which adds 1.1 to 1.2 to each mean. The chained coordinators generate one batch when each call begins, over 21 waits.
- Bytes of the calling program are excluded: framing, tags on links, the task sent at the start of a run, and the poll, which carries the message down and one byte back.

## Cost of a later signature

For 17 of 25, Moulin on a quorum sends a seventh more than chained Moulin; with 5 parties the excess is a ninth, and with 100 almost a quarter, in part owing to larger check fields and longer tags. Its poll adds one round. If only 17 of the 25 parties do the preprocessing, no packing is possible and the bytes triple.

| Design | Sent (online, kB) | Received | First signature | Rounds: phases; as built | Party time | Coordinator time | Stored |
|-|-|-|-|-|-|-|-|
| on a quorum of 21 among 25 holders | **266 kB** (21) | 254 kB | 4.86 MB | 3.44; 4.56 | 73 ms | 121 ms | 33 kB + 38 MB |
| the same, only 17 prepare and hold, one value on a polynomial, quorum 17‡ | 818 kB (22) | 626 kB | 15.7 MB | 3.44; 4.56 | 187 ms | 155 ms | 33 kB + 131 MB |
| on a quorum, ML-DSA-87 | 314 kB (24) | 300 kB | 6.31 MB | 3.27; 4.34 | 86 ms | 143 ms | 42 kB + 50 MB |
| chained | 232 kB (21) | 220 kB | 4.18 MB | 3.36; 3.48 | 94 ms | 101 ms | 33 kB + 37 MB |
| chained, ML-DSA-44 | 177 kB (18) | 165 kB | 3.36 MB | 3.28; 3.38 | 69 ms | 71 ms | 27 kB + 29 MB |

**Table 1.** 17 of 25 with eight corrupt, in batches of 32. Unless the row states otherwise, all 25 parties preprocess with five values packed per polynomial, and in chained Moulin the first 17 sign. The overlap is 17, and all holders respond. *Stored* gives the share with its keys and the memory of one batch, which the programs hold at full size until the batch is exhausted. A first signature requires a batch of 32. Bytes marked ‡ come from the records behind the timings; in these records quorum-65 covers eight phases rather than a whole batch, and the bytes received in a batch are those of the first party. Where both sources exist, harness and records differ by at most 2 kB (266 against 268 in the first row).<sup>[measured, scaled](moulin-quorum.out)</sup>

| Design | Sent (online, kB) | Received | Batch, sent | Rounds: phases; as built | Party time | Coordinator time | Memory of a batch |
|-|-|-|-|-|-|-|-|
| **3 of 5, one corrupt** | | | | | | | |
| on a quorum of 4 among 5‡ | 371 kB (13) | 427 kB | 7.42 MB | 3.27; 4.35 | 84 ms | 46 ms | 71 MB |
| on a quorum, ML-DSA-87‡ | 467 kB (16) | 540 kB | 9.73 MB | 3.21; 4.27 | 106 ms | 57 ms | 93 MB |
| chained | 335 kB (18) | 382 kB | 6.58 MB | 3.24; 3.32 | 140 ms | 40 ms | 69 MB |
| chained, ML-DSA-44 | 258 kB (14) | 293 kB | 5.27 MB | 3.18; 3.24 | 105 ms | 30 ms | 54 MB |
| **67 of 100, 33 corrupt** | | | | | | | |
| on a quorum of 84 among 100 | 205 kB (54) | 192 kB | 2.98 MB | 3.44; 4.56 | 101 ms | 0.77 s | 22 MB |
| on a quorum, ML-DSA-87‡ | 229 kB (55) | 218 kB | 3.78 MB | 3.27; 4.34 | 117 ms | 0.91 s | 28 MB |
| chained | 167 kB (42) | 161 kB | 2.48 MB | 3.36; 3.48 | 117 ms | 0.53 s | 22 MB |
| chained, ML-DSA-44‡ | 135 kB (38) | | 2.03 MB | 3.28; 3.38 | 92 ms | 0.38 s | 18 MB |

**Table 2.** Small and large groups. All $`N`$ parties preprocess, packing two values per polynomial among 5 and sixteen among 100. The overlap is $`T`$, and all holders respond. An empty cell means no run was made on the harness.<sup>[measured, scaled](moulin-quorum.out)</sup>

The quorum programs run the batch check in larger fields and with a faster arrangement than the chained programs. On ML-DSA-65 among 25 parties their advantage in time lies wholly in the batch, 1.12 s against 1.54 s. Among 100 the batches need 1.59 and 1.68 s, and most of the advantage lies in the online phase, 18 ms versus 29.<sup>[measured](moulin-quorum.out)</sup>

## Absent and false holders

Holders excluded by the poll cost no round, although the poll may wait until its deadline. At 17 of 25 on ML-DSA-65, a signature costs 268 kB with four holders excluded, and 270 kB with eight excluded at an overlap of 9. Four holders that go silent after the poll cost one round in each phase that names them. The harness names them every time, giving 268 kB in 4.56 rounds, or 5.68 including the poll. The coordinator as built names first the holders that responded promptly in the previous phase. With identical seeds, the runs with four absent produced signatures in the same 14 of 18 phases as the run with none absent.<sup>[measured, scaled](moulin-quorum.out)</sup>

These costs hold as long as the same holders remain absent, since a reclaimed nonce can be used only by the holders that reclaimed it. Without reclaimed nonces, lists of three exhaust a batch in eleven phases, giving about half the signatures. At 3 of 5, with a faulty holder drawn afresh in each phase whose nonces all holders still have, eight batches gave 20.4 signatures each on ML-DSA-65 and 22.0 on ML-DSA-87, against 21.5 and 21.9 over eight batches with no fault. These samples are too small to size the loss.<sup>measured: [65](../../machine/quorum-65/moulin/tests/results-x64.txt), [87](../../machine/quorum-87/moulin/tests/results-x64.txt)</sup>

| Fault, in each phase | 17 of 25, four faulty: rounds; kB sent; named | 67 of 100, sixteen faulty |
|-|-|-|
| none | 3.08; 22.5 | 3.05; 51.4 |
| left out | 3.12; 25.1 | 3.00; 53.6 |
| silent | 4.12; 25.2 | 4.00; 53.7 |
| false tags on the view | 4.12; 23.2; none | 4.00; 51.7; none |
| false shares of the test values | 3.12; 25.1; all four | 3.00; 53.6; all sixteen |
| false terms | 3.12; 23.1; none | 3.00; 51.6; none |
| false encrypted shares of the response | 3.50; 24.5; two | 3.25; 53.0; four |

**Table 3.** One online phase on ML-DSA-87, without the poll: means over eight phases for each kind of fault, seven of which produced a signature, and over a whole batch for no fault. Bytes are those of the busiest honest holder. The faulty holders are the same in every phase and all misbehave in the same way. Four false terms among 25 points, and sixteen among 100, lie within the decoding radius at degree $`2f`$, so no check of terms was run. False terms raise the coordinator's time per phase from 38 to 89 ms among 100.<sup>[measured](moulin-quorum-replays.txt)</sup>

## Yields

| Parameter set | Batches | Signatures a batch | Phases a signature | Refused by Assemble | Serves |
|-|-|-|-|-|-|
| ML-DSA-65, $`f \ge 8`$ | 212 | 19.75 | 1.121 | 7.1% | 17 of 25, 67 of 100 |
| ML-DSA-65, $`f = 1`$ | 81 | 20.73 | 1.079 | 3.5% | 3 of 5 |
| ML-DSA-87, $`f \ge 8`$ | 98 | 21.67 | 1.072 | 4.8% | 17 of 25, 67 of 100 |
| ML-DSA-87, $`f = 1`$ | 81 | 21.57 | 1.057 | 3.7% | 3 of 5 |
| ML-DSA-44, $`f = 8`$ | 18 | 21.06 | 1.095 | 6.9% | 17 of 25, 67 of 100 |
| ML-DSA-44, $`f = 1`$ | 43 | 21.65 | 1.060 | 3.8% | 3 of 5 |

**Table 4.** Whole batches of 32 nonces with no absent or false holders, run on the binaries or on the C code generated from the programs. A phase lists up to three nonces. Since both designs on ML-DSA-65 use one signing layer, they share its rows. No theorem gives these rates.<sup>[measured](moulin-quorum-yields.tsv)</sup>

The table leaves out the harness's fifteen batches of this kind. They gave 14 to 24 signatures, and would change no yield by more than 0.13.<sup>[measured](moulin-quorum.out)</sup> Among 100 parties, the 32 batches on ML-DSA-65 in the table gave 19.9 signatures each, against 19.7 among 25. ML-DSA-87 has five batches among 100; ML-DSA-44 has none.

## Key generation and resharing

| kB sent by the busiest party | 3 of 5 | 17 of 25 | 67 of 100 | Time at 17 of 25 |
|-|-|-|-|-|
| key generation on a quorum | 383 | 664 | 936 | 0.17 s |
| the same, ML-DSA-87 | 420 | 729 | 1,042 | 0.19 s |
| chained | 313 | 532 | 762 | 0.12 s |
| the same, ML-DSA-44 | 253 | 451 | 676 | 0.10 s |
| resharing on a quorum: old party; new party | 52; 11 | 93; 60 | 228; 242 | 16; 14 ms |

**Table 5.** One run of key generation that ends with a key, in 28 rounds, and one resharing from $`\max(T, 2f+1)`$ old parties to a committee of the same size, in 7 rounds. As built, each takes one more round for the parties' reports. Runs that end at a test of the key are not counted.<sup>measured: [runs](moulin-quorum.out), [records](moulin-quorum-replays.txt)</sup>

<a id="beside-other-designs"></a>
## Comparison with other designs

[Table 3 of the note](../../ideas/test-hidden/moulin-quorum.md#cost) compares both designs with five others, and Table 6 adds three more. Figures for all other designs come from [the cost tables](../../ideas/across/frontier-tables.md), with computed bytes for the covering and for Graupel; sealed Frazil is taken as the plain row plus 2.2 kB by count.

| 17 of 25, eight corrupt | kB sent; at 67 of 100 | Rounds | Work | Rungs of core; machinery | Clones tolerated | Who answers after the message |
|-|-:|-:|-:|-|-|-|
| [Frazil on a covering](../../ideas/across/large-groups.md#pseudorandom-secret-sharing-on-coverings) | 33 | 3.2 | under 2 s | 1; 1 | none | any 21, named |
| [Robust Frazil](../../ideas/test-hidden/frazil-robust.md) | 23 | 3.2 | 23 s | 1; 1 | none | any 17 named; cheaters are dropped |
| [Gyre](../../ideas/test-opened/gyre.md) | 3,410; 3,660 | 13 | 0.3 s | 2; 1 | none | any 17, as they come |

**Table 6.** Bytes sent by the busiest party and processor time of one party, for a later signature at ML-DSA-65, when all 25 preprocess, nobody cheats and a batch is ready. The first two times, and that of sealed Frazil in the note, use AES. KMAC, which the theorems assume, costs about four times [the counted 2.4 s](../../code/calc/variants/coverings_adaptive_work.py) on a covering, a count that is about twice the time of the run, and an [estimated](../../code/calc/variants/frazil_signer_sets.py) 8 to 14 times as much on all seeds, depending on the signer set (11 for an average set).

### Designs with fewer bytes

[Frazil for large groups](../../ideas/across/large-groups.md#frazil-for-large-groups) sends less than half as much as Moulin on a quorum with about the same computation, and at 67 of 100 it needs a quarter of the bytes and a third of the computation. A chained form brings it to 3.35 rounds by count, keys shared by three parties bring it to 90 kB, and [its sealed form is open](../../proofs/resets-seeds.md#8-frazil). Up to 25 parties, seed-based designs cut the bytes to between a seventh and a twentieth, down to a mean of 14 kB for [Pingo on teams](../../ideas/test-hidden/pingo-wider-check.md), at the cost of half a second to twenty seconds of computation. [Graupel](../../ideas/test-hidden/graupel.md) keeps its cost with sixteen corrupt parties and no clones, and with eight, again without clones, sends far less [by turns](../../ideas/test-hidden/graupel-turns.md). [Signs on lines](../../ideas/test-hidden/signs-on-lines.md) sends less at 17 of 25, like for like, in batches of 240 or 1,200 and without a proof under the sealed layer.

### Designs with fewer rounds

The closest competitor to chained Moulin is [three-round Moulin](../../ideas/test-hidden/moulin-majority-three-rounds.md), at about the bytes of packed Moulin. It takes $`3/0.58 = 5.2`$ rounds with one attempt at a time, or 3.2 with three attempts in parallel, using 1.9 times as many nonces. Chained Moulin needs 3.5 rounds for a third fewer bytes than packed Moulin and 1.6 times its computation at 17 of 25, with no six-round phase to identify a cheater. Among seed-based designs, Frazil signs in 2.15 rounds for 47 kB and 32 s, sealed for 3 kB more, or unsealed on a covering for 65 kB (59 as run) and 1.3 s.

### Responses in arrival order

Gyre, [robust packed signing](../../ideas/test-hidden/robust-packed.md) and [robust Graupel](../../ideas/test-hidden/graupel-robust.md) also accept responses as they arrive, and also drop cheaters from their batches, the second at about the bytes of packed Moulin and the third, excluding its dealing, at far fewer, for seconds of computation. They count a clone as corrupt, except for [forms of Gyre](../../ideas/across/state.md#with-one-good-signer) that trade clones for absences [as a quorum does](../../ideas/test-hidden/moulin-quorum.md#quorums). [Robust Frazil for large groups](../../ideas/across/large-robust.md) preprocesses with holders absent and identifies cheaters, on rung 1, at about the bytes of its plain form while all respond, and tolerates no clones.

### Larger groups

At 67 of 100, Moulin on a quorum sends more than packed Moulin, since terms and corrections grow with the number of holders, and both party and coordinator computation take over twice as long.

### First signatures and absent parties

A first signature costs 4.2 MB chained and 4.9 MB on a quorum, compared with around 1 MB for packed Moulin on a batch of four, 0.7 MB for Frazil for large groups, and under 0.1 MB for Graupel and for plain Frazil in three rounds on all seeds. Packed Moulin keeps 1 MB in memory where a holder here keeps 38. The coordinator as built keeps one batch per stream of messages. With eight parties outside the batch, the cost of a later signature triples, whereas robust Frazil sends 116 kB, Pingo and Graupel keep their costs, and [Rime on a ramp](../../ideas/test-split/rime-wider.md#a-ramp-key-under-an-honest-majority) sends 364 kB for about the same computation, on rung 3 and under a weaker notion. Holders that go silent after the poll, or send false values, add rounds to unseal, to repeat a reply, to check terms and to fetch more shares of the response.

## Commands

```
MHZ=3200 python3 moulin-quorum-replays.py WORK 1,2,3,4 > moulin-quorum-replays.txt
python3 moulin-quorum.py all WORK 4 > moulin-quorum.out
python3 moulin-quorum.py table moulin-quorum.out
```

WORK is a scratch folder, 1,2,3,4 the CPUs for the replays and 4 the number of cores. The first command records one run per setting and replays it, with record.py and bench.py in each program's tests. The second links the binaries, performs the runs and prints [the output](moulin-quorum.out), a line of counts for each key and then the tables. Seeds are fixed, so bytes and rounds are reproducible on any x86-64 machine. The times of these runs do not enter the tables; summed to a signature, those of a dealer and of the coordinator are within 4% of the replays.
