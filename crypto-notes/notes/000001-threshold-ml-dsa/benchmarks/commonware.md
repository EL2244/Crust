# Simplex with ML-DSA vote lists: full-validator simulations

When Simplex runs on ML-DSA votes, a certificate is a list of signatures, one per voter, and how that list is distributed shapes performance. The comparison is between two forms. *Whole lists* treat certificates as Simplex treats any certificate, sending each one complete to every peer. This form loses ground to BLS as the committee grows. At 100 validators it manages 0.417 of BLS's block rate while sending 297 times as many bytes per block, and at 64 validators on 100 Mbit/s links the chain comes close to stopping or stops outright. With *announced lists*, the same lists are [announced](../ideas/chain/announced-lists.md) on the [certificate relay](../specs/certificate-relay.md) and sent when a peer asks for them. This form holds level with BLS at every size from 4 to 100 validators. With 100 kB blocks it runs at 1.01 to 1.04 times BLS's block rate and reaches finality in 0.92 to 0.98 of BLS's time, while sending 1.25 to 5.23 times as many bytes.

## Setup

The figures are from [chain-sim](../commonware/sim), which runs Commonware's network stack, block broadcast, marshal and Simplex without modification. Its links are [modelled](../commonware/sim/src/wire.rs), and they lose no packets except in the table on packet loss. No run used a real network. All forms but the one with post-quantum links use Ed25519 identities and Commonware's own handshake. All forms run marshal's inline wrapper, which finishes verifying a block before the notarize vote.

Where a table does not say otherwise, links have a one-way delay of 50 ms and carry 1 Gbit/s, blocks are 100 kB, validators have two cores each, and signature work runs in whichever task requests it, not on a thread pool. The clock is simulated, and a call advances it by its [measured cost](../commonware/sim/costs.txt) on one core of a Xeon 8488C. Figures are medians over three seeds, with quartiles given in [the rows](rows).

Each cell of the BLS column holds four figures for the mean validator, in this order:

- blocks per second;
- ms from proposal to finality;
- kB sent per block;
- ms of processor time per block.

The other columns state their four figures as ratios to these. Processor time counts every task a validator runs (signatures, link encryption, hashing, an in-memory store) but not the kernel's network stack or the disk. A run is one epoch long, so BLS never reshares.

The baseline is *BLS with seed*. *BLS in turn* is threshold BLS with the seed removed and leaders taking turns. Lists carry no seed, so their leaders rotate too.

## Throughput and latency by committee size

<!-- table large -->

| Validators | BLS with seed | whole lists | announced lists |
| - | - | - | - |
| 4 | 9.49, 158, 76.7, 4.90 | 1.01, 0.982, 2.02, 0.455 | 1.01, 0.981, 1.25, 0.460 |
| 10 | 8.96, 165, 95.2, 7.12 | 1.00, 0.990, 5.96, 0.502 | 1.01, 0.974, 1.60, 0.447 |
| 25 | 7.90, 182, 109, 12.7 | 0.944, 1.08, 27.2, 0.642 | 1.03, 0.956, 2.40, 0.426 |
| 37 | 7.23, 195, 116, 16.7 | 0.872, 1.20, 54.2, 0.787 | 1.03, 0.947, 2.98, 0.426 |
| 64 | 6.08, 225, 132, 24.9 | 0.648, 1.69, 140, 1.20 | 1.04, 0.934, 4.03, 0.434 |
| 100 | 5.02, 264, 151, 36.0 | 0.417, 2.71, 297, 1.74 | 1.04, 0.922, 5.23, 0.441 |

<!-- end -->

With 1 kB blocks instead:

<!-- table small -->

| Validators | BLS with seed | whole lists | announced lists |
| - | - | - | - |
| 4 | 9.61, 156, 2.42, 4.75 | 1.02, 0.977, 33.4, 0.417 | 1.02, 0.976, 8.93, 0.414 |
| 10 | 9.40, 160, 5.77, 6.87 | 1.02, 0.980, 82.9, 0.466 | 1.03, 0.959, 10.9, 0.416 |
| 25 | 8.97, 167, 13.8, 12.4 | 0.898, 1.11, 207, 0.620 | 1.08, 0.925, 12.1, 0.411 |
| 37 | 8.72, 172, 20.1, 16.3 | 0.753, 1.33, 307, 0.774 | 1.10, 0.904, 12.4, 0.416 |
| 64 | 8.24, 182, 34.5, 24.4 | 0.479, 2.09, 533, 1.21 | 1.14, 0.867, 12.6, 0.428 |
| 100 | 7.68, 195, 53.3, 35.3 | 0.273, 3.67, 837, 1.76 | 1.19, 0.827, 12.9, 0.438 |

<!-- end -->

Announced lists are no slower than BLS because each vote is verified as it arrives, in 30 µs, so little work is outstanding when the quorum completes. That is when BLS with seed starts its work: it decodes two points per vote, interpolates two signatures and computes the pairings, 5 ms of work at 25 validators. For their part, lists spend 0.6 ms to sign a vote twice and verify it (BLS 0.3 ms), and they hash blocks more slowly. Whole lists fall behind on the uplink, where votes and blocks queue up behind them.

For comparison, the other Commonware schemes:

<!-- table classical -->

| Validators | BLS with seed | BLS in turn | BLS multisignature | Ed25519 lists |
| - | - | - | - | - |
| 4 | 9.49, 158, 76.7, 4.90 | 1.01, 0.990, 0.994, 0.694 | 1.01, 0.987, 0.992, 0.610 | 1.02, 0.974, 1.00, 0.178 |
| 10 | 8.96, 165, 95.2, 7.12 | 1.01, 0.986, 0.971, 0.661 | 1.02, 0.982, 0.980, 0.560 | 1.03, 0.967, 1.06, 0.209 |
| 25 | 7.90, 182, 109, 12.7 | 1.02, 0.975, 0.952, 0.634 | 1.03, 0.966, 0.962, 0.504 | 1.04, 0.948, 1.43, 0.240 |
| 37 | 7.23, 195, 116, 16.7 | 1.02, 0.969, 0.945, 0.627 | 1.03, 0.958, 0.946, 0.495 | 1.05, 0.938, 1.93, 0.257 |
| 64 | 6.08, 225, 132, 24.9 | 1.03, 0.959, 0.910, 0.626 | 1.04, 0.946, 0.931, 0.505 | 1.05, 0.929, 3.51, 0.289 |
| 100 | 5.02, 264, 151, 36.0 | 1.04, 0.949, 0.878, 0.621 | 1.05, 0.934, 0.912, 0.509 | 1.05, 0.927, 6.51, 0.332 |

<!-- end -->

## Five regions

Each of five regions has ten validators, and the delays between regions are the ones that [Yu et al., 2026](https://arxiv.org/abs/2606.14404) measured (their Table 5). They saw latency double in a different variant of Simplex when BLS gave way to lists of ML-DSA-65 signatures.

In these runs, whole lists add between 33 and 40% at 1 Gbit/s and nothing at 10 Gbit/s. Announced lists add nothing at 1 or 10 Gbit/s.

The ml-dsa crate, which Yu et al. used, signs and verifies [just under four times slower](../commonware/sim/costs.txt) than the code in this repository. The final row of the table below puts that crate in place of ours. Rate, finality and bytes barely move, while processor time doubles for announced lists and grows by about 40% for whole lists. Their study ran a different code base under increasing load, with erasure-coded blocks of up to 50 MB. Since the runs here model neither, the two sets of figures describe different settings, and these runs are no test of theirs. Each row label ends in a field giving the implementation, and *plain* denotes this repository's code.

<!-- table regions -->

| Validators | BLS with seed | whole lists | announced lists |
| - | - | - | - |
| 50, 1 kB, 1 Gbit/s, plain | 7.01, 222, 27.2, 20.5 | 0.722, 1.40, 418, 0.998 | 1.05, 0.942, 12.5, 0.433 |
| 50, 100 kB, 1 Gbit/s, plain | 5.45, 263, 124, 20.7 | 0.791, 1.33, 92.1, 1.00 | 1.04, 0.950, 3.52, 0.445 |
| 50, 1 kB, 10 Gbit/s, plain | 7.04, 222, 27.2, 20.5 | 1.03, 0.964, 419, 0.985 | 1.06, 0.934, 12.5, 0.426 |
| 50, 100 kB, 10 Gbit/s, plain | 6.90, 225, 124, 20.7 | 1.03, 0.969, 92.3, 0.995 | 1.06, 0.933, 3.52, 0.441 |
| 50, 100 kB, 10 Gbit/s, ml-dsa | 6.90, 225, 124, 20.7 | 1.01, 0.970, 92.4, 1.40 | 1.03, 0.944, 3.52, 0.853 |

<!-- end -->

## Links of 100 Mbit/s

Each block's whole lists need 1.5 s to send when there are 64 validators. Such a delay overruns the timeouts, and the chain comes close to stopping or stops outright. Announced lists run at 0.832 to 0.969 of BLS's rate.

<!-- table narrow -->

| Validators | BLS with seed | whole lists | announced lists |
| - | - | - | - |
| 25, 1 kB | 8.92, 168, 13.9, 12.6 | 0.332, 3.01, 206, 0.631 | 0.939, 1.04, 12.0, 0.410 |
| 25, 100 kB | 3.24, 364, 109, 12.8 | 0.715, 1.65, 27.2, 0.646 | 0.969, 1.03, 2.41, 0.430 |
| 64, 1 kB | 8.09, 185, 34.7, 25.1 | 0 blocks per second | 0.832, 1.15, 12.6, 0.442 |
| 64, 100 kB | 1.56, 704, 131, 25.3 | 0 blocks per second | 0.958, 1.04, 4.09, 0.459 |

<!-- end -->

## Congestion-window reset after idle

Linux by default reduces the congestion window of a connection that has sat idle for a retransmission timeout. After an idle period like this, a block starts with a window of ten segments and needs two or three extra round trips. This rule is modelled in the simulation. On equal links with 25 validators, the votes prevent the windows from closing, and no rate moves by more than a few per cent.

With 100 kB blocks across five regions, a view lasts long enough for the windows to close. Starting from small windows, BLS with seed delivers 1.90 blocks per second and announced lists 1.73, while whole lists keep the windows open and deliver 7.10. Starting from open windows, BLS with seed and announced lists are still producing 6.94 and 7.30 one minute after the rule takes effect. The table's last two rows give these two starting points. A host can switch the rule off. Every other table on this page assumes open windows, apart from the runs with 1 kB blocks in the packet-loss table, which apply the rule.

<!-- table windows -->

| Validators | BLS with seed | whole lists | announced lists |
| - | - | - | - |
| 25, 100 kB | 7.66, 182, 109, 12.6 | 0.973, 1.08, 27.2, 0.658 | 1.06, 0.957, 2.41, 0.450 |
| 50, 1 kB, five regions, 10 Gbit/s | 7.20, 222, 27.3, 20.5 | 1.01, 0.963, 416, 0.985 | 1.04, 0.932, 12.4, 0.426 |
| 50, 100 kB, five regions, 10 Gbit/s | 1.90, 604, 146, 19.4 | 3.75, 0.361, 78.4, 1.06 | 0.913, 0.984, 2.99, 0.468 |
| the same, from open windows | 6.94, 225, 124, 20.6 |  | 1.05, 0.934, 3.52, 0.440 |

<!-- end -->

## Packet loss

Each segment is lost independently of the others. A lost segment is retransmitted when Linux would detect the loss, and the bytes that follow it on the connection wait for the retransmission. CUBIC governs the congestion windows. Linux's idle-connection rule applies to 1 kB blocks and is disabled for 100 kB blocks, which keeps its effect on large blocks separate from the effect of loss. Runs with loss are measured over 60 s beginning 120 s into the run; runs without loss are measured over 20 s. Each cell gives blocks per second and ms to finality.

<!-- table loss -->

| Validators, block, loss | BLS with seed | whole lists | announced lists |
| - | - | - | - |
| 25, 1 kB, 0% | 8.97, 167 | 8.06, 186 | 9.64, 154 |
| 25, 1 kB, 0.1% | 8.96, 167 | 3.20, 464 | 9.49, 155 |
| 25, 1 kB, 1% | 8.11, 168 | 0.938, 1,650 | 5.69, 247 |
| 37, 1 kB, 0% | 8.72, 172 | 6.57, 228 | 9.58, 155 |
| 37, 1 kB, 0.1% | 8.69, 172 | 2.37, 619 | 9.38, 156 |
| 37, 1 kB, 1% | 7.78, 177 | 0.439, 2,236 | 5.60, 248 |
| 64, 1 kB, 0% | 8.24, 182 | 3.94, 380 | 9.40, 158 |
| 64, 1 kB, 0.1% | 8.20, 182 | 1.45, 1,042 | 9.26, 158 |
| 64, 1 kB, 1% | 7.42, 187 | 0, - | 5.58, 245 |
| 25, 100 kB, 0% | 7.90, 182 | 7.45, 196 | 8.10, 174 |
| 25, 100 kB, 0.1% | 5.39, 262 | 2.45, 557 | 4.78, 257 |
| 25, 100 kB, 1% | 0.402, 1,033 | 0.0167, - | 0.0167, - |
| 37, 100 kB, 0% | 7.23, 195 | 6.31, 234 | 7.45, 185 |
| 37, 100 kB, 0.1% | 5.07, 267 | 2.04, 635 | 4.59, 261 |
| 37, 100 kB, 1% | 0.317, 1,021 | 0, - | 0, - |

<!-- end -->

## A validator that starts late

No validator prunes blocks. One validator starts 60 s later than the rest. A cell here holds four figures:

- the height of the chain when the late validator starts;
- seconds before it has the newest block;
- total MB read;
- MB of earlier blocks and their certificates.

<!-- table late -->

| Validators, block | BLS with seed | announced lists |
| - | - | - |
| 25, 1 kB | 524, 5.84, 1.06, 0.698 | 566, 6.17, 40.8, 31.2 |
| 37, 1 kB | 516, 5.63, 1.40, 0.682 | 566, 6.44, 66.5, 45.9 |
| 64, 1 kB | 489, 5.37, 1.67, 0.649 | 559, 6.25, 115, 77.0 |
| 25, 100 kB | 465, 5.49, 51.9, 49.6 | 480, 5.53, 90.7, 77.6 |
| 37, 100 kB | 430, 5.10, 51.8, 48.4 | 444, 5.28, 101, 83.4 |
| 64, 100 kB | 363, 4.66, 42.4, 39.4 | 378, 4.59, 112, 92.8 |

<!-- end -->

## Faults

Three figures appear in each cell:

- blocks per second;
- the longest period in which no block becomes final, in seconds;
- kB that an honest validator sends per block.

The runs give f validators one of four faults:

- **Never start.** Validators that never start cost little: a leader from which nothing has been heard, ever or in the last 5 s, is skipped with no wait.
- **Stop.** They stop at the start of the measured span.
- **Never propose.** They still vote, so views with one of them as leader end in a 1 s timeout. In these runs the measured span is a multiple of N - f blocks long, which is an integral number of rotations when leaders rotate.
- **Withhold.** They show proposals to f + 1 honest validators and their votes to one, leaving the list with just one honest validator. When a withholding validator leads a view, the others wait out the relay's hold time plus one round trip.

For the stop, never-propose and withhold faults, the faulty validators are consecutive in the leader order.

An outsider is added in the final three rows. Holding no key, it floods each new view's leader 50 ms after finding out who that leader is. If the leader order is public, its targets include the next leader.

Under the flood, no block becomes final when leaders rotate, whether on BLS or on lists (the list forms always rotate leaders in these runs). If leaders are drawn, a view is lost only when the draw repeats a leader. A draw protects a leader only if the leader's block has been sent by the time the flood arrives. None of the forms survives at 64 validators: there, sending the copies of a 100 kB block takes slightly more than 50 ms.

<!-- table faults -->

| Fault, validators | BLS with seed | BLS in turn | whole lists | announced lists |
| - | - | - | - | - |
| f never start, spread, 25 | 6.70, 0.463, 105 | 6.90, 0.176, 99.8 |  | 7.05, 0.172, 229 |
| f never start, spread, 37 | 6.45, 0.309, 112 | 6.50, 0.185, 106 |  | 6.65, 0.180, 301 |
| f never start, spread, 64 | 5.45, 0.463, 125 | 5.75, 0.205, 114 |  | 5.95, 0.197, 460 |
| f never start, in a row, 25 | 6.80, 0.350, 104 | 6.95, 0.553, 101 |  | 7.10, 0.539, 228 |
| f never start, in a row, 37 | 6.50, 0.310, 112 | 6.60, 0.788, 106 |  | 6.75, 0.760, 298 |
| f never start, in a row, 64 | 5.25, 0.463, 125 | 6.15, 1.34, 114 |  | 6.15, 1.26, 445 |
| f stop, 25 | 5.70, 2.24, 155 | 5.50, 5.56, 151 | 5.27, 4.60, 3,657 | 5.53, 5.54, 347 |
| f stop, 37 | 5.07, 3.31, 167 | 5.10, 5.79, 157 | 4.43, 4.99, 7,770 | 5.07, 5.77, 459 |
| f stop, 64 | 4.27, 1.29, 188 | 4.37, 5.84, 170 | 2.83, 5.70, 23,039 | 4.37, 5.80, 702 |
| f never propose, 25 | 1.81, 3.29, 157 | 1.61, 8.55, 151 | 1.59, 8.55, 3,679 | 1.62, 8.53, 345 |
| f never propose, 37 | 1.57, 4.37, 167 | 1.56, 12.8, 158 | 1.51, 12.8, 7,834 | 1.57, 12.8, 451 |
| f never propose, 64 | 1.22, 5.47, 190 | 1.48, 22.3, 172 | 1.30, 22.3, 22,987 | 1.49, 22.2, 686 |
| f withhold, 25 | 6.63, 0.286, 136 | 8.00, 0.170, 133 | 7.27, 0.189, 2,974 | 6.23, 0.297, 287 |
| f withhold, 37 | 6.10, 0.299, 145 | 7.47, 0.178, 139 | 5.97, 0.210, 6,305 | 5.73, 0.313, 357 |
| f withhold, 64 | 5.37, 0.328, 153 | 6.43, 0.195, 149 | 3.50, 0.334, 18,431 | 4.83, 0.359, 530 |
| outsider floods leaders, 25 | 6.22, 2.24, 112 | 0, 60.0, - |  | 0, 60.0, - |
| outsider floods leaders, 37 | 6.33, 1.20, 118 | 0, 60.0, - |  | 0, 60.0, - |
| outsider floods leaders, 64 | 0, 60.0, - | 0, 60.0, - |  | 0, 60.0, - |

<!-- end -->

## Freshet

A finalization in [Freshet](../ideas/chain/freshet.md) is one signature of 3,357 bytes. The clock in these runs is the timed one, under which a poll of a task is charged the time it took. The four figures in a cell are blocks per second, ms to finality, kB sent per block and ms of processor time per block. Lists and Freshet run on the relay.

The key in these runs is dealt. Before each run an ideal dealer built Freshet's tables, sized at 400 views for up to 37 validators, 256 for up to 64 and 4N for larger committees. At 100 validators the 400 views are spread over two keys. The last column is how much a member sends per view to [prepare a session](designs/freshet.md) with its peers.

<!-- table locked -->

| Validators | BLS with seed | announced lists | Freshet | Freshet, f lie | preparation, kB |
| - | - | - | - | - | - |
| 4 | 9.47, 158, 76.9, 5.21 | 9.59, 155, 95.9, 2.52 | 9.62, 155, 93.2, 2.07 |  | 4.38 |
| 10 | 8.94, 165, 95.4, 7.31 | 9.08, 161, 153, 3.32 | 9.11, 161, 140, 2.89 |  | 6.54 |
| 25 | 7.88, 183, 109, 12.7 | 8.09, 175, 262, 5.59 | 8.11, 174, 225, 4.86 | 8.00, 177, 225, 6.59 | 9.38 |
| 37 | 7.21, 196, 116, 16.9 | 7.43, 186, 345, 7.87 | 7.44, 185, 308, 7.14 | 7.32, 189, 307, 10.8 | 13.5 |
| 64 | 6.06, 226, 131, 26.1 | 6.28, 211, 535, 13.1 | 6.21, 213, 529, 12.4 |  | 26.4 |
| 100 | 5.01, 265, 151, 36.9 | 5.20, 246, 786, 19.3 | 5.07, 249, 916, 18.8 |  | 44.0 |
| 50, five regions | 5.44, 264, 124, 21.1 | 5.65, 251, 437, 10.2 | 5.63, 252, 407, 9.48 |  | - |
| 25, f never start, spread | 6.70, 177, 105, 14.9 | 7.00, 170, 230, 5.66 | 7.05, 169, 205, 5.06 |  | 9.38 |
| 37, f never start, spread | 6.45, 188, 111, 19.3 | 6.65, 178, 299, 7.98 | 6.65, 177, 274, 7.31 |  | 13.5 |
| 25, f never start, in a row | 6.80, 177, 104, 14.7 | 7.05, 170, 229, 5.62 | 7.10, 169, 204, 5.04 |  | 9.38 |
| 37, f never start, in a row | 6.45, 188, 112, 19.3 | 6.70, 178, 298, 7.93 | 6.70, 177, 274, 7.26 |  | 13.5 |
| 25, f withhold | 6.75, 183, 138, 11.1 | 6.15, 176, 284, 5.25 | 6.15, 175, 254, 4.56 |  | 9.38 |
| 37, f withhold | 6.15, 197, 139, 14.1 | 5.85, 187, 362, 7.41 | 5.85, 186, 333, 6.65 |  | 13.5 |

<!-- end -->

A Freshet finalize vote carries one signature fewer, but both votes pick up a row and tags that get bigger as the committee does. Once the preparation is taken into account, the saving vanishes between 37 and 64 validators. In the runs the dealer replaces the preparation. The bytes of the preparation are [the rows bytes-offline with direct parcels](designs/freshet.md), from sessions of 1,024 views up to 37 validators and of 512 views above. It takes 0.8 to 3.0 ms of a member's processor time per view ([cpu-party-offline](designs/freshet.md)), timed on sessions of the same lengths up to 64 validators; the higher figure is for 100 validators, on sessions of 256 views. At 25 validators, its coordinator sends 24 kB more per view.

## Core count and ML-DSA implementation

The same four figures are shown here as ratios to BLS with seed in the same row. From row to row a validator has one, two or four cores, or the code of this repository is replaced with the ml-dsa crate.

<!-- table machines -->

| Validators | BLS with seed | whole lists | announced lists |
| - | - | - | - |
| 25, 1 core | 7.88, 182, 109, 12.7 | 0.945, 1.07, 27.2, 0.637 | 1.02, 0.958, 2.39, 0.417 |
| 25, 2 cores | 7.90, 182, 109, 12.7 | 0.944, 1.08, 27.2, 0.642 | 1.03, 0.956, 2.40, 0.426 |
| 25, 4 cores | 7.91, 182, 109, 12.6 | 0.943, 1.08, 27.2, 0.643 | 1.02, 0.958, 2.41, 0.426 |
| 64, 1 core | 6.06, 225, 131, 24.9 | 0.642, 1.71, 141, 1.19 | 1.04, 0.936, 4.07, 0.412 |
| 64, 2 cores | 6.08, 225, 132, 24.9 | 0.648, 1.69, 140, 1.20 | 1.04, 0.934, 4.03, 0.434 |
| 64, 4 cores | 6.10, 224, 132, 24.8 | 0.647, 1.69, 140, 1.20 | 1.04, 0.936, 4.06, 0.437 |
| 25, crate ml-dsa | 7.90, 182, 109, 12.7 |  | 0.999, 0.974, 2.41, 0.878 |
| 64, crate ml-dsa | 6.08, 225, 132, 24.9 |  | 1.01, 0.963, 4.03, 0.820 |
| 100, crate ml-dsa | 5.02, 264, 151, 36.0 |  | 1.01, 0.961, 5.18, 0.811 |

<!-- end -->

## Accuracy of the simulated clocks

Under the table clock a call costs a fixed amount, while under the timed clock a poll of a task costs the time that poll took. On the real clock, each validator ran on a tokio runtime with two processors of its own, which in runs of 10 validators or more were the hardware threads of one core.

The simulated clocks match the rates of the real one. For 25 and 37 validators, the ratios of rate and finality differ from the table's by 0.02 or less, and the table overestimates the rates, by 2% in the worst case.

Processor time is matched less closely. On two cores the table fails to capture between 15 and 39% of it, and the gap is wider for lists than for BLS. At 25 and 37 validators, announced lists therefore use 0.53 of the processor time of BLS on the real clock, while the table puts the share at 0.426.

Runs from the same seed on two machines agreed to five digits. Each cell lists its four figures in absolute terms, and none is a ratio.

<!-- table clocks -->

| Validators, clock | BLS with seed | whole lists | announced lists | post-quantum links |
| - | - | - | - | - |
| 4, table | 9.49, 158, 76.7, 4.90 | 9.60, 155, 155, 2.24 | 9.60, 155, 95.8, 2.25 |  |
| 4, timed | 9.48, 158, 76.9, 5.14 | 9.59, 155, 155, 2.39 | 9.58, 155, 95.8, 2.38 | 9.59, 155, 96.0, 2.41 |
| 4, real | 9.43, 158, 76.4, 6.14 | 9.53, 156, 155, 3.60 | 9.53, 156, 95.6, 3.43 | 9.52, 156, 95.7, 3.47 |
| 10, table | 8.96, 165, 95.2, 7.12 | 9.00, 163, 568, 3.57 | 9.10, 160, 152, 3.18 |  |
| 10, timed | 8.94, 165, 95.4, 7.23 | 8.99, 163, 566, 3.61 | 9.08, 161, 153, 3.25 | 9.08, 161, 153, 3.22 |
| 10, real | 8.92, 166, 95.1, 8.52 | 8.96, 164, 571, 5.58 | 9.00, 162, 152, 4.99 | 9.00, 162, 152, 4.76 |
| 25, table | 7.90, 182, 109, 12.7 | 7.45, 196, 2,959, 8.12 | 8.10, 174, 262, 5.40 |  |
| 25, timed | 7.88, 183, 109, 12.9 | 7.44, 196, 2,963, 9.29 | 8.09, 175, 262, 5.75 | 8.08, 175, 262, 5.70 |
| 25, real | 7.82, 183, 109, 14.9 | 7.45, 196, 2,960, 12.2 | 8.01, 176, 263, 7.84 | 8.01, 176, 263, 7.46 |
| 37, table | 7.23, 195, 116, 16.7 | 6.31, 234, 6,294, 13.1 | 7.45, 185, 346, 7.11 |  |
| 37, timed | 7.21, 196, 116, 16.9 | 6.30, 236, 6,303, 15.9 | 7.43, 186, 346, 7.94 | 7.43, 186, 348, 7.86 |
| 37, real | 7.10, 198, 117, 19.6 | 6.30, 235, 6,296, 21.4 | 7.30, 188, 346, 10.4 | 7.31, 188, 346, 10.3 |
| 25, one core, table | 7.88, 182, 109, 12.7 | 7.44, 196, 2,963, 8.10 | 8.06, 175, 261, 5.30 |  |
| 25, one core, timed | 7.85, 183, 108, 13.0 | 7.43, 197, 2,967, 9.56 | 8.02, 176, 261, 5.83 |  |
| 25, one core, real | 7.86, 183, 109, 12.8 | 7.42, 196, 2,972, 9.07 | 8.03, 175, 261, 5.54 |  |

<!-- end -->

Control runs added time to the signing of each vote. The cells show block rate and time to finality divided by those of the same form with no time added.

<!-- table control -->

| Validators, clock, time added | BLS with seed | announced lists |
| - | - | - |
| 25, table, 2 ms | 0.970, 1.020 | 0.969, 1.023 |
| 25, table, 5 ms | 0.928, 1.053 | 0.925, 1.057 |
| 64, table, 2 ms | 0.977, 1.017 | 0.976, 1.019 |
| 64, table, 5 ms | 0.944, 1.043 | 0.941, 1.048 |
| 25, real, 5 ms | 0.922, 1.052 | 0.898, 1.083 |

<!-- end -->
