# chain-sim

This crate simulates N validators that each run Commonware's published network stack, block broadcast, marshal and Simplex with no patches applied. The numbers of the first five channels, the default timers, the settings for fetching, retention and repair and, for the most part, the order in which the actors start are those of Commonware's set-up for resharing. The sockets, the store and, on the simulated clocks, the processor cores are modelled. Dealers generate Freshet's sessions, the tables of prepared lists and the BLS shares before a run starts. The simulator compares threshold BLS with lists of ML-DSA votes and their variants as the certificates of a chain, the application that motivates threshold ML-DSA here. The [specification](../../specs/commonware-interface.md) sets out the interface; results are reported in [benchmarks/commonware.md](../../benchmarks/commonware.md).

## Model

- *Links.* For a validator, uplink and downlink have equal rates. The uplink visits its connections round-robin, three segments on each visit. Delays fluctuate by 2%. By default no packet is lost and congestion windows are open. A lost segment is retransmitted when three later segments are acknowledged, when one later segment is acknowledged after 1.25 round trips, or after a round trip and 200 ms, and the bytes following it wait for its arrival. Windows are governed by CUBIC, and a receiver delays its acknowledgement of a lone segment by up to 40 ms. If segments are lost, an open window shows the repair and nothing else, and for long messages it outruns any TCP. A channel accepts 128 messages per second from each peer, in bursts of 16, or of 128 for the side signer. Aside from pq-identity, the forms use Ed25519 identities and Commonware's handshake.
- *Cores.* Validators get two cores unless configured otherwise. Signature work is done in whichever task requests it, with no thread pool, the way Commonware's examples do it.
- *Store.* The store is in memory and unthrottled. Syncs are instantaneous by default.
- *Application.* Leaders propose without delay. Payloads are never executed and never gossiped early. The forms all use marshal's inline wrapper, under which a validator checks the parent and the payload before voting to notarize; [chain-scheme](../scheme) and [chain-locked](../locked) assume this. Both freshet forms lock all blocks and retire no sessions. The ML-DSA forms hash blocks with cSHAKE256 to 48 bytes, and the rest use SHA-256.
- *Timers.* A validator gives a proposal 1 s and a certified block 2 s. It skips a leader right away if 5 s have passed without anything from that leader, or if nothing from it has ever arrived.

## Clocks

A run keeps time by one of three clocks.

| Clock | How time advances | Use |
|-|-|-|
| table | The deterministic runtime. Each call is charged the cost given for it in costs.txt. | A run is reproducible from its seed. 100 validators take one thread, 2 to 10 GB (1.8 to 3.3 for the forms on BLS and Ed25519, 7.8 to 9.9 for those on ML-DSA) and a few minutes. |
| timed | The same runtime. Each poll of a task is charged the processor time it took. | Checks the table clock, and serves code that has no line in costs.txt. |
| real | One tokio runtime per validator, and a thread that moves the links. | Checks both other clocks. It needs a free processor for each core of each validator, plus one more whole core. |

On the simulated clocks, starting a task, waking another and ending a task all happen no earlier than the work that precedes them allows; when that work exceeds 20 µs, a message goes out after it. A task waiting on its own work to complete releases its core and returns to the head of the queue, and a task already queued may run before it.

The table clock charges for some work with a known result but does not perform it. Links carry no encryption. A quorum of BLS votes is not rechecked when its signers are known to have produced them. A threshold certificate is formed once, and an ML-DSA signature is produced once and verified once on behalf of all validators. The timed and real clocks do all of the work. The table's costs are measured with a validator's vote counted in the quorum of any certificate that validator forms.

## Running

Run from the parent folder:

```
cargo run --release -p chain-sim -- n=25 | python3 sim/view.py
cargo run --release -p chain-sim -- n=10 cores=1 clock=real,timed form=threshold-bls-seed,list-certificate+
cargo test -p chain-sim
cargo bench -p chain-sim --bench rows -- group=table 17-of-25
```

Arguments are written name=value. The names in the table below, as far down as library, accept a comma-separated list of values, which gives one cell per value. The groups in the bench are costs, table, stress, loss, late, timed, locked, real and single, and METER_THREADS puts a cap on its threads.

| Name | Values (default first) |
|-|-|
| form | all, threshold-bls-seed, bls-threshold, bls-aggregate, ed25519-list, list-certificate, prepared-lists, and, on the timed and real clocks only, side-signer, side-signer-spread, rooted-side-signer, range-keys-beside, pq-identity, freshet, freshet-liars. A plus after a name runs that form on the relay. |
| n, block | 4 validators; 100000 bytes of payload |
| regions, mbit | 1 or 5; 1000 Mbit/s |
| window, idle, loss | open, kept (a window that starts at ten segments and shrinks at a loss), linux (the same, and it also shrinks after a timeout with nothing sent); the second of the run from which windows under linux shrink when idle, 0; segments lost in a million, 0 |
| fault | calm, silent-spread, silent-row, too-many-silent (they never start), stop (when the window opens), mute (they vote and never propose; the span then starts at a block and ends with a whole turn), one-holder (from 7 validators), flood, late (the last validator starts when the span opens, on an empty store, and all keep all blocks) |
| cores, slow | 2; ms added to the signing of each Simplex vote, as a control (the side signers are not slowed) |
| clock, library | table, timed, real; plain, ml-dsa |
| delay, sync, grace, hold, ask | 50 ms one way in one region; ms for one sync of the store; the relay's times in ms |
| warm, seconds, repeats, seed | 3 s, 10 s, 1, 1 (repeats=0 prints the cost table as rows) |
| costs, threads | the cost table (a new file is measured on this machine); runs side by side |

`python3 sim/tables.py costs` writes costs.txt from the rows of the group costs; `page` fills in the tables on the results page. `python3 memory.py sim` measures the [memory used by the largest runs](runs/memory.txt). `cargo run --release -p chain-sim --example check_cost` prints the time each library spends checking a signature.

## Output

Rows show the median over the repeats with its quartiles, and runs counts the final blocks. For a row whose name ends in -p90, the value is the 90th percentile of the pooled lags, low is their median and high their maximum. Validators that a fault has corrupted are excluded. The liars of freshet-liars are included. In rooted-side-signer the signers are launched when the span opens, so validators that stop take no part, and each starts from at most n final blocks, counted from the newest block of the validator furthest behind. The measured span is span-ms long. It runs longer while a card of rooted-side-signer waits for the root, up to three times span-ms, and if some leaders never propose it can be longer by up to another two times span-ms.

| Row | Meaning |
|-|-|
| block-rate, longest-gap | final blocks per second, and the longest time with none (in calm runs only from 1 s), at the median validator |
| finality, finality-p99 | from the proposal to the application, over all validators and blocks |
| empty-views | views of the measured span that ended with no block, at the first validator |
| chain-bytes-block | message bytes that the mean validator sends per block, counted once for each running recipient; a suffix names one channel |
| chain-wire-block | the same with framing and tags, as written to connections |
| chain-cpu-block | processor time of the mean validator per block |
| chain-rate, -latency, -bytes, -cpu | these four divided by their values for threshold-bls-seed on the same seed |
| service-lag | from finality at the median validator until the first validator holds a result that serves the block, pooled over repeats; suffixes give the figure at the median validator and the 90th percentile |
| service-share, service-unserved | the share of final blocks with a result of their own; blocks that no result served within 5 s after the span, whose lag counts up to that time (a mean over the repeats, with the least and the greatest); a suffix gives the same count at the median validator |
| span, rooted-cards | for rooted-side-signer: the length of the span, which exceeds span-ms if a card was still waiting; the cards under the root's signature that the validators took in it, summed over validators (N times N in a calm run that replaces no key) |
| join-time, join-blocks, join-bytes, join-bytes-backfill | for the late validator: the time until it holds the newest block that all others hold, the height of the chain at its start, and the bytes of messages that it has read, in all and of past blocks; cells with this fault give no rows on bytes sent |
| dropped-sends | messages that missed a running peer, for instance through the rate limit, after their sender had moved on (shown only if there are any) |
| link-lateness, pinned | on the real clock: the mean delay of the thread that moves the links, and whether each validator was pinned to processors on cores that no other validator used (these can be both threads of one core) |
| cost-* | the lines of costs.txt, in ms per call or per million bytes |

## Source layout

| Part | File |
|-|-|
| when bytes arrive | wire.rs |
| sockets, alarms, floods and partitions | fabric.rs |
| cores and charges | cpu.rs, charged.rs, lattice.rs, table.rs |
| one validator, and a service beside it | node.rs, block.rs, side.rs |
| forms and attackers | forms.rs, outsider.rs |
| runs, counts and rows | run.rs, probe.rs, report.rs |

Tests in other crates may use these parts. The file tests/runs.rs ends with a test that walks through a partition and a restart.

## Testing

This crate is a measuring instrument, and no part of it is proved. The tests compare the link model with Commonware's simulated network and with TCP as the Linux kernel implements it: tcp.py (run as root, with tcp.c) times views of messages across 75 connections on a link that delays and drops packets, and writes tcp.txt; on the 27 lines using CUBIC, the model's mean view is 0.91 to 1.10 times Linux's. They also reproduce a run from its seed, check that rows agree with message sizes, and run controls next to the main claims. Any of these makes a benchmark run fail: the validators split onto more than one chain; an honest validator blocks a peer; a late validator is still behind when the span ends; a span with final blocks ends before the side signer's root has signed a card (in a calm run, each card); or, where some leaders never propose, the wait for the first block or for the last turn hits its limit.

## Limitations

- Each loss is independent, and only data is lost. There is no pacing in the model, nor any early exit from slow start, gradual reduction of the window or back-off after a timeout.
- In setups where windows shrink when idle, a large block may be sent in a fast state or a slow one, and runs start out with small windows.
- tcp.txt was recorded under a kernel running at 250 Hz.
- Bytes held up by a full downlink do not slow their senders.
- On two cores the table clock undercounts processor time by 15 to 39%, and by more for lists than for BLS. The gap appears on the results page.
- A check's time depends on the build as well as on the library; [timed-changes](../../code/prototypes/timed-changes) measures the spread with its task builds.
- Faulty validators keep silent, withhold messages or, in freshet-liars, send false rows and shares. Double signing and forgery do not occur here, and are left to the relay's tests.
- When a flood ends, the flooded validator immediately reads everything queued for it.
- The figures from the form range-keys-beside are rough, because it runs on dedicated threads, and none of the stored rows come from it.
- The lags of rooted-side-signer count a block as served once its signature passes under a vouched card. They do not wait for the root's signature on that card, and they include the wait for the first keys.
- Where some leaders never propose, a span covers a multiple of N - f blocks. Such a multiple is a whole number of turns of the leader order only if the leaders take their turns in order and every honest leader produces a block. The span allows at most twice span-ms for its first block and, after any wait for cards, the same allowance again for the end of its last turn. If a cell's waits hit their limit, the cell fails and needs a longer span. With such leaders, a chain that produces no block fails at every span length and yields no rows.
- Every run has just one epoch, so the figures do not capture resharing or committee changes.
- Only on Linux does the real clock pin threads and measure processor time; on other systems it omits the row for that time. With too few cores, two validators may be pinned to hardware threads of the same core, and pinned is then 0.

## See also

[Page](../../ideas/chain/commonware.md), [specification](../../specs/commonware-interface.md), [rows of bls-aggregate](../../benchmarks/designs/bls-aggregate.md), [rows of bls-threshold](../../benchmarks/designs/bls-threshold.md), [rows of commonware](../../benchmarks/designs/commonware.md), [rows of ed25519-list](../../benchmarks/designs/ed25519-list.md), [rows of list-certificate](../../benchmarks/designs/list-certificate.md), [rows of mldsa](../../benchmarks/designs/mldsa.md), [rows of threshold-bls-seed](../../benchmarks/designs/threshold-bls-seed.md), [rows of freshet](../../benchmarks/designs/freshet.md).
