# Search for instruction orders

The assembly generators take some of their choices as data. This tool searches for them by timing on the host processor and compares the results with the choices stored in our Rust crate. Routine names are explained on [the page of terms](../../writeup/names.md#routines-and-variants). Names in capitals are constants of the generators. The method is modelled on [CryptOpt](https://arxiv.org/abs/2211.10665); [note 000002, chapter 12](../../../000002-fast-p521-p384/writeup/12-search-measure.md#searching-for-instruction-schedules) lays it out with its pitfalls.

| Generator | What is searched |
|---|---|
| [gen_frodo_aarch64.py](../../code/src/frodo/asm/gen_frodo_aarch64.py) | [schedule_aarch64.txt](../../code/src/frodo/asm/schedule_aarch64.txt): the order of each inner block, where a tile loads its pointer into the table again (`loans`), and the padding before a loop. [sha3_rounds_aarch64.txt](../../code/src/frodo/asm/sha3_rounds_aarch64.txt): which steps of the vector rounds of `squeeze3` use SHA-3 instructions, their order and their registers |
| [gen_frodo_x86_64.py](../../code/src/frodo/asm/gen_frodo_x86_64.py) | `ROWS_ORDER` (timed with `shake_rows8`, and used by `shake_rows4_vl` too); for `sponge2`, `PAIR_ORDER`, and `PAIR_CHI` for the operand that each χ instruction overwrites |
| [gen_sha3_keccak_x86_64.py](../../code/src/keccak/asm/gen_sha3_keccak_x86_64.py) | `PAIR_ORDER` for `sha3_keccak_f1600_x2_avx2`, and for the scalar routine `ROWS`, `KEPT`, `FIRST_D`, `CHI`, `MIDDLE`: the order of the rows and of the steps of θ and χ, and which lanes stay in registers |

```
./run.sh 1800 > raw/CPU.txt               # all routines that the processor can execute, or those named, in parallel
./search.py --seconds 600 OUT sponge2     # one routine
./search.py --refine OUT sponge2          # goes on from what OUT holds; with --seconds 0, only times it
./search.py --with FOLDER OUT sponge2     # on one machine, and with --second on another that shares the empty FOLDER
./prove.py OUT                            # the Lean proofs for the code in OUT, after a build of lean/
./search.py --check                       # the crate's orders keep the dependences and, laid out by the tool, give its bytes
```

`OUT` is a copy of both of the crate's `asm` folders, with the search results standing in for the files and constants listed above. The tool runs on Linux and needs Python 3.11, a C compiler, and the binutils and LLVM programs named in [REQUIREMENTS.md](../../REQUIREMENTS.md). The final two commands need an x86-64 host.

## Method

[search.py](search.py) starts from a routine in the instruction order its generator writes and works out which pairs of instructions depend on each other. On x86-64 the registers are fixed, and the search begins from this order. For aarch64, once the order is known, a rule in the generator assigns registers to the intermediate words of a Keccak round. The tool distributes the instruction kinds (general, AES, multiplication, other vector) evenly across a block and places every load just ahead of its first use. It then anneals the order without measuring time until the rule can give every word a register. This stage is allowed ten minutes for each order. For `squeeze3` the tool applies the rule to the vector registers too. The code at this point is the *start*.

Next, [anneal.c](anneal.c) performs simulated annealing with time as the cost. A move shifts one to five instructions by at most 32 positions, as far as the dependences permit. On aarch64 a move may instead alter the padding ahead of a loop, or, in `squeeze3`, exchange a SHA-3 instruction with the two or three plain instructions equivalent to it. Any move that leaves some word with no register is discarded. Old and new code alternate on calls lasting a few microseconds. The decision rests on the ratio of their times, which cancels out changes in the clock. After every thousand timed moves, the code is compared with the best version so far and replaces it only if it also wins over millisecond-long runs. The four rounds of a Keccak loop on aarch64 begin with a shared order and later receive one order apiece.

The other choices (`loans`, `PAIR_CHI` and the scalar routine's) modify a routine's text. An outer loop anneals them, regenerating the routine and transferring the order to it.

The option `--with` makes two processors minimize the mean of their relative times. The first processor spends a third of the time searching alone. After that the two alternate. One lists chains of moves that cost it under 0.4%, and the other times these chains and keeps the best. The choices of the outer loop stay as the first processor left them.

Finally, the generator in `OUT` emits the assembly. The emitted bytes must match those that were timed, and on random memory the assembly's output must agree with that of the crate's routine.

## Results

A log line in [raw/](raw/) contains the cycle count for one call to the crate's routine, together with the start's and the result's times, both measured against it. Lines beginning with `whole` come from [run.sh](run.sh) and time the [bench/kernels](../../bench/kernels/README.md) operations, reporting the crate's time in thousands of cycles and the result's time as a ratio to it. The table lists these ratios for each processor where the crate selects the routine, after one search per routine lasting 1800 seconds on Graviton 4, 3 and 2 (Neoverse V2, V1 and N1) and 600 seconds elsewhere. Ratios below 1 indicate that the result is faster than the crate.

| Routine | Processors | A search on each | One search on both |
|---|---|---|---|
| `sa_mla`, `as_mla` | Graviton 4 / 3 | 0.993–1.010 / 1.018–1.044 | 1.012–1.033 / 1.008–1.051 |
| `rows_as_mla`, `rows_sa_mla` | Graviton 4 / 3 | 0.993–1.000 / 0.997–1.001 | 0.993–1.001 / 1.000–1.001 |
| `squeeze3` | Graviton 4 / 3 | 0.974 / 0.975 | 0.947 / 1.014 |
| scalar Keccak | Graviton 4 / 3 | 1.006 / 0.995 | 0.996 / 1.009 |
| scalar Keccak, `squeeze4` | Graviton 2 | 0.995, 1.001 |  |
| `sa_dot`, `as_dot`, `rows_as_dot` | Graviton 2 | 1.000–1.004 |  |
| `rows_sa_dot` | Graviton 2 | 0.950 ([limits](#limits)) |  |
| `squeeze2`, Keccak with SHA-3 instructions | [Neoverse N3](raw/other-arm.txt) | 1.001, 1.003 |  |
| `shake_rows8` | Granite Rapids / Zen 5 | 0.995 / 0.984 | 0.996 / 0.976 |
| `sponge2` | Granite Rapids / Zen 5 | 0.962–0.971 / 0.982–0.984 | 0.975–0.986 / 0.999–1.002 |
| scalar Keccak, Keccak on two states | Zen 3 | 1.001, 0.981 |  |

The starts run as much as 25% longer than the crate's code on these processors. The start of `squeeze3`, which uses a SHA-3 instruction wherever one exists, runs roughly 90% longer.

The crate has a single order for every processor that selects a routine; an order found on one processor can cost up to 12% on another. The file [across.txt](raw/across.txt) records `--refine --seconds 0` run on the results of another machine. In [across-x86-64.txt](raw/across-x86-64.txt), the results of four searches are timed as in `run.sh`, nine runs apiece, on nine x86-64 cores. Every order found for `shake_rows8` or `sponge2` trails the crate's by 0.6 to 8% on at least one core that selects the routine. For Keccak on two states, Zen 3's order is 2.6% slower on Zen 2, while the other three differ from the crate's by at most 0.5% on Zen 2 and Zen 3.

For the result of a search, [prove.py](prove.py) regenerates the bytes, their hashes and the programs, and builds the proofs. `check.sh full` runs this on the starts and after a two-second search on the x86-64 host, which covers the x86-64 routines. The result of a search on aarch64 has to be copied to such a host. Orders, padding and `loans` appear nowhere in the proofs. Three proofs name the registers between rounds (`squeeze3`, the scalar x86-64 routine) or lengths (`sponge2`), and the script replaces these.

## Limits

Being random and guided by measured times, the search yields a different order on each run. In the vector rounds it writes for `squeeze3`, the lanes return to their registers after every round, and in the crate's rounds after four. Under `--refine`, the search does not alter which instructions and registers the rounds in `OUT` use.

A gain on the short calls need not show up in `whole`. On Granite Rapids, for instance, `sha3_keccak_f1600_x2_avx2` gains 14% on them and nothing in `whole`. A gain in `whole` need not carry over to the crate's operations either. The search and `whole` call `rows_sa_dot` on 16 rows at a time, while the crate on Graviton 2 calls it on 24. There the order found is [0.8% slower](raw/graviton2-rows.txt) than the crate's, and it speeds up no SHAKE operation. `rows_sa_mla` is also timed on 16 rows, where the crate on Graviton 4 and 3 passes 12.
