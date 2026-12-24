# Benchmarks

This directory contains the benchmark program of [this note](../README.md) on fast P-384 and P-521. The program times complete calls on both curves, in other libraries and in our [C, Rust and Go implementations](../code/small/README.md). The directory also holds the program's result files and most of the programs behind the note's measurements of processors (a few belong to [the figures](../figures/src/experiments/)). [RESULTS.md](RESULTS.md) tabulates the timings, and [appendix E](../writeup/E-results.md) discusses them. Below are the method and the commands.

The benchmark program times the P-384 and P-521 operations of several libraries on shared machines. It loads the libraries into one process and interleaves their calls, so that changes in the state of the machine affect all of them equally. Two short loops of known cost run between calls: the *clock probe* measures the core's frequency, and the *window probe* detects whether the core is being shared with another hardware thread. Calls are timed back to back (*warm*), after their code and tables have been evicted from the caches (*cold*), and separated by pauses or by other work, as on a server. The method works without performance counters and is not tied to this note's code. A library is added by [writing an adapter](#running-it), a small shared object through which the benchmark program calls it. The benchmark program runs on Linux, on x86-64 or aarch64.

The figures are subject to the following limits.

- A difference of less than 1% between short calls is not significant, and long calls, from which interrupts and the hypervisor take time, are accurate to a few percent ([stolen time](#stolen-time)).
- Short warm and cold calls, and all calls timed by [`beside.sh`](#running-it) except for server costs, are reported by their lower quartile. The lower quartile excludes rare costs such as reseeding and garbage collection.
- On cores that have two hardware threads, a call counts only while the sibling thread is idle, unless the probe is switched off for that run ([shared cores](#shared-cores)).
- The [server cost](#server-cost), the time that a call adds to a loop of other work run between calls, becomes noisier the longer that work lasts.

| topic | where |
|---|---|
| the results and the machines | [SUMMARY.md](results/SUMMARY.md), then [RESULTS.md](RESULTS.md) |
| how a call is timed | [Method](#method) |
| what happens between two calls | [Scenarios](#scenarios) |
| commands and files | [Running it](#running-it), [Files](#files) |
| the libraries, and which of their functions are timed | [VERSIONS.md](VERSIONS.md) |
| ablations, clock measurements, timing tests | [Other measurements](#other-measurements) |

## Other measurements

| directory | what it measures |
|---|---|
| [ablations](ablations/README.md) | experiments and test kernels that differ in one choice, showing what each formula, layout and lane assignment (what the vector lanes hold) contributes |
| [tuning](tuning/README.md) | the running time added or saved by single measures in the C implementation, such as prefetches and fences ([results](results/tuning/README.md)) |
| [clock](clock/README.md) | frequency levels, how wide units warm up, wide instructions on a mispredicted path, and the C implementation's calls against the pause between them |
| [uarch](uarch/README.md) | reloads, MXCSR, rates and latencies of instructions on x86-64 and Arm cores, and the probes of the benchmark program |
| [ct](ct/README.md) | the timing test based on dudect, the taint check, which follows secrets into branches and addresses under valgrind, and the single-stepping tool that does so for x86-64 code valgrind does not run |
| [differential](differential/README.md) | the results of all calls compared with those of AWS-LC on inputs near the edges, and what planted faults show about that test |
| [mutants](mutants/README.md) | the changes to single instructions and constants of the [routines](../code/small/MACHINE.md#routines) that their test misses |
| [mac](mac/) | a simpler timer for macOS; for runs on the efficiency cores (option `-k`, described in [speed.c](mac/speed.c)), copies of it started with `-z` keep the other cores busy |

## Method

The libraries take turns within a process, the clock probe converts ticks to cycles, calls made on a shared core are dropped, and the process is the unit of observation. [Chapter 12](../writeup/12-search-measure.md#timing-on-a-shared-machine) gives examples of the errors that result from omitting interleaving and probes.

### Interleaved timing

At each operation the libraries rotate in a random order, so that any drift in the machine affects them all equally. Every run includes AWS-LC, which serves as the common reference across runs. For the *tables by machine*, which `make tables` writes under `results/`, Go's standard library is timed in processes whose only other library is AWS-LC.

A turn, known as a *visit*, lasts around 7 ms, longer if calls are slow or gaps are long, and an untimed `vzeroupper` is executed after every call in it. The first 3 ms of a visit are warm-up (option `-W`), during which the core can settle at the frequency that the visiting library's instructions induce. Ice Lake and Cascade Lake need no more than that. After a call whose [weighted count of operations per cycle](../writeup/11-machine.md#granite-rapids) exceeds the threshold at which the frequency drops, [Granite and Sapphire Rapids](clock/README.md#granite-rapids) can keep the clock 3% lower for 4 ms, long enough to spill around 1 ms into the timed part of the next visit.

How fast a given piece of code runs can depend on where its data and pages are placed in memory. The benchmark program randomizes that placement, and the statistics take the process as the unit of observation. Calls take their inputs at random from a pool of 256, and no two consecutive calls receive the same input. In each visit the stack is placed at a random offset. Processes that map one file share its physical pages, and the pages [show in the timings](../writeup/12-search-measure.md#persistent-state-and-randomization), so each process loads private copies of the library files, created on the cores that do the timing.

The programs of this note that need pseudorandom test inputs draw them from small published generators, written out where they are used: Marsaglia's xorshift, Vigna's xorshift128+, xoroshiro128 (Blackman and Vigna), SplitMix64 (Steele, Lea and Flood) and the linear congruential generator of Knuth's MMIX. Most of their checksums multiply by the prime of FNV-1a or by $2^{64}$ over the golden ratio.

### Core cycles without counters

The time-stamp counter ticks at a fixed rate that does not depend on the frequency of the core. After every 0.3 ms or so of calls the benchmark program runs the clock probe, a chain of 8,000 dependent one-cycle additions. For each visit, the median probe converts ticks to cycles. The conversion is tested with a *control*: a chain of 20,000 dependent three-cycle multiplications (60,000 exclusive-ors on aarch64) that is timed in its turn, as a library is, and must show 60,000 cycles.

Wide vector instructions [lower the frequency](../writeup/11-machine.md#frequency-levels) on some processors, so a smaller number of cycles need not mean less time. To cover this, the files record nanoseconds and the frequency besides cycles. When the two measures disagree, the tables report the time in *cycles at the scalar clock*. This quantity equals the time multiplied by the frequency of scalar code, and it charges wide vector code for the frequency that it lowers.

On machines where user code can read a cycle counter (perf, or RDPRU on AMD bare metal), the summary is based on those counts and retains the probe's estimate in column `probed`. The time-stamp counter on Zen 3, Zen 4 and Zen 5 advances in steps of 26 ticks, about once every 10 ns ([probes](uarch/README.md#the-probes-of-the-benchmark-program)). The benchmark program detects such a step, prints it as `tsc_step` and distributes each reading uniformly over it.

### Shared cores

Often a virtual CPU is one of the two hardware threads of a core. If the SMT sibling thread is running, our thread gets half of the reorder buffer. The window probe detects this. It runs slow chains that are independent of each other, and how long it takes depends on how many of those chains overlap. The readings below are from [`probes.c`](uarch/README.md#the-probes-of-the-benchmark-program).

| window probe, in cycles | core alone | core shared |
|---|--:|--:|
| Cascade Lake | 1,550 | above 2,850 |
| Ice Lake | 1,120 | above 1,700 |
| Granite Rapids | 900 | above 1,440 |
| Zen 3 | 1,620 | above 2,880 |

A call counts only when the probes on either side of it stay within 8% of the value for an unshared core. Before each visit the benchmark program moves to a core that is not shared. The unshared value is measured when the benchmark program starts. If a host is busy enough that no core is ever unshared, the value is passed with the option `-w`. On cores with only one thread, `-A` makes the benchmark program ignore the probe.

### Stolen time

Timer interrupts and the hypervisor steal time from a process. The loss is less than 4% on the hosts used for the tables by machine (column `stolen` of `summary.csv`). On the hosts where [`probes.c`](uarch/README.md#the-probes-of-the-benchmark-program) ran, a loop meets one to three gaps per millisecond, nearly all shorter than 40 µs. The tables by machine therefore represent each process by a statistic that depends on the call:

| calls | statistic |
|---|---|
| warm or cold, up to 0.6 ms | the lower quartile, since such calls usually fit between two interrupts |
| warm or cold, longer | the median less the stolen share, accurate to a few percent |
| the other scenarios | the median |

The lower quartile of variable-time operations leans towards the cheaper inputs.

### Checking results

Before an operation is timed, every library runs it on all 256 inputs of the pool, and the outputs are compared with those of the first library on the command line that offers it. That library also verifies the signatures and recomputes the generated keys. Each library's verification has to reject a signature under a different message. A library whose results differ is reported and is not timed in that operation.

Verification with [per-key tables](../writeup/08-verification.md#per-key-tables) (comb tables computed once for a key and kept) and ECDH with [stored peer tables](../writeup/04-variable-base.md#stored-peer-tables) (computed once for a peer's point) are calls with stored tables, and AWS-LC has no such calls. For these calls, the adapter of our [C](../code/small/C.md) and [Rust](../code/small/rust/README.md) implementations checks acceptance, rejection and the shared secret itself, and a failure ends the process. The [Go implementation's](../go/README.md) ECDH with stored peer tables is timed without a check.

The purpose of these checks is to test the adapters. The libraries themselves are not under test here, and no invalid points are tried.

## Scenarios

A scenario says what runs between two calls. The first three time the call alone. The last four put T µs of other work or of sleep between calls, for T from 10 to 5,000. They convert ticks at the frequency of the work around the call, and a call that lowers the frequency is thus charged for it.

| scenario | between two calls | cycles are |
|---|---|---|
| `warm` | nothing but the probes (4 to 6 µs), roughly every 0.3 ms | ticks × the clock just after the calls |
| `cold-l2` | a sweep across twice the size of the L2 cache, plus 2,048 jumps through 128 KiB of code | same as `warm` |
| `cold-mem` | `clflushopt` over the code and static data of the library, followed by everything `cold-l2` does | same as `warm` |
| `scalar` | as many dependent additions as take T µs on an undisturbed core | ticks × the clock in the loop while no calls are made |
| `copy` | the work of `scalar`, plus a 1 KiB glibc `memcpy` every 0.4 ms | same as `scalar` |
| `walk` | T µs of dependent loads that walk randomly across half the L2 cache | same as `scalar` |
| `sleep` | a `clock_nanosleep` of T µs | same as `scalar` |

The option `-L` overrides the size of the L2 cache. The runs on Zen 5 use it to sweep four times the size of the L2 cache, because sweeping twice that size does not displace all of it. Under `cold-mem`, heap tables like Go's remain in L3 unless `-H` extends the flush to the heap. The `memcpy` of `copy` does 256-bit loads and stores on our machines, and these [keep the wide units powered up](../writeup/11-machine.md#power-down-and-warm-up-of-wide-units). The column `gap_us` holds the time between calls, including the probes. Flushing a large library takes long enough for those units to be powered down, so this time matters for the cold scenarios as well.

### Server cost

By lowering the frequency or evicting cache lines, a call can slow the work after it, and this slowdown is not part of the call's time. Each scenario gives a `call` row, and `scalar`, `copy` and `walk` add a `total` row. The loop is run alternately with and without the call, and `total` is the difference, the *server cost* as defined in [chapter 1](../writeup/01-problem.md#timing-settings).

Each total is a difference of means with the stolen time subtracted, and any pass through the loop (a *round*) is discarded if it is delayed by more than 0.2 ms. The noise of a total grows with T, and for T of 1 ms or longer, the total of a single process (column `low` of `summary.csv`) can be negative. Two figures gauge it: the standard error of each row (column `error` of `summary.csv`), and the distance of the control's own `total` row from 60,000. When that distance is 5% or more of a library's total, the total is not reported.

## Running it

The build needs gcc, cmake, perl, cargo, go and curl, and `make small-clang` also needs clang ([REQUIREMENTS.md](../REQUIREMENTS.md)). `make bench aws-lc.so small` builds the benchmark program, the reference library AWS-LC and the C implementation (target `small`), and does not need go.

`run.sh` is given a name for the machine and the sets of scenarios to run. `plain` runs warm and cold, `server` and `rates` insert work or sleep between calls, `go` times Go's standard library, and `landmarks` times P-256 and Curve25519 for reference. `LIBS` names the libraries that `plain`, `server` and `rates` time in addition to AWS-LC, replacing the default list. `ALSO` adds libraries to the list in `plain` and `server`. `TAG` is prepended to the names of the output files.

For the tables by machine, which cover other libraries and the C implementation:

    make all small                # fetches and builds the other libraries, about ten minutes
    ALSO="$(make -s small-list)" sh run.sh my-machine plain server go landmarks   # 8 processes per set; writes results/my-machine/*.csv
    LIBS="$(make -s small-list)" TAG=small- sh run.sh my-machine rates
    make tables                   # summary.csv and README.md for each machine, headline.csv, RESULTS.md, ratios; compares the note's tables of times with them

For the C, Rust and Go implementations (in microseconds) and for [Verified Garbage](https://github.com/pyca/verified-garbage), the library of the Python Cryptographic Authority, `beside.sh` takes a name for the machine, a number of waves of processes and the runs to make:

    make bench aws-lc.so small small-clang small-rust small-go go.so   # ADD, MODEL: see the Makefile
    sh beside.sh my-machine                            # beside AWS-LC
    sh beside.sh my-machine 3 "narrow sibling"         # 1 ms between calls on a core with IFMA; a busy sibling thread
    sh beside.sh my-machine 3 copies                   # fifty copies of one file in a process
    sh beside.sh my-machine 3 ssbd                     # changes the setting of its own threads
    make verified-garbage.so                           # release 0.1.1
    VG=build/verified-garbage.so:verified-garbage-0.1.1 sh beside.sh my-machine 3 "warm slow go versus"
    python3 small_rows.py "My Machine" gcc results/my-machine/beside-*   # rows of small.csv; also from the output of mac/speed.c
    python3 loaded_rows.py "My Machine" results/my-machine/beside-*      # rows of loaded.csv
    python3 copies.py "My Machine" results/my-machine/beside-*           # rows of copies.csv
    python3 beside_rows.py my-machine results/my-machine/beside-*        # rows of verified-garbage-cores.csv

For commit f1d1d33 of Verified Garbage, build the adapter a second time, using the other dependency line in [its Cargo.toml](baselines/verified-garbage/Cargo.toml) and a separate `BUILD` directory. `VG` passes both builds to `beside.sh`. If the hypervisor of a host reports a model number other than the processor's, `ADD` adds bits to the features detected by the C and Rust implementations, and `MODEL` replaces the model number read by the Go implementation.

`run.sh` and `beside.sh` document their settings in comments at the top, and `build/bench -h` prints the options.

Adding a library means writing an adapter: a shared object that exports one table of operations. `adapter.h` defines the table, and a short example is `small.c`.

## Files

Every process writes a CSV file. `aggregate.py` merges the files of one machine into `summary.csv`, which records the median across processes, the extremes and the standard error; its docstring spells out the rules for excluding data. A folder that has no process files, such as those stored under `results/`, keeps its stored `summary.csv`.

| file | contents |
|---|---|
| `results/MACHINE/` | `summary.csv`, the tables built from it, and `ABOUT`, a description of the host |
| `results/headline.csv` | one line for every library, operation and machine |
| [results/SUMMARY.md](results/SUMMARY.md) | the main results, and the conditions of the runs |
| `results/small.csv`, `small-hosts.csv` | the C, Rust and Go implementations; the processors and clocks of their Linux hosts (`small_rows.py --host`) |
| `results/loaded.csv` | the C implementation at 1 ms between calls on Ice Lake, and with the sibling thread busy |
| `results/copies.csv` | how many of up to 700 copies of one shared object ran slowly, for each core and curve (`copies.py`) |
| `results/methods.txt` | the [other methods](../code/small/C.md#other-methods-and-layouts) for ECDH, produced by `build/small/methods`; the further calls are timed in [ablations/verification](ablations/verification/) |
| `results/verified-garbage-cores.csv` | the comparison with Verified Garbage on twelve cores |
| `results/verified-garbage-macs.csv` | medians of [mac/speed.c](mac/speed.c) on Apple's M2 and M4 beside release 0.1.1, eight processes each, Go without the entry into Go |
| `results/go-links.csv` | two [separately linked builds](results/SUMMARY.md#rows-of-the-go-implementation) of the Go implementation on the same hosts, from the rows small-go printed by `beside_rows.py` |
| [results/ratios.txt](results/ratios.txt), [ratios-more.txt](results/ratios-more.txt) | the ratios of times quoted in the note, from `ratios.py` for the README and chapters 1 to 8 and 15, and from `ratios_more.py` for the rest |
| [results/commands.txt](results/commands.txt) | the time taken by the test commands of `code/small` (`make check` and others) and the versions of their tools, written by [commands.sh](commands.sh) |

The runs stored under `results/MACHINE/` had twelve processes for each set, six of them running at a time on disjoint pairs of cores (`PROCESSES` and `CORES` in `run.sh`). The sets in one folder can come from different hosts of the same type. The runs passed the unshared value of the window probe with `-w`, except on cores with one thread, where they ignored the probe with `-A`.

A process's file opens with a header that names the processor, hashes of the sources, the kernel, clocks, versions and the outcome of every comparison. Below it come rows, one for each library, operation and scenario. All figures are per item; a batch or a chain has its time divided by its length.

| column | meaning |
|---|---|
| `n` | the number of samples kept |
| `ns`, `cycles` | the median |
| `q1`, `q3`, `mean` | the quartiles and the mean, in cycles |
| `quiet` | the share of samples kept: the core unshared, and the clock steady (warm, cold) or the round not delayed |
| `stolen` | the share of time taken by interrupts and the hypervisor |
| `gap_us` | the time between calls |
