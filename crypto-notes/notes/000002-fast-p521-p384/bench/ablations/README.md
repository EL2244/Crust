# Ablations

Each directory builds forms of a P-384 or P-521 computation from [this note](../../README.md) that differ in one design choice, tests their results and times them on one core; in most comparisons the forms are timed in alternation. The measurements give the contribution of each formula, layout and lane assignment. [The note's README](../../README.md#contribution-of-each-technique) and [chapter 15](../../writeup/15-worth.md#measured-gains) summarize them. The forms are written for measurement and are tested, not proved.

There are two kinds. An *experiment* runs a whole operation. Most often it works on a copy of the [C implementation](../../code/small/C.md), made at build time, in which one part is exchanged, such as a [bytecode program](../../code/small/MACHINE.md#bytecode-programs), a table or the steps of a loop. A *test kernel* is a single product, step or formula that is timed by itself. The rows give [backend](../../code/small/MACHINE.md#backends) names in lower case (ifma, avx2, mulx, portable and so on); a backend is the arithmetic code for one kind of multiplier.

The order of instructions can change a timing as much as the choice of formula. Generated forms are therefore compared after the same [search for instruction schedules](../../writeup/12-search-measure.md#searching-for-instruction-schedules), which runs for the same time on the core on which they are timed. Bytecode programs and compiled C need no such search. A difference smaller than the spread across processes or searches is noise.

| directory | compares | chapters |
|---|---|---|
| [vector](vector/), [scalar](scalar/) | test kernels generated from the formulas: doublings, additions, windows and field representations; scalar also covers whole [k]P | [2](../../writeup/02-doubling.md#comparison-and-measurements), [3](../../writeup/03-addition.md), [4](../../writeup/04-variable-base.md), [9](../../writeup/09-field-scalar.md), [10](../../writeup/10-field-vector.md) |
| [search](search/) | (the schedule search that vector calls) | [12](../../writeup/12-search-measure.md#searching-for-instruction-schedules) |
| [methods](methods/) | test kernels in C: representations, reductions, lookups, updates of the inversion and roots | [3](../../writeup/03-addition.md#levels-with-an-inversion), [5](../../writeup/05-fixed-base.md), [7](../../writeup/07-inversion.md), [9](../../writeup/09-field-scalar.md), [10](../../writeup/10-field-vector.md) |
| [routines](routines/) | multiplications, doublings, additions and column steps of the shared assembly, each run separately, with operation counts and port bounds | [9](../../writeup/09-field-scalar.md), [10](../../writeup/10-field-vector.md#measured-cost-per-multiplication) |
| [programs](programs/) | [k]G by mixed additions compared with trees; ECDH with Jacobian or tangent doublings compared with the slope plane | [2](../../writeup/02-doubling.md#whole-calls-of-the-c-implementation), [3](../../writeup/03-addition.md#cost-of-a-tree) |
| [catalogue](catalogue/) | every formula of the catalogue and every layout file, run as bytecode | [2](../../writeup/02-doubling.md), [3](../../writeup/03-addition.md), [6](../../writeup/06-exceptions.md) |
| [shapes](shapes/), [multiples](multiples/) | layouts of [k]P in four lanes; programs that make a table of odd multiples | [4](../../writeup/04-variable-base.md#comparison-of-the-layouts), [3](../../writeup/03-addition.md#tables-of-odd-multiples) |
| [eight](eight/), [double-base](double-base/) | eight ECDH calls with one point in each lane; [a]G + [b]P with secret scalars | [4](../../writeup/04-variable-base.md), [6](../../writeup/06-exceptions.md#two-base-points) |
| [layouts](layouts/), [tables](tables/) | the phases of key generation, comb layouts and table sizes; constant-time lookups | [5](../../writeup/05-fixed-base.md) |
| [divsteps](divsteps/) | divstep rules, separately and within the inversion of the ifma backend; inversions, pairs and divisions for each backend; a variable-time inversion checked by a multiplication | [7](../../writeup/07-inversion.md#measured-gain) |
| [verification](verification/) | the [further calls](../../code/small/C.md#further-calls), batches, slow inputs, square roots and the example Schnorr scheme | [8](../../writeup/08-verification.md) |
| [orders](orders/) | the assembly in the generator's order compared with the [stored orders](../../code/small/gen/README.md#orders); settings and routines of other cores | [11](../../writeup/11-machine.md), [12](../../writeup/12-search-measure.md) |

One command runs all comparisons, and directory names after the machine's name limit it to those directories. `CORES` lists [quiet](../../writeup/12-search-measure.md#probes) cores, one thread of each. The searches in vector and scalar take most of the time, on the order of tens of core hours.

    CORES="2 3 4 5 6 7" sh run.sh my-machine        # x86-64 Linux with IFMA; gcc, clang, Go, Python

## Result files

Most results cover Ice Lake, Granite Rapids and Zen 4; several directories add other cores.

| file in results/ | contents |
|---|---|
| MACHINE/ | one file for each directory, named after the directory; catalogue adds files for layouts and tests, verification writes one for each of its programs, and vector adds vector-kernels (one row for each search) and the files of [its further scripts](vector/README.md) |
| summary.csv | the rows of all machines in one table, written by [summary.py](summary.py) |
| operations.csv, ice-lake/routine-bounds.csv, methods-operations.csv | operation counts and port bounds of the pieces in routines; counts for methods; each written by the count.sh of its directory |
| spread.csv | the scatter of the searches in vector |

The files in MACHINE/ that enter summary.csv have columns for a form, its baseline, cycles, nanoseconds, a ratio and the spread across processes or searches.

## Cycles, times and ratios

Most experiments time their forms through [turns.h](turns.h). It runs all forms in one process, in random order, in blocks between two readings of the probes of [the benchmark program](../README.md#method); the probes reject blocks during which another thread shared the core, and report the clock. A process reports lower quartiles, and [turns.py](turns.py) computes medians over processes. Vector, scalar's kernels, methods, routines, catalogue and divsteps have their own timers, described on their pages.

Ratios are formed from cycles in scalar, routines and divsteps, and from times elsewhere. Cycles and nanoseconds are separate statistics, so their quotient is not always the clock rate, and a ratio of times can differ from the quotient of the cycles reported with it. The clock probe is a short loop that measures the core's frequency; after wide vector code on Intel cores it can be one frequency level off.
