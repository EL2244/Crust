# Schedule search for vector kernels

ksearch.py finds an instruction schedule for a vector kernel in x86-64 assembly, for instance the ones that [vector](../vector/README.md) generates for the comparisons of [this note](../../../README.md) on P-384 and P-521. It retains the graph of the kernel's operations and discards the instruction order and the register assignment. It then looks for the fastest schedule, first against a model of the core and then by timing calls to the kernel. [Chapter 12](../../../writeup/12-search-measure.md#searching-for-instruction-schedules) explains the method. The tool does not depend on any other part of the note. The orders in the C and Rust implementations come from [a smaller search](../../../code/small/gen/README.md#orders), which moves instructions within linked code. ksearch.py runs on x86-64 Linux and requires Python 3, gcc (as `cc`) and binutils. test.s and test.py require AVX-512 IFMA.

    python3 ksearch.py test.s --list 20 --seconds 150 --out DIR     # on a core whose sibling thread is idle (taskset)
    python3 test.py

A kernel file contains AT&T assembly with a single function f(state, count). It may refer to more vector registers than the processor has. Lines beginning with `#@` mark the code, the function and the data. They also give the memory from which calls start (`state`, a file or a size with a mask for random words) and the bytes in which spills may be kept (`scratch`, a base register and two offsets). test.s is a small example without data or scratch; the kernels that vector writes have both.

## Stages

| option | stage |
|---|---|
| `--list` | the best of many list schedules, whose priorities are varied at random and judged by the model, or by time if a timed search follows |
| `--model` | annealing on the time that the model predicts |
| `--seconds` | annealing on measured time; `--price` is the per cent of time that one per cent of the instructions is worth (0.1) |

Each of these options takes the seconds of its stage. With `--heat CORE:SHARE`, all three stages aim a [weighted count of operations per cycle](../../../writeup/11-machine.md#a-rule-for-frequency-transitions) at a share of the threshold at which that core lowers its clock. The weights are given in cores.py. A kernel that runs faster than the count allows is scored as if it were slower by the same margin, so the search either lowers the count or settles on a slower order. The share is an aim and not a limit. The timed stages measure whole calls, including their entry and exit, and the core throttles these calls above the threshold, so schedules can end above the share. On Sapphire Rapids every schedule did so: most exceeded the share by a few per cent, and the schedules of the densest kernels exceeded it by up to a third.

The search may change the instruction order, the registers and encodings, the order of summation for integers (never for floating-point values), whether a value is loaded, folded into a memory operand or held in a register, which values remain in registers around the loop, the no-ops (including jumps to the next instruction) and the padding. Some of these can be disabled with `--without`. A probe discards samples taken on a shared core; `KS_ALONE` gives its reading on an unshared core where that is not known, and `KS_SHARED` turns it off. `KS_NULL` makes the timed stage begin by timing the code against itself, in alternation.

## Checks

The tool observes over five calls which registers and stored words stay live and which memory operands overlap, rather than deriving this. A move that the timed stage accepts must reproduce the outputs of the original text on two of these calls; the final text must do so on all five, if this processor can run it. Finally, check.py reads the new blocks back from the new text. Using value numbering lane by lane, it confirms that they compute what the old ones did, that each line assembles to the bytes that were timed (to the same length only, where it addresses relative to `rip`), and that the labels sit where they were during timing. These checks are tests and do not amount to proofs. test.py applies 2,000 random moves to test.s without running the timed stage, and verifies that the check rejects planted faults and a dropped line.

| file | content |
|---|---|
| ksearch.py, program.py, trace.c | the command; the blocks of a kernel, and what its calls show |
| asm.py, flow.py, forms.py | assembly text, what an instruction reads and writes, its equivalent forms and encodings |
| ssa.py, job.py | a block as a graph of values, sums and memory words; its transfer to climb.c and back |
| climb.c, block.c | the moves and the annealing; register allocation and encoding |
| list.c, model.c, cores.py | list scheduling; the model of the core and its parameters, read from small probes or, for a core that had no probes, taken from a neighbouring core |
| timer.c | the code in place, the probe for the SMT sibling thread, interleaved timing |
| check.py, test.py, test.s | the checks |
