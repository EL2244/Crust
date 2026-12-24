# Proofs of the scalar-multiplication routines

On some cores the [C and Rust implementations](../../../code/small/README.md) of [this note](../../../README.md) compute [k]G or [k]P in one [routine](../../../code/small/MACHINE.md#routines) of their shared assembly, and an instruction of the bytecode interpreter calls that routine. These proofs cover the sixteen routines one by one, in the processor model of [note 000015](../../../../000015-processor-model/README.md). [`../Small`](../Small/README.md#routines) locates the routines in the interpreter's text and connects them to the calls.

## What is proved

[`Small/Routine/Stated`](../Small/Routine/Stated.lean) collects the theorems, and each theorem on secrets spells out its call: the sizes of the buffers, the bytes of stack and the control registers.

*The fourteen routines for secrets.* The inputs are a scalar with 1 ≤ k < n and, for [k]P, a finite point in Jacobian coordinates below p (on P-521 each coordinate is in nine limbs of 58 bits). From these a routine writes homogeneous or Jacobian coordinates of the product, with Z ≠ 0. Each of these coordinates is any six words on P-384, and on P-521 it is nine limbs of radix 2^58 with each limb at most 8(2^58 + 2^16). For all contents of its buffers the routine returns, respects the calling convention at its return (in between, rbp and x29 need not hold a frame pointer), accesses only its buffers, its constants and the stated bytes of stack, and shows the same trace to the model's observer. The result needs to lie apart from the inputs. The tables of G compiled into a routine are data in its text, so its theorem covers them. The interpreter, not a routine, clears registers and stack.

The premises can be met. Each theorem includes a state that meets its premises on the layout of memory and on control registers, and k = 1 and P = G meet its premises on the inputs. At these inputs a function that writes zeros fails each specification (`zeros_fail` in `Small/Routine/Refuted`, `zeros_refused` in `../Cores/Common/Witness`).

| Folder | Routines (names after the prefix `fastp`) | Result | Premise on control registers |
| --- | --- | --- | --- |
| `Ifma384` | `384_comb` | homogeneous | MXCSR = 0x1fbf |
| | `384_times` | Jacobian | the same, and K0 = 0 or 1 |
| `Ifma521` | `521_comb`; `521_windows` | homogeneous; Jacobian | the same, and K0 = 0, 1, 256 or 257 |
| `Wide521` | `521_comb_zen5` | homogeneous | MXCSR = 0x1fbf |
| `Adx384`, `Avx2521` | `384_base_adx`, `384_times_adx`; `521avx2_times` | Jacobian | the same |
| `Adx521` | `521_times_adx` | Jacobian | none |
| `A64` | [k]G and [k]P in general and NEON registers on both curves; [k]P in SVE2 on P-384 | Jacobian | none |

The model regards vector multiplications as running in constant time under MXCSR = 0x1fbf. The mask register K0 carries the bits of PACE that a routine reads (PACE is the public word that sets widths and fences), and there is one theorem for each value. On AArch64 DIT is not among the premises: in the model, times do not depend on operands, and the interpreter sets DIT where [MODE](../Machine/A64/README.md#the-machine), its public word of processor features, has that bit (theorem [`kept`](../Small/README.md#routines)). `paciasp` and `autiasp` are read as `nop`, and it is [proved on `machine.S`](../Small/README.md#routines) that each routine reaches its `autiasp` with x30 and sp as they were at the call. The routine in SVE2 is [read for any vector length](../Machine/A64/README.md#vector-length), with two lanes of unknown content for the bits above 128.

*The two routines in floating point*, `384_open_base` and `384_open_times` ([`Doubles`](Doubles/Main.lean)), work on public numbers. Let MXCSR = 0x1fbf, and let the result lie apart from the arguments. For any contents of these, the routines then return, access only their buffers, constants and 23,872 bytes of stack, and meet no numbers besides zeros and normal numbers, since the model has no step for other numbers. For 1 ≤ k < n, and a finite point in affine coordinates below p, they write Jacobian coordinates of the product. Their trace may depend on all arguments, they do not keep rbx, rbp and r13, and nothing is cleared.

## What the theorems rest on

- Lean's kernel with its three standard axioms. It evaluates every checker. Searches and [certificates](../../README.md#method) come from compiled code and, like the generators, are not trusted.
- The processor model, including its floating point, and the definitions that the statements use: `Layer`, `Sig` and `SysV` from note 000015 together with their AArch64 counterparts, `CoreBaseHom`, `CoreBaseJac` and `CoreMulJac` in `../Cert/Shell`, `CoreMulScaled` in `../Cores/Common/Scaled`, and `Open`, `contract` and `sig` in `Doubles`.
- The texts of the routines. Scripts cut them out of the assembly, and compiled code parses them. A theorem on such a text extends to the code through `Linked` in [`Small/Routine`](../Small/Routine/Linked.lean) and [`Small/RoutineA64`](../Small/RoutineA64/Linked.lean): Lean's kernel finds the same instructions and data in the text `machine.S`, which [it reads itself](../Small/README.md#texts-dumps-and-tables). The cutting and the compiled run of the parser are then not trusted; the scripts `text.py`, which write `machine.S` from the assembly, [are trusted](../Small/README.md#texts-dumps-ir-and-compilers).

## How it is proved

Symbolic execution turns a routine into straight-line functions on words. Certificates show that each part computes a formula on residues within stated ranges, a checker composes the parts, and the theorems on [layouts](../../../writeup/06-exceptions.md#routines-and-other-methods) show that for all scalars no addition meets an exceptional case, or that a doubling is selected wherever an addition does meet one. The checkers and the models of digits and tables can be found in the folders here and in `../Arith`, `../Word`, `../Cores`, `../Models` and `../Cert`.

`regen.sh` writes the cut texts, certificates and generated modules from `code/small`, after `Small/X86/text.py`; it needs Go, and it needs the tools built by `lake build symx symx64 stagex lanex svex absx` to be on the path. The generators write `native_decide`, and [`intree.py`](../../tools-kernel/README.md) replaces it with evaluation in pieces in Lean's kernel. Its option `--check` fails if a module is not rewritten, and the axioms that the theorems use show that no compiled evaluation is left. The stage `read` of [`Small/check.sh`](../Small/check.sh) runs `regen.sh` and `intree.py`, and the stage `lean` runs `intree.py --check`.

`faults.sh`, run by the stage `refused`, seeds faults into the routines one at a time (in the routines that read K0, with K0 = 0). Each fault has to stop the search for certificates, the symbolic run or a build that runs the checkers as compiled code. A time-out gives no verdict.
