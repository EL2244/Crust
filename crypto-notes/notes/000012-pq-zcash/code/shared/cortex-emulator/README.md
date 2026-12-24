# A Cortex-M4 emulator with a cycle model

This emulator estimates what a signing device's firmware would cost on a Cortex-M4. It executes the firmware and charges each instruction by its class, as if memory had no wait states. The classes and their costs are a simplification of the timings in Arm's Technical Reference Manual for the core. So the counts come from a model rather than a board, and they vary with the compiler.

**The executor.** `core.c` and `decode.h` run the Thumb instructions of ARMv7E-M in thread mode. C programs reach it through `core.h`, and Python programs through `core.py`. The FPU acts as a register file, whose moves, loads and stores execute. A run stops at floating-point arithmetic, which no firmware here uses; at an exception, since there are no interrupts or handlers; and at any encoding that the architecture leaves unpredictable, except that most instructions may use the stack pointer like any other register operand.

| Instruction | Cycles |
|-|-|
| Load or store of one register | 2, or 1 directly after another one |
| `LDRD`, `STRD` | 3 |
| Load or store of a list | 1 + words |
| `VLDR`, `VSTR` | 1 + words |
| Move between two core registers and the FPU | 2 |
| Division | 8 |
| Any other | 1 |
| Taken branch | 2 more |

An instruction whose condition fails is charged like one that runs. Programs that modify an entry of this table document the change.

**Running firmware.** In `emulator.py`, `build(out, sources, flags)` compiles the firmware and links it with `m4.ld`. Then `run(elf, input)` returns its output, its use of flash, RAM and stack, and the cycle and instruction counts at each point that the firmware marks. The first run compiles `emulator.c` into `./build`. The addresses for input, output and marks are in `board.h`. Setting `WS` in the environment also reports the slowdown under two models of flash wait states (`waits.h`); `TR` adds a digest of the addresses and branches up to each mark.

**Faults.** `faults.py` injects faults into such a run, namely a skipped instruction that acts as a NOP (also inside an IT block), altered bits in a register, in RAM or in flash, or a stuck bit. It can also fill the registers with one word, to test that a wipe overwrites them. It lists the instructions that a clean run executes between marks, forks a run for every job of up to four faults (`faults.c`), and returns what the firmware sent and left in RAM and registers. Because a faulted run can reach instructions that no compiler emitted, where a real core need not halt, these runs execute an unpredictable encoding as its fields direct and let floating-point arithmetic leave a scrambled word in its destination. The top of the file shows how to call it.

**Tests.** `conformance.py` compares the executor with QEMU's Cortex-M4 from random states. It tries the 16-bit encodings, every first half of a 32-bit encoding with many second halves, IT blocks and exclusive accesses. Of [1,510,866 cases](conformance.out), 449,795 run and leave the same registers, flags and memory, 1,039,889 trap at the same address on both, and 21,182 are floating-point arithmetic. None differs. The comparison [detects all 43 errors](plants.out) of `plants.tsv`, planted one at a time. It omits unpredictable encodings, supervisor calls, waits and the special registers other than the flags, which the firmware does not use. The output lists the mnemonics, as LLVM reads them, that were never compared. `test.py` checks the cycle model on a hand-counted piece of code, and each kind of fault on a piece with a known result.

The emulator needs clang, gcc, llvm-nm, llvm-objdump and an ld.lld that can link for ARM, found on the path or named by `LLD`. The comparison runs `qemu-arm` and `llvm-mc`, and fills memory with Marsaglia's xorshift generator.

`keccak_asm.py` writes `keccak_asm.h`, the Keccak-p[1600] permutation in Thumb-2 assembly, with 24 rounds or with the 12 of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)). It uses the Keccak team's bit interleaving and the lazy rotations of [Becker and Kannwischer](https://eprint.iacr.org/2022/1243), which [Adomnicai](https://eprint.iacr.org/2023/773) brought to this core.
