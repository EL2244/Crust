# Operand-dependent instruction timing

The tool times short loops of a single instruction over many operand patterns, to find instructions whose time depends on their operands. [gen.py](gen.py) generates a loop for every combination of instruction form, loop shape and padding, and [optime.c](optime.c) times each one on a single pinned core. [Chapter 5](../../writeup/5-constant-time.md#multiplications-and-mxcsr) discusses the results, chiefly the dependence of vector multiplications on Ice Lake with MXCSR at its default value.

```
./run.sh > raw/CPU.txt              # all forms; five to twenty minutes
./summary.py [--forms] raw/*.txt
./summary.py --write                # RESULTS.md from raw/; --check compares it
```

## Loops

The x86-64 forms are `VPDPWSSD` and `VPMADDWD` at 256 and 512 bits, `VPMULLW` at 256 bits (plus a version taking one operand from memory), `RORX`, `ROL`, and the loads `VPBROADCASTD`, `VPBROADCASTQ` and `VBROADCASTI32X4`. `MLA` and `SDOT` by element are the aarch64 forms. Multiplications are timed both singly and in groups of eight (`-x8`). The `-sum` and `-x8` forms add into their results, and an instruction that does not add is given a separate addition.

Loops repeat a unit made up of the form, NOP padding and an ending that varies with the shape. The `fenced` shape puts 0 to 23 NOPs and an `LFENCE` after the form. The `status` shape on aarch64 swaps the fence for an FPSR read that feeds the next form. The `latency` shape routes the result into the next form, and the `free` shape has no ending; four paddings are timed for each of these two.

## Measurement

The loops step through 120 operand patterns, in random order, for 200 rounds. Half of the patterns resemble the operands of a product, pairing random words with words or bytes in the range −12 to 12, which covers FrodoKEM's secret entries at all three sizes. Each sample is timed in three settings: the default mode, the `guard` mode, and the `guard` mode with one set of operands for all patterns. In the `guard` mode, MXCSR is 0x1FBF or, on processors that have a DIT bit, the thread's DIT bit is set.

Time is taken from the time-stamp counter or from `CNTVCT_EL0`. Calibrating against a chain of dependent subtractions converts the readings to cycles without any performance counter. A sample taken while the sibling thread was busy is taken again, up to eight tries in all.

There are two positive controls. The first is a division with operand-dependent timing: `VDIVPD` on Intel (except in `free` loops), `DIV` on AMD and `FDIV` on Arm. The second adds a delay of 0.025 cycles per unit to the odd patterns of an addition loop. In some loops of that form, the branch ending the delay shows up in the third setting.

## Output

An output line starts with the form, shape and padding. After these, each setting contributes the cycles per unit, the spread between the fastest and the slowest pattern, the correlation between even and odd rounds, and the same spread and correlation restricted to the product patterns. The last fields are the cycles per tick and the count of samples kept with a busy sibling. A correlation above 0.5 over all patterns marks a loop as repeating.

[RESULTS.md](RESULTS.md) gives the figures for the eleven processors. Apart from the controls and the multiplications on Ice Lake in the default mode, one loop repeats, a broadcast load on Zen 4, by 0.004 cycles in the default mode. Over the product patterns alone, three more loops correlate above 0.5, with spreads of at most 0.001 cycles. In four more runs of the Zen 4 form, no loop repeats in the first two settings, while two repeat with identical operands, by at most 0.002 cycles. These runs are in [raw/reruns/](raw/reruns/), along with a second run of three forms on Ice Lake, in which eight `VPDPWSSD` spread by up to 4.8 cycles.

## Limitations

The tool sees nothing of operands outside the 120 patterns or of instruction sequences other than these loops. A difference between patterns adds to the spread, so the spread bounds it, up to the noise. A loop is not marked as repeating until the difference exceeds roughly half the noise spread on half the patterns, or three times that spread on one pattern. The Ice Lake effect is large in the `fenced` shape and repeats by at most 0.03 cycles in the others. Nothing indicates that the `status` shape on aarch64 waits for retirement the way `LFENCE` does.
