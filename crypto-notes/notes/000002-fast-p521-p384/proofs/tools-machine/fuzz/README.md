# A fuzzer for the assembly parser

The proofs of [this note](../../../README.md) about x86-64 assembly trust [the parser in Lean and the assembler](../../../SOUNDNESS.md#t5-from-assembly-text-to-bytes) to agree in their reading of a text. This fuzzer looks for texts on which they disagree. It is a test, and nothing in it is trusted.

`fuzz.py` gives texts to the parser of the [processor model](../../../../000015-processor-model/README.md) (`Isa/Text.lean`). Each text that the parser takes is assembled in seven ways: by gcc and clang, by GNU as and LLVM without the C preprocessor, by clang with trigraphs and the names that other targets define, by gcc with the traditional preprocessor, and by rustc through `global_asm`, with line numbers added. Each object file is disassembled and compared with the parsed program (`Isa/X86/CrossCheck.lean`).

The texts come from three runs. `enum` combines every mnemonic of the parser with operands from a list and keeps the lines that have a meaning in the model. `enum pairs` adds prefixes, masks and broadcasts to a sample of these. `mutate` changes lines of the assembly shared by the C and Rust implementations, of the Go implementation's assembly and of the model's lists of forms, and adds labels, comments, padding and data.

## Results

The parser accepts 532,795 of 1.52 million texts, and gcc and clang assemble 287,918 and 240,844 of these, respectively. Wherever the model gives a text a meaning, the parsed program and the object agree on instructions, addresses and data, apart from [the differences set aside](#differences-that-are-set-aside) ([record](results.txt)).

| run | texts | taken by the parser | assembled by gcc | by clang | by rustc |
|---|---|---|---|---|---|
| `enum` | 199,923 | 199,919 | 114,556 | 115,726 | 115,726 |
| `enum pairs` | 1,121,835 | 260,006 | 121,791 | 73,345 | 73,345 |
| `mutate 50 1` | 200,000 | 72,870 | 51,571 | 51,773 | 51,678 |

The enumerated forms that GNU as assembles and that do not access the code also ran on Granite Rapids. Each of these 112,517 forms agrees with the model in all of its 24 states. Of the 2,700,408 states, 153,345 fault in both and 17,081 in the model only, [as it may](../../../../000015-processor-model/test/README.md); 20 forms fault in every state.

As controls, twelve faults are written into the parser, one at a time: seven refusals are taken out, and five readings of padding, labels, data and numbers are changed ([list](controls.sh)). The fuzzer finds texts that differ in each case.

## Differences that are set aside

The comparison reports 2,938 texts. `report.py` sorts them into the following classes and fails on a text that belongs to none of them.

| class | texts | why nothing false follows from it |
|---|---|---|
| another spelling | 1,923 | The model gives the line and its disassembly one meaning, as for `vpand` and `vpandq`. For `vpmaxsw`, LLVM exchanges the two sources. |
| no meaning in the model | 391 | Nothing can be proved about code that runs such a line, and the rest of the text is not judged. |
| a warning on a comment or the size of a `nop` | 263 | The object agrees with the parsed program. |
| a warning on padding | 248 | The object agrees with the parsed program. |
| padding of other bytes than NOPs | 57 | Such bytes upset the disassembly. The parser reads the text in the same way with `int3` as the padding, and the comparison uses the text padded with `int3`. |
| NOPs behind a label | 22 | The comparison follows at most seven NOPs, and `fuzz.py` follows them to the instruction to which the parser attaches the label. The parser refuses code that computes with the address of such a label. |
| a displacement that the linker refuses | 16 | There is no program. |
| data without a label | 10 | No instruction can name it. |
| NOPs behind a call | 8 | The parser reads them as one `nop`, so the return address is that of an instruction. `fuzz.py` checks that this is so and follows the NOPs to the next instruction. |

## Limits

- The parser of instructions is the parser that Lean's kernel runs on the shared assembly and on Go's assembly. The labels, padding and data of these two texts are read there by [short parsers of their own](../../../SOUNDNESS.md#t5-from-assembly-text-to-bytes), which are not fuzzed; in the texts cut out for the routines, `Isa/Text.lean` reads them.
- The disassembly is read by the same parser, so a mistake that it makes on both sides, such as a wrong number for a register, can show only on a processor. The enumerated forms name few registers, while the [tests of the model](../../../../000015-processor-model/test/README.md) name more.
- A way of comparing that refuses a text or fails on it is not used for that text, whereas one that does not terminate is counted as a difference. In `mutate`, a difference counts only if it remains when the text is assembled separately.
- AArch64 text is not covered.

## Running

An x86-64 host with Lean (without Mathlib), gcc, clang, binutils, rustc and Python 3.11 or later is needed. WORK is a directory for the build and the output.

    bash all.sh WORK                        # all that follows, in 75 minutes on 12 cores; writes results.txt
    bash build.sh WORK                      # the Lean side
    python3 fuzz.py WORK enum               # every mnemonic with up to three operands, vector instructions with four
    python3 fuzz.py WORK enum pairs         # a sample of these with prefixes, and with masks and broadcasts at two places
    python3 fuzz.py WORK mutate 50 1        # 50 rounds of 4,000 lines, changed in up to three places (seed 1)
    python3 report.py WORK/found.jsonl      # the differences by class; fails if one is not set aside
    bash run_forms.sh WORK                  # the enumerated forms on this processor against the model
    bash controls.sh WORK                   # the parser with one fault written in
