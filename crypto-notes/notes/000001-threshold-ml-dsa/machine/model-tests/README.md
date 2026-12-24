# Tests on the processor model

The theorems about binaries hold on the model of x86-64 and AArch64 in [note 000015](../../../000015-processor-model/README.md), which also [tests](../../../000015-processor-model/test/README.md) its instructions against processors and QEMU. One step under the calling convention is [shared with note 000007](../../../000007-verified-ml-dsa/lean/shared/Machine/Step.lean); [calls](../shared/all/lean/Processor/Call.lean) are defined here. The tests in this folder cover what is particular to our binaries.

## The instructions of the binaries

    python3 run.py .. WORK [PART ...]

`WORK` is a folder outside this tree; `JOBS` sets the number of processes. [run.py](run.py) expects Linux, Lean 4.34.1 (through elan, or named by `LEANROOT`), a C compiler with a static C library, binutils, llvm-mc and llvm-objdump, and rustc on x86-64.

| Part | Test |
|-|-|
| `read` | LLVM disassembles the code of all binaries; for each distinct instruction, the model's decoder must read the same length and the meaning that the model's parser gives LLVM's text ([Read.lean](Read.lean)); as a control, each string of bytes meets the text of another |
| `steps` | the test of note 000015 steps these texts from 16 random and edge states each, on the model and on the processor at hand; displacements of accesses are taken modulo 256, to fit its buffer; each text must have a state on which both run; as a control, each text is changed for the model alone |
| `branch` | on x86-64 only: compiles a sample and the printed Rust of quorum-87 and chained-44 at optimization level 2, with and without `-C llvm-args=-x86-cmov-converter=false`, counts jumps on a sign in one function of key generation, and prints the same step in the proved binary |

[results.out](results.out) holds the output on both processors.

| Twelve binaries for each processor | x86-64 | AArch64 |
|-|-|-|
| distinct instructions; read otherwise than by LLVM | 30,350; 0 | 30,487; 0 |
| texts stepped; states; differences | 12,350; 197,600; 0 | 18,053; 288,848; 0 |
| changed texts that the control does not see | 129 | 100 |
| processor | a Xeon at 2.5 GHz | Arm VM, part 0xd41 |

In the part `branch`, rustc 1.99.1 emits one jump on a sign without the flag and none with it, in the sample and in `j_key4` of both programs. In the proved binary a shift and a mask compute the same step. [The idea page](../../ideas/methods/machine-code.md#a-branch-introduced-by-the-compiler) discusses the example.

## One whole call

    bash whole.sh BUILD OUT

[whole.sh](whole.sh) runs the entry `make` of quorum-65 on the model for both processors, from the first instruction to the return ([Whole.lean](Whole.lean); `BUILD` is the folder quorum-65 of a build; roughly seven minutes). The call finishes with no fault and with all wipes carried out. Its ML-KEM key equals that of a stock library. The leaks that [the erased run](../shared/all/lean/Lang/Erase.lean) and [the transformer](../shared/all/lean/Processor/Feed.lean) (the transducer, in Lean and in the output) compute from public data agree with those of the model ([whole.out](whole.out), with 1,017,180 events on x86-64 and 898,863 on AArch64).

## Limits

The tests compare steps one at a time, on one processor of each kind. One entry runs on the model from start to finish, and no test observes timing. That processors run the decoded instructions as the model does, and that the model's list of leaks is complete, are [assumptions A2 to A4](../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller).
