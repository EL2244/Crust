# Requirements

The checks run on Linux, with the folder tools/ of the repository and notes 000003, 000010, 000012, 000014 and 000015 in their places ([terms.py](code/tools/terms.py) reads a script of note 000012, which implements the model of appendix C of the Dilithium specification and rounds as the CRYSTALS team's [security-estimates](https://github.com/pq-crystals/security-estimates) do). They require Lean 4.34.1 ([lean-toolchain](lean/lean-toolchain), installed by [elan](https://github.com/leanprover/elan)), Mathlib at commit d13f23b7 ([lake-manifest.json](lean/lake-manifest.json), fetched with its compiled files, roughly 7 GB, by [build.py](lean/tools/build.py)), Bash, Git, Python 3.11 or later, a C compiler, make, llvm-mc and llvm-objdump from LLVM 18, and GNU binutils for both processors. The commands below are for Ubuntu 24.04 and are run from this folder; `WORK` stands for a folder for builds outside this tree.

    sudo apt-get install build-essential git curl python3 python3-numpy llvm clang binutils-x86-64-linux-gnu binutils-aarch64-linux-gnu
    elan toolchain install leanprover/lean4:v4.34.1

The full run of the tests needs more.

    sudo apt-get install libclang-rt-18-dev valgrind curl pkg-config default-jdk-headless python3-venv
    python3 -m venv venv && . venv/bin/activate && pip install -r code/tests/requirements.txt -r ../../tools/ct/requirements.txt
    curl -fsSLo /tmp/valgrind-3.27.1.tar.bz2 https://sourceware.org/pub/valgrind/valgrind-3.27.1.tar.bz2
    bash ../../tools/ct/valgrind/build.sh /tmp/valgrind-3.27.1.tar.bz2 $HOME/valgrind && export PATH=$HOME/valgrind/bin:$PATH

| Command | What it runs | What it needs |
|---|---|---|
| `make -C code/shell`, `./check.sh quick` | the library and the short tests | gcc, binutils, make, Python |
| `./check.sh one` | one claim, built and replayed | Lean, Mathlib's source, Python |
| `./check.sh full` | [all stages](SOUNDNESS.md#running-the-checks) | Lean, Mathlib, Python, a C compiler, make, LLVM, binutils for both processors, clang 18 and numpy; what the rows for kernels, `NIST`, `OSSL`, code/tests/run.sh and lean/models/run.sh name |
| stage kernels | the replay in con-leche and nanoda | `LEAN435`: an unpacked [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0) |
| stages vectors/code-nist, vectors/lean-nist | the complete sets of NIST and Wycheproof | `NIST`: their files, arranged as [note 000003](../000003-fast-mlkem-mldsa/vectors/README.md) describes |
| stages tests/others, fuzz | comparisons with other libraries | `OSSL`: OpenSSL 3.5; `BC_JAR`: Bouncy Castle; Go 1.27; as [the page on tests](code/tests/README.md) says |
| stage tests/landing on AArch64 | signed return addresses, where the processor does not check them | `RUN='DIR/bin/qemu-aarch64 -cpu max'`: QEMU 11.1, which [qemu.sh](../../tools/ct/qemu.sh) builds in `DIR` |
| `./check.sh mutants` | [the mutants](SOUNDNESS.md#mutants) | as for `full`, without the outside libraries |
| `code/tests/run.sh WORK full` | [all stages of the tests](code/tests/README.md) | the second block above; OpenSSL, Go and Bouncy Castle for the comparisons, as that page says |
| the scripts in `code/tools` | the numbers in the bounds | Python; numpy for `empty-keys.py` |
| `lean/models/run.sh WORK` | [the tests of calls on the processor model](lean/models/README.md#running) | Lean, a C compiler with a static C library, binutils, Python, llvm-mc |
| `./check.sh timing`, stage taint | [the tests for leaks](bench/ct/README.md#running) | gcc, clang, numpy and scipy; for taint the Valgrind above, and cargo on x86-64 |
| `bench/run.sh` | [the timings](bench/README.md) | gcc, binutils, make, cmake, ninja, Python, OpenSSL 3.5.9, aws-lc-sys 0.47.0 |
| `writeup/build.sh` | the paper | Python, pdflatex (`lmodern texlive-latex-recommended texlive-latex-extra`) |
