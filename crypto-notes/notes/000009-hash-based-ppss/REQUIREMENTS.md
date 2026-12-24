# Requirements

The note needs no other note to run; its checks use the shared programs in [tools/](../../tools/README.md). The commands below target Ubuntu 24.04, on x86-64 or arm64.

    sudo apt install --no-install-recommends build-essential python3 python3-dev git curl ca-certificates zstd elan
    sudo apt install --no-install-recommends latexmk lmodern texlive-latex-extra texlive-fonts-recommended

The programs need Python 3.11 or later and only its standard library. The model search uses its C code if that has been built; otherwise it needs roughly triple the time.

For Lean, [elan](https://github.com/leanprover/elan) downloads version 4.34.1 as given in [lean-toolchain](lean/lean-toolchain). Lake fetches Mathlib and its build cache at the commit pinned in [lake-manifest.json](lean/lake-manifest.json).

| Command | What it runs | What it needs |
| --- | --- | --- |
| `./check.sh quick` | the programs in [code/](code/README.md) and the tests of the models | bash, git, Python; the check of links is skipped if the notes that they lead to are absent |
| `./check.sh one` | the build of the proofs, the checks of their axioms and statements and the replay in Lean's kernel | bash, git, Python, Lean, curl |
| `./check.sh full` | `quick`, the [model search](code/model/README.md#running), the paper, `one` and two other kernels | also gcc, the Python headers, TeX Live 2023 and, at the path in the environment variable `LEAN435`, the unpacked [release of Lean 4.35.0](lean/README.md#checking) |
| `./check.sh mutants` | small changes of the programs and of the Lean definitions and statements | bash, git, Python with its headers, cc, Lean |
| `sh writeup/build.sh` | the build of `hash-based-ppss.pdf` | TeX Live 2023 |

[SOUNDNESS.md](SOUNDNESS.md#running-the-checks) gives times and memory.
