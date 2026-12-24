# Requirements

The commands below target Ubuntu 24.04. The scripts need Bash, Git, Python 3.11 or later without further packages, a C compiler and the shared [tools](../../tools/).

    sudo apt install python3 git build-essential curl ca-certificates zstd elan
    sudo apt install texlive-latex-extra texlive-fonts-recommended texlive-pictures texlive-science lmodern

For Lean, [elan](https://github.com/leanprover/elan) downloads version 4.34.1 as given in [lean-toolchain](lean/lean-toolchain). The proofs import the Lean distribution and the package in [note 000014](../000014-standards/lean/), which Lake builds from its folder.

| Command | What it runs | What it needs |
| --- | --- | --- |
| `./check.sh quick` | links, Lean names and figures in the text, stored records | Python |
| `./check.sh one` | the realization theorem, from source | Lean |
| `./check.sh full` | `quick`, then a clean build, the checks of what the statements rest on, and the replay of all proofs in Lean's kernel and in two external kernels, con-leche and nanoda | Python, Lean, the unpacked release of Lean 4.35.0 in `LEAN435` |
| `./check.sh mutants` | changes of definitions and statements | Python, Lean |
| `python3 ../../tools/lean/check.py -C lean lock --write` | the rewriting of `lean/claims.lock` after an intended change of a statement | Python, Lean |
| `writeup/build.sh` | the build of `paper.pdf` | Python, TeX Live |

The two external kernels are not part of Lean 4.34.1. They come with the Lean 4.35.0 release, together with the source of the program that exports proofs for them, which `check.sh` builds with Lean 4.34.1; the Lean shipped in that release is not run. On Linux, given curl and zstd:

```sh
r=lean-4.35.0-linux   # lean-4.35.0-linux_aarch64 on arm64
curl -L https://github.com/leanprover/lean4/releases/download/v4.35.0/$r.tar.zst | tar --zstd -x -C /tmp
LEAN435=/tmp/$r ./check.sh full
```
