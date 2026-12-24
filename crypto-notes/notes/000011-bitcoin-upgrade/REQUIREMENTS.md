# Requirements

The scripts need Linux, GCC 12 or later with its C++ compiler, the headers of OpenSSL and GMP, and Python 3.12 or later. On x86-64 the processor must have AVX2, AES, PCLMUL and BMI2 instructions. We used GCC 13.3 and Python 3.12. `bounds/bounds.py`, `bounds/second.py` and `naest/quantum.py` also call the scripts of [note 000006](../000006-faest/README.md), whose directory must be next to this one. `check.sh` uses the shared [tools](../../tools/README.md). The commands below are for Ubuntu 24.04.

    sudo apt install --no-install-recommends build-essential libssl-dev libgmp-dev python3 python3-venv git procps clang libclang-rt-dev
    sudo apt install --no-install-recommends ca-certificates meson ninja-build pkg-config libsecp256k1-dev

The first line is enough for the programs that `check.sh` runs. The second is for the comparison with FAEST's reference code and for the timings. The Python packages are pinned in [requirements.txt](scripts/requirements.txt); `check.sh` finds them in the folder `venv`.

    python3 -m venv venv && . venv/bin/activate
    pip install -r scripts/requirements.txt

The Lean proofs need git, curl and [elan](https://github.com/leanprover/elan), which fetches Lean 4.34.1. [lake-manifest.json](lean/lake-manifest.json) pins Mathlib, which occupies roughly 10 GB of disk with the build. The directories of [note 000005](../000005-pq-voprf/README.md) and [note 000014](../000014-standards/README.md) must sit beside this one.

    sudo apt install --no-install-recommends git curl ca-certificates elan

| Command | What it runs | What it needs |
| --- | --- | --- |
| `./check.sh quick` | pages, the shorter programs, test vectors and stored records | Python, GCC, OpenSSL, and the notes that the pages link to: 000002, 000005, 000006, 000008, 000012 and 000014 |
| `./check.sh one` | the figures, small-scale check and Lean proof of the classical bound of Appendix H | Python, elan, notes 000005 and 000014 |
| `./check.sh full` | all but the mutants, the timings and the comparisons with reference code | Python, GCC, Clang, OpenSSL, GMP, elan, the same notes, and Lean 4.35.0 for the [other kernels](../../tools/lean/README.md#other-kernels) |
| `./check.sh mutants` | small changes of the programs and of the Lean definitions | the same but Clang and Lean 4.35.0, on x86-64 |
| `SHRINCS_BIP=DIR ./check.sh full` | the same on the reference code of SHRINCS, with the specification's vectors and tests | also that code, at [the pinned commit](scripts/README.md#against-the-reference-code) |
| `FAEST_REF=DIR ./check.sh full` | also the comparison with the reference code of FAEST | also that code, at version 3.0.3, which needs meson, ninja and pkg-config to build |
| `bash scripts/run.sh timings` | the [timings](scripts/README.md#timings) | x86-64, six free cores, pkg-config, and the tools below |

`DIR` is an absolute path. Among the timings, `frontier/sensitivity.py` needs AVX-512, while `frontier/taproot.c` and `validation/verify_time.c` need libsecp256k1 where pkg-config finds it. We used version 0.8.0; Ubuntu's older package also runs them. Checking our SLH-DSA signatures against OpenSSL requires version 3.5 or later.
