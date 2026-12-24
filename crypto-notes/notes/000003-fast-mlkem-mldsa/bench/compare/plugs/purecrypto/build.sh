#!/bin/bash
# builds purecrypto and purecrypto-tuned.CPU (source: cargo, Cargo.lock); thin LTO is the library's own release profile
set -e; cd "$(dirname "$0")"; export LTO=thin CGU=16
bash ../cargo.sh
FLAGS_cascadelake="-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx" WHAT="${CMP_CPU:- }" bash ../cargo.sh
