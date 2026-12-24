#!/bin/sh
# The functions of tfaest that compute in floating point are those of tools/float.txt, which see times and sizes only (tools/ct/float at the root).
set -eu; cd "$(dirname "$0")/.."
for cpu in x86-64-v3 x86-64-v4; do
    RUSTFLAGS="-Ctarget-cpu=$cpu -Ctarget-feature=+aes,+pclmulqdq" cargo build -q --locked --release --bin tfaest --target-dir target/float-$cpu
    python3 ../../../../tools/ct/float/float.py target/float-$cpu/release/tfaest --accept tools/float.txt > target/float.log || { grep -v ^accepted target/float.log; exit 1; }
    echo "COUNT $cpu: $(tail -n 1 target/float.log)"
done
