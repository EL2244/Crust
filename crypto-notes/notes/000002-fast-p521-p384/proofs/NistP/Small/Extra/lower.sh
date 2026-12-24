#!/bin/bash
# lower.sh: the further calls as LLVM's IR by clang
set -e; unset STRIP CHECKS PANIC NOINLINE MORE TC PORTABLE; cd "$(dirname "$0")"; c=../../../../code/small
for t in x86_64:x86 aarch64:a64; do
  KEEP=fastp_extend,fastp_multiply,fastp_public_keys8,fastp_sign8 python3 ../Clang/lower.py $c ${t%:*}-linux-gnu ${t#*:}.ll
done
