#!/bin/bash
# builds graviola, graviola-tuned.CPU and graviola-shipped (source: cargo, Cargo.lock)
set -e; cd "$(dirname "$0")"; V3="-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx,+aes,+pclmulqdq"
FLAGS_x86=$V3 bash ../cargo.sh
FLAGS_cascadelake=$V3 FLAGS_icelake_server=$V3 WHAT="${CMP_CPU:- }" bash ../cargo.sh
NAME=graviola-shipped LTO=false CGU=16 PANIC=unwind bash ../cargo.sh
