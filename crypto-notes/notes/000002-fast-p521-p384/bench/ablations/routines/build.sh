# Sourced by run.sh and count.sh: builds $T/replay with the C implementation.
S=../../../code/small T=$(mktemp -d) R=${RESULTS:-../results}
trap 'rm -r "$T"' EXIT
build() { cc -O2 -no-pie -fno-jump-tables -Wno-unused-function -I$S/c -I$S/asm -Wa,-I$S/asm -o "$T/$1" replay.c $S/c/*.c $2 -ldl; }
build replay $S/asm/machine_x86_64.S
