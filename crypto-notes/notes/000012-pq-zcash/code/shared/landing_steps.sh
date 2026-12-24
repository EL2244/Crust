#!/bin/bash
# Runs the generated assembly for x86-64 under the rules of IBT and of a shadow stack, step by step (tools/ct/landing).
# The self-test of that tool has the controls for returns. Needs AVX-512 and GFNI.
set -e -o pipefail
cd "$(dirname "$0")"; kit=$(dirname "$(realpath ../../check.sh)")/../../tools/ct; work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
make -s -C "$kit/landing" OUT="$work"
step() { python3 "$kit/landing/landing.py" step --program --build "$work" -- "$@" | sed -E "s|$work/||; s/0x[0-9a-f]+//g"; }
python3 -c 'import landing_pads as l; print(l.statement("terminal-common/blake2b_wide.h"), l.statement("terminal-layers/keccak_wide.h"))' > "$work/wide.s"
for behind in 0 4; do cat landing_steps.c <(echo '__asm__(".include \"wide.s\"");') | gcc -O1 -fcf-protection -Wa,-I"$work" -DBEHIND=$behind -xc - -o "$work/wide$behind"; done
echo "the wide hash routines"; step "$work/wide0"
echo "control: entered behind the pad"; step "$work/wide4" && exit 1
cp -r ../recursion/low-degree-oracle-pcd/gate "$work"; bash "$work/gate/build.sh"
echo "a test of the round kernels"; step "$work/gate/test" 5 108 24 3 1 0 2
