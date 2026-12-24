#!/bin/bash
# build.sh DIR "plan:bits:kind ..." : builds DIR/order from the generator's plans (kind 0 TWICE, 1 products, 2 squares, 3 STEP, 4 [k]P in SVE2)
d=$1; mkdir -p $d; DUMP=$d ${GEN:-go run ./gen} $d || exit 1; cp asm/abi.h asm/*.inc $d; o=
{ for p in $2; do IFS=: read n b k <<< $p; echo "extern uint32_t words$n[], plan${n}_start[], plan${n}_end[];"; done
  echo "static struct { int n, bits, kind; uint32_t *w, *s, *e; } plans[] = {"; for p in $2; do IFS=: read n b k <<< $p; echo "{$n, $b, $k, words$n, plan${n}_start, plan${n}_end},"; done; echo "{0}};"; } > $d/plans.h
for p in $2; do n=${p%%:*}; aarch64-linux-gnu-as -W -o $d/plan$n.o $d/plan$n.s; o="$o $d/plan$n.o"; done
aarch64-linux-gnu-gcc -O2 -static -w -D_DEFAULT_SOURCE -Ic -I$d -o $d/order tools/order64/search.c $(ls c/*.c | grep -v curve.c) $d/machine_aarch64.S $o -lm
