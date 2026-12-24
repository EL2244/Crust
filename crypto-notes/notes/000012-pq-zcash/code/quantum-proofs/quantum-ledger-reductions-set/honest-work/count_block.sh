#!/bin/bash
# bash count_block.sh > count_block.out : operations of the block prover and verifier, by phase, on simulated records
# It runs the prover's own build with a compiler that adds the counters to every object file.
set -eo pipefail; H=$(cd "$(dirname "$0")" && pwd); W=${OUT:-$H/build}; mkdir -p "$W/bin"; ulimit -s 262144
for c in gcc g++; do cat > "$W/bin/$c" <<E
#!/bin/bash
case " \$* " in *" -c "*) o=\${@: -1}; $(command -v $c) "\$@" -S -mstringop-strategy=libcall && python3 $H/opcount.py \$o \$o.s && $(command -v gcc) -c \$o.s -o \$o;; *) exec $(command -v $c) "\$@";; esac
E
chmod +x "$W/bin/$c"; done
# count SET ENTRY ROWS PAYMENTS
count(){ (cd "$W/$1"; ./program $3 p$3 > /dev/null; ./simulate $3 16 s$3 > /dev/null
  t=$(python3 "$H/program_sizes.py" $1 p$3); echo "$1, entry $2, $3 rows of blocks, $4 payments; $t"
  for g in "" 1; do t=$(env ${g:+GATES=1} THREADS=1 OMP_NUM_THREADS=1 ./block $2 -- p$3 s$3 $4 2>&1 | sed -n 's/^time: prover \([0-9.]*\) s.*verifier \([0-9.]*\) ms,[^;]*;/prover \1; verifier, in 10^6, \2;/p'); echo " $([ -z $g ] && echo words || echo gates) in 10^9:" $t; done); }
export ARCH="-march=icelake-server -mprefer-vector-width=512"   # a fixed target, so that the counts do not depend on the machine
for s in base w; do PATH=$W/bin:$PATH FLAGS="-I$H -include counting_clock.h" sh "$H/../../../shared/keccak-block-proof/build.sh" $s "$W/$s" 2> /dev/null; done
for r in 9 15 17 21; do count base base-16 $r 16; done
count w w-16 21 16; count base base-128 21 128; count w w-128 21 128
