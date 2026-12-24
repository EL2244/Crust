#!/bin/bash
# run.sh: end-to-end tests of the tools on a small circuit file and an uncertified small shape.
# Run it after build.sh tests.
#
# Usage: tests/run.sh
#
# It prints one result per line, in this order:
#   the oracle vectors;
#   the counter census, on the circuit file and on three mutants of it;
#   the layout check, on the layout and on mutants of it;
#   cheating provers, judged by the full verifier program and by programs that each skip one check;
#   false carries in adder rows;
#   two further runs of check-hooks, in modes f and g.
# The exit status is that of the last check-hooks run.

# Dump the layout of the circuit file from the hook build of the verifier, with the variable $1 set, and check
# it against the circuit with layout_check.py, applying that script's mutant $2 (0: none). Prints pass or fault.
# XDUMP receives the expanded layout, and DEFS each word of each call as a sum of cells.
# The old dump is removed first, so that a run that writes none cannot pass on it.
# 65 and 3 are the circuit id and the rank, as in the shape string.
check_layout() {
  rm -f "$work/x"
  env $1 XDUMP=$work/x DEFS=$work/d bin/verifier-hooks $circuit $shape /dev/null 0 8 > /dev/null
  python3 tools/layout_check.py $circuit $work/x $work/d 65 3 $2 > /dev/null && echo pass || echo fault
}

# Build a verifier program into the file $1 with the hook build.
# Store in $1.pin the second field of what check-hooks prints for that program.
build_program() {
  bin/verifier-hooks $circuit $shape /dev/null 0 8 $1 > /dev/null
  bin/check-hooks $1 - | cut -d' ' -f2 > $1.pin
}

# Print what check-hooks, in mode r, says of the proofs under the program $1 and its pin.
verdict() {
  bin/check-hooks $1 $(cat $1.pin) r $proofs 0
}

# Print the first field of the verdict of each program that skips one check.
skipped_verdicts() {
  for i in ${!skipped_checks[@]}; do
    verdict $work/p$i | cut -d' ' -f1
  done
}

# Write proofs with cheat 18, with P0=$1 and PS=$4 and with the variable $2 set.
# $3 is passed as the prover's fourth argument.
cheat_rows() {
  env $2 CHEAT=18 P0=$1 PS=$4 bin/prover-hooks $circuit $shape $witness $3 $proofs > /dev/null
}

cd "$(dirname "$0")/.."
[ -x bin/check-hooks ] || { echo "run build.sh tests first" >&2; exit 1; }
ulimit -s 65536
# TOY lets the loader accept a shape that certified.h does not list.
export OMP_STACKSIZE=64M TOY=1 PYTHONDONTWRITEBYTECODE=1
work=bin/run
mkdir -p $work
circuit=$work/small.bin
witness=$work/small.wit
proofs=$work/proofs
# The shape string (its fields are explained in README.md) has 26 numbers and then, after ':', five network words.
# The eighth number is the circuit id 65, which the circuit file must carry.
# The fifth network word is the rank 3.
shape=6,6,3012,15,256,1500,4,65,5,7,1,0,0,0,4,4,3,4,1924,14,8,8,175,4,1,4:1,1,0,0,3

# Write the small circuit file and its witness.
python3 ../../shared/flat-proof/sample_circuit.py 30 65 3 4 $circuit $witness

# Oracle: the vectors printed by bin/oracle_vectors, checked by tests/oracle_check.py.
echo "oracle: $(bin/oracle_vectors | python3 tests/oracle_check.py)"

# Counter census: the separation check, which asks that no circuit makes a call in the proof's slice.
# It runs on the circuit file, and then on three circuits altered by tests/counter_mutant.py.
echo "census: $(python3 tools/counter_census.py $circuit | tail -1)"
for kind in prefix free wide; do
  python3 tests/counter_mutant.py $kind $circuit $work/mutant
  echo "census mutant $kind: $(python3 tools/counter_census.py $work/mutant | tail -1)"
done

# Layout check: first the layout as loaded.
# Then layout_check.py's mutants 1 to 12, each of which damages the dumped layout.
# Then loader mutants, which set one variable in the hook build where the other runs set A=1.
echo "layout: $(check_layout A=1 0)"
for m in {1..12}; do
  echo "layout mutant $m: $(check_layout A=1 $m)"
done
for var in RV=77 RV=223 CX=20,44,40 CX=21,45,33 GX=8 GX=24; do
  echo "loader mutant $var: $(check_layout $var 0)"
done

# Verifier programs: p has every check, and p0 to p7 are each built with SKIP naming one check to leave out.
skipped_checks=("claim on h" final "claim 2" "row z2" unit top root grind)
build_program $work/p
for i in ${!skipped_checks[@]}; do
  SKIP=${skipped_checks[$i]} build_program $work/p$i
done

# Cheating provers. Each entry is CHEAT:X:name.
# The prover runs with CHEAT and X set, and its proofs are judged by each program.
# Each line shows the name, the verdict of p, and then the first field of the verdicts of p0 to p7.
echo "cheat: records, wires accepted;" \
  "records accepted without the check on h, final, claim 2, row z2, unit, top, root, grind"
cheats=(
  0:0:honest 1:0:adder-sum 2:0:output-word 3:0:degree
  4:0:statement 4:1:statement,h 4:9:statement,h,h2
  5:0:false-witness 5:1:false-witness,h 5:9:false-witness,h,h2 5:7:false-witness,G,T 5:17:scaled-inverse
  6:0:false-sample 7:0:sample-A 8:0:sample-B 9:0:degree-A 10:0:degree-B
  11:0:false-G 12:0:false-y,T 13:0:false-z,T 14:0:inverse-hint
  15:0:paths-swapped 16:0:no-grinding 17:0:sent-state
)
for entry in "${cheats[@]}"; do
  IFS=: read cheat extra name <<< $entry
  CHEAT=$cheat X=$extra bin/prover-hooks $circuit $shape $witness 4 $proofs > /dev/null
  echo "$name: $(verdict $work/p);" $(skipped_verdicts)
done

# False carries: the outputs are marked unread (NU), so that only the adder constraints are false.
# Program q is built with NU set.
# Program z is built with ZB=0 as well, which the printed text calls these rows at weight 0.
export NU=0x700
build_program $work/q
cheat_rows 128 A=1 24 448
echo "false carry in 24 adder rows: $(verdict $work/q)"
ZB=0 build_program $work/z
cheat_rows 128 ZB=0 24 448
echo "the same with these rows at weight 0: $(verdict $work/z)"
unset NU

# A new prover run without CHEAT, then check-hooks in modes f and g under program p.
# Mode f's output is cut at its first '('.
bin/prover-hooks $circuit $shape $witness 1 $proofs > /dev/null
bin/check-hooks $work/p $(cat $work/p.pin) f $proofs 0 | cut -d'(' -f1
bin/check-hooks $work/p $(cat $work/p.pin) g $proofs 0 0 3
