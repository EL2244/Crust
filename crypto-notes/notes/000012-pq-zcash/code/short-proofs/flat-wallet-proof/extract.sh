#!/bin/bash
# extract.sh : the extractor of Corollary 3 on logged tables, and the simulator of Corollary 16(b), for one tree on the circuit of test.sh. Run test.sh one-tree first.
cd "$(dirname "$0")/work/one-tree" || exit 1; ulimit -s 65536; export OMP_STACKSIZE=64M LOG=log ORACLE=oracle VIEW=view; B=../../bin/one-tree; [ -x $B/prover_test ] || { echo "run test.sh one-tree first" >&2; exit 1; }; S=$(grep '^calls228-16748 ' ../../one-tree/shapes.txt | cut -d' ' -f2)
run(){ n=$1; shift; rm -f slots; p=$(env "$@" $B/prover_test c $S w 1 x | grep -o 'programmed calls.*\|refused.*'); v=$($B/verifier_test c $S x 0 8 | grep '^row false' | sed 's/row false: //; s/ [0-9a-f]*$//' | sort -u | paste -sd,)
  e=$(env "$@" $B/extractor c $S log view slots); [ -f slots ] && e="$e; $(python3 ../../one-tree/read_witness.py c dump defs slots x)"; echo "$n: $p; V ${v:+refuses: }${v:-accepts}; $e"; }
run honest SEED=1
run junk,700-columns-kept KEEP=700,1,1
run junk,621-columns-kept KEEP=621,1,1
run junk,620-columns-kept KEEP=620,1,1
run junk,700-columns-kept,positions-not-programmed KEEP=700,1,0
run other-codeword,700-columns-kept KEEP=700,2,1
run one-pole-in-a-mask-row POLES=1
run one-pole-in-a-data-row POLES=9
run three-poles POLES=1,9,20
run false-witness,h-adjusted CHEAT=6
run false-witness,h-adjusted,any-columns CHEAT=6 ANY=1
run control,any-columns-of-a-junk-table KEEP=700,1,1 ANY=1
run simulator SIM=1
unset ORACLE; echo "simulated proof, hash not programmed: V refuses:" $($B/verifier_test c $S x 0 8 | grep '^row false' | sed 's/row false: //; s/ [0-9a-f]*$//' | sort -u | paste -sd,)
rm -f log
