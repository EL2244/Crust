#!/bin/bash
# placed.sh CORE CPUS [SWEEPS [REGEX]]: prints rows of placed.tsv. Runs placed.c on the CPUs of the comma list CPUS, with the library built by
# gcc and by clang, for the lines below that match REGEX after the compiler's name. ML-KEM gets 16384 positions of the stack, 64 bytes
# apart, and ML-DSA 963, 1088 bytes apart. Up to eight positions that differ are then tried in ten new processes each. Where the controls
# show a smaller spread than was planted, the limit is raised in proportion.
set -e
cd "$(dirname "$0")"
core=$1 cpus=$(echo "$2" | tr , ' ') sweeps=${3:-500} tools=../../../../tools/ct code=../../code out=${OUT_DIR:-out}
k=$(echo $cpus | wc -w)
for cc in gcc clang; do while read -r build set op case stride; do
  echo $cc $build $set $op $case | grep -qE "${4:-.}" || continue
  [ -d $out/$cc ] || CC=$cc bash build.sh $out/$cc
  p=$out/$cc/placed-$build places=$((16384 / stride))
  $cc -O2 -w -no-pie -I$tools -I$code/include -I$code/c -I$code/tools $([ $build = plain ] || echo -DFASTPQ_TAINT) placed.c adapter.c $out/$cc/lib-$build/*.o -lm -o $p
  PYTHONPATH=$tools python3 -c 'import inputs, sys
t = bytearray(inputs.randoms(*sys.argv[1:4], 32, inputs.own("classes.py")))
if sys.argv[4] == "valid": t[9::(len(t) - 8) // 32] = bytes([1] * 32)
sys.stdout.buffer.write(t)' $set $op "$($p $set $op)" $case > $p.table
  rm -f "$p".out.*
  j=0
  for c in $cpus; do
    taskset -c $c $p $set $op $p.table $sweeps $((places * j / k)) $((places * (j + 1) / k)) $stride > $p.out.$j &
    j=$((j + 1))
  done
  for j in $(jobs -p); do wait $j; done
  for n in $(cat $p.out.* | awk '/^place/ && n++ < 8 { print $2 }'); do for i in $(seq 10); do
    taskset -c ${cpus%% *} $p $set $op $p.table $sweeps $n $((n + 1)) $stride | sed 's/^/again /'
  done; done | cat - $p.out.* | awk -F '\t' -v row="$core	$cc	$build $set $op${case/-/}" '
    $1 == "place" { n++; sum += $4; if ($4 > most) most = $4 } $1 == "all" { places += $2; limit += $3; time += $4; k++ }
    $1 == "again place" { a++ } $1 == "again all" { b++ } $1 == "control" { c++; found += $3 > 6; seen += $4; planted += $5 }
    END { sub("valid", ", valid ciphertexts", row)
          printf "%s\t%d\t%.0f\t%.1f\t%d\t%s\t%s\t%d\t%d\t%d of %d\t%.1f\t%.1f\n", row, places, time / k, limit / k * (seen < planted ? planted / seen : 1), n,
                 n ? sprintf("%.1f", sum / n) : "", n ? most : "", a, b, found, c, planted / c, seen / c }'
done << E
plain mlkem768 decaps - 1
plain mlkem768 decaps valid 1
plain mlkem768 decaps_prepared - 1
plain mlkem768 encaps - 1
marked mlkem768 keygen - 1
marked mldsa65 keygen - 17
marked mldsa65 sign_prepared_mu - 17
plain mldsa65 sign_s - 17
plain mldsa65 sign_hints - 17
E
done
