#!/bin/bash
# all.sh OUT [quick|full] [GROUP...]: runs the tests in the folder OUT and writes one line for each (name | size | result) to OUT/results-x64.txt or results-a64.txt,
# and processor times to OUT/times-x64.txt or times-a64.txt. Binaries are those for the processor at hand. JOBS: tests side by side. Logs are in OUT/log.
# BC_JAR: bcprov.jar of Bouncy Castle, the second stock verifier. Groups: runs reference units parties coordinator ports rates leakage calls tools times.
# Builds and traces that OUT holds are kept. ROWS: a pattern for the names of the tests to run.
H=$(dirname "$(realpath "$0")"); M=$(dirname $H); mkdir -p "$1" || exit 2; O=$(realpath "$1"); MODE=${2:-quick}; shift 2; GROUPS_=" $* "; cd "$O" || exit 2; mkdir -p log line
A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); J=${JOBS:-$(nproc)}
export RUSTUP_TOOLCHAIN=$(cd "$H" && rustc --print sysroot)      # the release that machine/rust-toolchain.toml names, also in OUT
export H M O A PYTHONDONTWRITEBYTECODE=1 NUMBA_CACHE_DIR=$O/numba OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 ASAN_OPTIONS=detect_leaks=0 TRACES=$O/traces; ulimit -S -s 1000000
ASAN="LD_PRELOAD=$(gcc -print-file-name=libasan.so)"; P=python3
full() { [ $MODE = full ]; }; size() { full && echo $2 || echo $1; }; want() { [ "$GROUPS_" = "  " ] || [[ $GROUPS_ = *" $1 "* ]]; }
rm -f slots; mkfifo slots; exec 9<> slots; for ((i = 0; i < J; i++)); do echo >&9; done
job() { read -u 9; TAPE=${TAPES:+$TAPES/$(cksum <<< "$1" | cut -d" " -f1)} bash -o pipefail -c "$1" 9>&-; local e=$?; echo >&9; return $e; }
# row NAME SIZE COMMAND: the result is the status, the count of lines "ok" and the last line. TRIES: tests with deadlines can run again on a loaded machine.
row() { n=$((n + 1)); local f=$(printf %04d $n) e t k; [[ "$1 | $2" =~ $ROWS ]] || return; for ((t = 1; t <= ${TRIES:-1}; t++)); do job "T=$t; $3" > log/$f.$t 2>&1 < /dev/null; e=$?; [ $e = 0 ] && break; done; [ $e = 0 ] || t=$((t - 1))
  k=$(grep -c '^ok ' log/$f.$t); echo "$1 | $2 | $([ $e = 0 ] && echo pass || echo FAIL)$([ $t = 1 ] || echo " at try $t")$([ $k = 0 ] || echo ", $k cases")$(grep -v '^ok \|^$' log/$f.$t | tail -n ${LAST:-1} | sed "s|$O/||g; s|^|; |" | cut -c1-400 | tr -d '\n')" > line/$f; [ $e = 0 ] || echo "FAIL $1 | $2"; }
rows() { row "$@" & n=$((n + 1)); }      # side by side
stage() { tail -n 1 | grep -o "'\(phases\|disputes\|signed\|failed\|named\|claims\|wide\|FAILED\)': [0-9]*" | tr -d "':" | tr '\n' ',' | sed 's/,$/\n/; s/,/, /g'; }; export -f stage
sum() { awk -v w="$1" '{for (i = 2; i <= NF; i++) if ($i ~ "^" w) s += $(i - 1)} END {print s + 0, w}'; }; export -f sum

# ---- builds: c printed C, b binaries, c-rust printed Rust with checks, c-asan printed C under sanitizers, t calling programs on printed C
made() { [ -e $1 ] || job "$2"; }
{ made c "bash $H/build.sh c" && made c-rust "bash $H/variants.sh c rust"; } > log/c 2>&1 & made t "make -s -C $M/caller OUT=$O/t" > log/t 2>&1 &
made b "make -s -C $M/binary OUT=$O/b && cp -r $M/gen/rust b && L='-O2 -w -fPIC -fopenmp -shared -Ib/c -I$M/caller b/core.o b/batchcoord.o b/phase.o b/batch.o' && gcc \$L -o b/core.so && gcc \$L $H/thaw.c -o b/thaw.so" > log/b 2>&1 & wait
made c-asan "bash $H/variants.sh c asan" > log/asan 2>&1 & made ready "$P $H/ready.py c ready 3 1 5 3 2 5" > log/ready 2>&1 &
made blind "mkdir blind && cp -r c/c c/*.o c/lib.so c/inplace blind && cp -r $M/caller blind/s && sed -i 's/!publicTests(r, n, rep)/0/' blind/s/coord_rounds.h && gcc -O2 -w -fPIC -fopenmp -shared -Ic/c blind/s/coord.c c/core.o c/batchcoord.o -o blind/coord.so" > log/blind 2>&1 & wait
for f in c/lib.so c-rust/lib.so c-asan/lib.so b/thaw.so t/coord ready blind/coord.so; do [ -s $f ] || { echo "no $f"; exit 1; }; done
R7=ready:5,2,7,3,7; R25=ready:17,8,25,9,25

runs() { n=100
  rows "check/run.py, printed C" "24 phases" "mkdir k1; $P $M/check/run.py k1"; rows "check-phase/run.py, printed C" "10 phases" "mkdir k2; $P $M/check-phase/run.py k2"
  rows "check-batch/run.py, printed C" "7 batches" "mkdir k3; $P $M/check-batch/run.py k3"; rows "binary/check/run.py, binaries" "the three above, linked bytes, demo" "$P $M/binary/check/run.py k4"
  rows "adaptive/run.sh, printed C" "27 plays and a toy" "cp -r c k5; bash $H/adaptive/run.sh $M k5"; rows "adaptive/run.sh, binaries" "27 plays and a toy" "cp -r b k6; bash $H/adaptive/run.sh $M k6"; wait; }

reference() { n=200; local S="$P $M/ref/selftest.py" B x b; mkdir -p traces
  B=$(size "3of4-w4 2of6-gaps" "3of4-w4 2of6-gaps 5of7-w7 4of5-w5 3of7-w6 2of3-w3 6of8-w7 3of12-w9 3of9-w8 4of128-w5 2of6-w6")
  row "selftest.py kem" "5 keys" "$S kem"
  for x in 3of4 2of6 4of5 5of7 3of9 2of7; do rows "selftest.py, key generation" $x "$S $x"; done; wait
  for x in 3of4-3of7 5of7-2of3 2of6-6of8 3of9-2of7 3of4-3of12; do rows "selftest.py, resharing" $x "$S $x"; done; wait
  for x in starts firsts faults committees hears $(size "" shifts); do rows "selftest.py $x" - "$S $x"; done
  for x in $B; do ( row "selftest.py, batch and honest phases" $x "$S $x@honest"; for p in plays loaded phases; do rows "selftest.py $p" $x "$S $x@$p"; done
    case $x in 3of4-w4|2of6-gaps) rows "selftest.py nopair" $x "$S $x@nopair";; esac; wait ) & n=$((n + 5)); done; wait
  n=300; for b in c b c-rust c-asan; do x=; [ $b = c-asan ] && x=$ASAN
    rows "replay.py on $b" "all traces" "ls traces/pre-*.bin | $x xargs -P4 -n1 $P $H/replay.py $b > $b.replay && ls traces/*.bin | grep -v /pre- | $x xargs -P4 -n1 $P $H/replay.py $b >> $b.replay; e=\$?; cat $b.replay; echo \$(wc -l < $b.replay) traces, \$(sum calls < $b.replay); exit \$e"; done; wait
  for b in c b c-rust; do rows "edge/still.py on $b" "empty replies" "$P $H/edge/still.py $b traces/*@nopair.bin traces/2of6-gaps@p*.bin | tee still.$b; e=\$?; echo \$(sum empty < still.$b), \$(sum without < still.$b) a pair; exit \$e"
  done
  for b in c b; do for x in 2of6-gaps@honest 2of6-gaps@phases 3of4-w4@plays keygen-3of4 reshare-3of9-2of7; do rows "diffmut.py on $b, against the reference" $x "MOST=$(size 40 200) $P $H/diffmut.py $b traces/$x.bin 3 1 py | cut -d';' -f1"; done; done
  rows "edge/run.c, gcc -O1 against Rust; pycheck.py" "hear, starts, key runs" "bash $H/edge/changed.sh c e1 traces | tee e1.txt; echo \$(sum changed < e1.txt) calls on the reference, \$(sum differ < e1.txt); ! grep -q 'DIFFERS\|FAULT\|^differs' e1.txt"
  rows "mixed.py, reference parties with the coordinator in C" "3 of 4, 12 phases" "$P $H/mixed.py c/coord.so 0 12"; rows "mixed.py" "2 of 7, 6 phases" "$P $H/mixed.py c/coord.so 1 6"; wait; }

units() { n=400; local x b
  rows "edge/own.py, sanitizer" "procedures of the coordinator" "for x in phase batch; do gcc -O1 -w -fsanitize=address -I$M/gen-\$x $M/../../kit/drv/procs.c -o own.\$x; done; $P $H/edge/own.py ./own.phase ./own.batch"
  rows "kit/coordmath.py" "arithmetic, hashes and encodings of the coordinator" "$P $M/../../kit/coordmath.py $M km"
  rows "kit/lengths.py, coordinator under the sanitizer" "messages of wrong lengths in each round" "mkdir kl; cp c/lib.so kl; gcc -O1 -w -fPIC -fopenmp -shared -fsanitize=address -Ic/c -I$M/caller $H/thaw.c c/core.o c/batchcoord.o -o kl/coord.so && ASAN_OPTIONS=detect_leaks=0:quarantine_size_mb=4 LD_PRELOAD=$(gcc -print-file-name=libasan.so) $P $M/../../kit/lengths.py $M kl"
  rows "edge/units.py, gcc -O1" procedures "bash $M/../../kit/build.sh c d gcc-O1 && $P $H/edge/units.py c d/gcc-O1"
  rows "kem.py, printed ML-KEM in C and Rust against a stock library (and the vectors in ACVP, if set)" "$(size 100 1000) keys" "bash $M/../../kit/build.sh $M/gen dk gcc-O2 rust-O2 && $P $M/../../kit/kem.py $(size 100 1000) dk/gcc-O2 dk/rust-O2"
  rows "edge/folds.py, gcc -O2" "procedures of the batch check" "$P $H/edge/folds.py c $(size small)"; rows "edge/folds.py, sanitizers" "the same" "$ASAN $P $H/edge/folds.py c-asan $(size small)"
  for b in c b c-rust; do rows "edge/robust.py on $b" "$(size "small stores" "22 stores")" "$P -W ignore $H/edge/robust.py $b $(size small)"; done
  rows "edge/robust.py, sanitizers" "small stores" "$ASAN $P -W ignore $H/edge/robust.py c-asan small"
  full && rows "edge/slips.sh (control)" "30 slips" "bash $H/edge/slips.sh c slips | tee slips.txt; awk '/^[0-9]+:/ {z = / 0 (differences|bad)/; if (\$1 == \"0:\") c += !z; else if (z) u = u \" \" \$1; else s++} END {print s, \"seen, unseen:\" u; exit c || u != \"\"}' slips.txt"
  for x in '1 3 1 3 0 1' '2 6 1 6 1 0' '2 9 3 8 0 0' '8 25 5 21 23 0' $(size "" -); do [ "$x" = - ] && break; rows "edge/lone.py on c, b, c-rust, reference" "$x" "$P $H/edge/lone.py $x c b c-rust py | cut -d' ' -f7-11"; done
  full && for x in '16 64 7 64 3 0' '31 128 33 128 9 1' '33 100 16 100 99 2' '42 128 22 128 5 0' '1 127 63 3 0 1'; do rows "edge/lone.py on c, b, c-rust, reference" "$x" "$P $H/edge/lone.py $x c b c-rust py | cut -d' ' -f7-11"; done
  full && for x in '63 128 1 128 0 0' '1 128 1 128 2 1'; do rows "edge/lone.py on c, b, c-rust" "$x" "$P $H/edge/lone.py $x c b c-rust | cut -d' ' -f7-11"; done
  full && for x in '1 3 1 3 0 1' '1 127 63 3 0 1' '8 25 5 21 23 0' '42 128 22 128 5 0' '63 128 1 128 0 0'; do rows "edge/lone.py, sanitizers against c" "$x" "$ASAN $P $H/edge/lone.py $x c c-asan | cut -d' ' -f7-11"; done; wait; }

parties() { n=500; local b x k
  for b in c b; do
    rows "plays.py on $b" "3 of 5" "$P $H/plays.py $b a"; full && rows "plays.py on $b" "7 holders of 9" "$P $H/plays.py $b b"
    rows "plays2.py on $b" "3 of 5" "$P $H/plays2.py $b"; rows "heard.py on $b" "1,500 rounds" "$P $H/heard.py $b 1500"
    for x in 1 2 3; do rows "starts.py $x on $b" - "$P $H/starts.py $b $(size quick) $x"; done
    rows "used.py on $b" - "$P $H/used.py $b"; rows "erased.py on $b" - "$P $H/erased.py $b"; rows "blank.py on $b" "key runs" "$P $H/blank.py $b"
    rows "keys.py on $b" "3 of 5, $(size 5 40) runs" "$P $H/keys.py $b 3 1 5 $(size 5 40) > keys.$b && grep FAULT keys.$b && ! grep -q \"FAULT [A-Za-z]*', [1-9]\" keys.$b"
    full && rows "bent.py on $b" "changed replies under valid tags" "mkdir bent.$b; READY=bent.$b $P $H/bent.py $b"
    full && rows "columns.py on $b" "key generation, 2 of 5" "$P $H/columns.py $b key"
    full && rows "columns.py on $b" "batch, kappa 2" "$P $H/columns.py $b batch"
    full && for x in '5 2 4' '4 1 3'; do rows "columns.py on $b, coordinator without its tests" "batch, N kappa w = $x" "COORD=blind SIZE='$x' $P $H/columns.py $b batch"; done
  done
  rows "twice.sh" "a fault that skips a verdict" "bash $H/twice.sh c twice; e=\$?; echo \$(grep -o 'fault [0-9]\|[0-9]* calls, [^;]*' twice/log | tr '\n' ' '); exit \$e"
  x=; for k in quorum-65 quorum-87 chained-65; do [ $(realpath $M/../../$k/moulin) = $M ] || x="$x $M/../../$k/moulin f-$k"; done
  rows "foreign.py" "stored shares of the other parameter set and of chained-65" "set -- $x; bash \$1/tests/build.sh \$2 && bash \$3/tests/build.sh \$4 && $P $H/foreign.py c \$@"; wait; }

coordinator() { n=600; local b x k
  for b in c b; do
    for x in ready $R7 $(size "" $R25); do rows "stage.py, coordinator of $b against the reference" "$x" "CORE=$b/core.so $P $H/stage.py c $x s $(size 10 100) both | stage"; done
    full && rows "stage.py, coordinator of $b" "128 holders, f = 1" "CORE=$b/core.so $P $H/stage.py c ready:3,1,128,3,128 s 2 c | stage"
    rows "stage.py, coordinator of $b" "lists without a pair" "NOPAIR=1 CORE=$b/core.so $P $H/stage.py c $R7 s 8 both | stage"
    rows "stage.py, coordinator of $b" "beyond the premises" "WILD=1 CORE=$b/core.so $P $H/stage.py c $R7 s $(size 10 80) both | stage"
    full && rows "stage.py, coordinator of $b" "each kind of lie in 4 phases" "KINDS=4 CORE=$b/core.so $P $H/stage.py c $R7 s 0 both | tee kinds.$b; e=\$?; echo \$(grep -c ^control kinds.$b) kinds, never found: \$(grep ^control kinds.$b | grep -v 'named\|late\|claim' | cut -d' ' -f2,3 | tr '\n' ,); exit \$e"
    rows "heads.py on $b" - "$P $H/heads.py $b ready"
    for x in table framing pairs sets cells $(size "" "batch replay gaps phase glue gaplist"); do rows "judge.py $x on $b" "N = 7, f = 2" "STEP=1 $P $H/judge.py $b $x"; done
    full && rows "accuse.py on $b" "N = 8, f = 2" "$P $H/accuse.py $b | tee accuse.$b; e=\$?; head -1 accuse.$b; exit \$e"
    rows "copies.py on $b" "$(size 2 9) batches among ten" "$P $H/copies.py $b $(size 2 9)"
    full && for x in 5 7; do rows "beside.py on $b" "N = $x" "$P $H/beside.py $b $x"; done
    rows "flood.py on $b" "N = 128, f = 42" "$P $H/flood.py $b/coord.so 128 42 | cut -d' ' -f2-5"
  done
  rows "versus.py, binaries against printed C" "7 holders" "$P $H/versus.py b c $R7 1 | tee versus; e=\$?; echo \$(wc -l < versus) kinds; exit \$e"
  rows "versus.py, the same" "the last 7 of 9 parties" "$P $H/versus.py b c ready:5,2,9,3,7 1 | tee versus9; e=\$?; echo \$(wc -l < versus9) kinds; exit \$e"
  rows "ledger.py" "$(size 1000 30000) runs" "$P $H/ledger.py c $(size 1000 30000)"
  rows "fuzz/core.c, printed C under sanitizers against the binary" "7 holders" "TRACE=fz $P $H/stage.py c $R7 z 30 c > /dev/null && gcc -O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=all -fPIC -shared -I$M/gen-phase $M/caller/core.c -o fz.so &&
    gcc -O1 -g -w -fsanitize=address $H/fuzz/core.c -ldl -o fz.x && ./fz.x fz $(size 2 40) ./fz.so b/core.so"
  full && rows "fuzz/both.c, the same with guard pages, also for batches" "7 holders; N = 5" "bash $H/fuzz/both.sh c b $R7 fb 600"
  full && [ -z "$ROWS" ] || { wait; return; }
  ( cp -r c p1; job "bash $H/plants.sh p1" > log/p1 2>&1; rows "plants.sh 1 to 8 (control)" "judge.py framing" "PLANTS=8 $P $H/judge.py p1 framing"
    for k in 0 9 10 11 12 13 14 15 16; do rows "plants.sh $k (control)" "stage.py" "PLANT=$k KINDS=12 $P $H/stage.py p1 $R7 s 100 both > p1.$k 2>&1; e=\$?; [ \$e = 0 ] && echo unseen || echo seen; [ \$((e > 0)) = $((k > 0)) ]"; done
    for k in 17 18; do rows "plants.sh $k, a false blame is refused" "accuse.py" "PLANT=$k PLANTED=p1/coord.so $P $H/accuse.py c | grep planted"; done; wait ) & n=$((n + 12))
  ( cp -r c p2; job "IMG=$O/b bash $H/plants-coord.sh p2" > log/p2 2>&1; k=$n
    for x in table batch replay cells gaps phase framing glue gaplist pairs sets; do job "TRIES=8 $P $H/split.py sp-$x judge.py p2 $x && touch sp-$x/pass" > log/sp-$x 2>&1 & done
    job "TRIES=12 $P $H/split.py sp-versus versus.py p2 c $R7 3 && touch sp-versus/pass" > log/sp-versus 2>&1 & job "TRIES=12 $P $H/split.py sp-last versus.py p2 c ready:5,2,9,3,7 2 && touch sp-last/pass" > log/sp-last 2>&1 & wait
    row "plants-coord.sh 1 to 38, 52 to 60 (control)" "judge.py, versus.py" "s=\$(find sp-* -size +0 -name '[0-9]*' -printf '%f\n' | sort -nu | grep -x '[1-9]\|[12][0-9]\|3[0-8]\|5[2-9]\|60'); u=\$(echo \$(seq 1 60 | grep -vx '39\|4[0-9]\|5[01]' | grep -vxF \"\$s\")); r=\$(for k in \$u; do cat sp-*/tries | tr ' ' '\n' | grep -cx \$k; done); h=\$(cat sp-*/hung 2> /dev/null | wc -l); c=\$(ls sp-*/pass | wc -l)
      echo \$(echo \"\$s\" | wc -l) of 47 seen, unseen: \$u in \$r clones, \$h out of time, \$c of 13 runs pass without a plant; [ \"\$u \$h \$c\" = '2 12 33 0 13' ] && ! grep -qx 0 <<< \"\$r\"" ) & n=$((n + 1))
  cp -r c p3; job "SAN=-fsanitize=address IMG=$O/b bash $H/plants-coord.sh p3" > log/p3 2>&1
  for x in '5 1 2' '97 8 40' '128 8 56'; do row "large.py, coordinator under the address sanitizer, three short buffers as control at 97" "N f kappa = $x" "$([ "$x" = '97 8 40' ] && echo PLANTS=1) $ASAN $P $H/large.py b p3/coord.so $x"; done
  row "versus.py, the same" "128 holders, f = 42" "ONLY=- $ASAN $P $H/versus.py p3 b ready:85,42,128,85,128 2"; wait; }

ports() { n=800; local T=$M/honest/tests x
  rows "honest/tests/drive.py" "3 of 5" "PHASES=$(size 2 8) $P $T/drive.py c"
  full && for x in '3 1 7 3 5 a' '3 2 9 2 7 b'; do rows "honest/tests/false.py" "T f N kappa w = $x" "$P $T/false.py c $x"; done
  job "bash $T/mkcoord.sh c/c tie.so && $P $T/record2.py c rec2 2 6" > log/rec2 2>&1 & job "$P $H/record.py c rec1 3 1 5 3 5 2" > log/rec1 2>&1 & wait
  rows "honest/tests/tie.py" "two records" "$P $T/tie.py ./tie.so rec2 rec1.coord"; rows "honest/tests/planted.sh (control)" "10 changes, two records" "ONLY=batch bash $T/planted.sh ./tie.so rec2 rec1.coord | tee planted; grep -q 'not found \[\]' planted"; wait; }

rates() { n=850; local b k; export LAST=5
  for b in c b; do
    for k in $(seq $(size 1 4)); do job "$P $H/rates.py $b ra.$b.$k a$k 2 3 1 5 3 2 0" & job "$P $H/rates.py $b rb.$b.$k b$k 2 3 1 5 3 2 1" & done
    full && for k in $(seq 16); do job "$P $H/rates.py $b rc.$b.$k c$k 4 17 8 25 9 5 0" & done; wait
    row "rates.py on $b" "3 of 5" "$P $H/rates.py ra.$b.*"; row "rates.py on $b" "3 of 5, one faulty holder" "$P $H/rates.py rb.$b.*"
    full && row "rates.py on $b" "17 of 25" "$P $H/rates.py rc.$b.*"; done > log/rates 2>&1; }

leakage() { n=900; local C=$H/ct G=$M/gen I=$M/binary/gen/$A x; full || return
  for x in '0 key 3 1 5 2 5 key' '0,3,16 k8 3 1 17 8 16' '0,5,8 k3 3 2 9 3 8' '0 k1 2 1 3 1 3' '0 cut 3 1 5 2 5 cut'; do set -- $x; job "FULL=$1 $P $C/scen.py scen $2 $C/life.py c ${*:3}" > log/scen-$2 2>&1 & done
  job "$P -W ignore $C/scen.py scen one $H/edge/robust.py c" > log/scen-one 2>&1 & job "$P $C/scen.py scen hear $H/heard.py c 300" > log/scen-hear 2>&1 &
  job "FULL=0 $P $C/scen.py few k2 $C/life.py c 3 1 5 2 5; FULL=0 $P $C/scen.py few key $C/life.py c 3 1 5 2 5 key; $P $C/scen.py few cut $C/life.py c 3 1 5 2 5 cut" > log/scen-few 2>&1 & wait
  rows "ct/same.py, binary against printed C" "replies, reveals, both stores" "$P $C/same.py c b scen/*.sc"
  if [ $A = a64 ]; then rows "ct/arm.sh, binary: traces on other secrets, wide factors, residue; five planted leaks (control)" "short scenarios" "bash $C/arm.sh $I few arm | tee arm.txt; e=\$?; echo \$(grep -c ' trace same' arm.txt) scenarios with equal traces, \$(grep -c ' halves same' arm.txt) with equal halves, \$(awk '/ residue / {k += \$4; c += \$6} END {print k, \"of\", c, \"calls leave a trace\"}' arm.txt), \$(grep -c 'planted.* in [1-9]' arm.txt) of 5 plants shown; exit \$e"; wait; return; fi
  export IMG=$I; for x in image caller-gcc clang-O2 caller-rust; do
    LAST=2 rows "ct/run.sh, static pass and taint, $x" "all scenarios" "bash $C/run.sh $G scen ct1-$x --builds $x --methods static,shadow | tr -s ' ' | cut -c1-300"
    rows "ct/run.sh, traces on random secrets and on those of another party, $x" "short scenarios" "bash $C/run.sh $G few ct2-$x --builds $x --methods asm"
    rows "ct/run.sh, residue in stack and workspace, $x" "short scenarios" "bash $C/run.sh $G few ct4-$x --builds $x --methods residue | tee ct4-$x.txt; e=\$?; awk '/clean but for registers/ {k += \$(NF - 3); c += \$(NF - 1)} END {print c, \"calls clean; registers depend on secrets after\", k}' ct4-$x.txt; exit \$e"; done
  for x in image caller-gcc; do rows "ct/run.sh, wide factors, $x" "short scenarios" "CT_HALVES=1 VARY=3 bash $C/run.sh $G few ct5-$x --builds $x --methods halves"; done
  for x in caller-gcc clang-O2 caller-rust; do rows "ct/depth.sh, $x" "all scenarios" "bash $C/depth.sh $G scen ct6-$x $x | tee ct6-$x.txt; grep -q ' of ' ct6-$x.txt && ! grep -q OVER ct6-$x.txt"; done
  mkdir pl; PLANTS=none bash $C/plants.sh $G scen pl > /dev/null 2>&1
  for x in 0 99 31 32 33 34 35 36; do rows "ct/plants.sh $x (control)" "all scenarios" "PLANTS=$x bash $C/plants.sh $G scen pl | tee pl.$x | cut -c1-200; [ $x != 99 ] && grep -c LEAK pl.$x | sed 's/\$/ scenarios show a leak/'; case $x in 0) ! grep -q 'LEAK\|FAILED' pl.0;; 99) grep -q 'names 46 of 46' pl.99;; *) grep -q LEAK pl.$x;; esac"; done
  rows "ct/cmov.sh" "a sample" "bash $C/cmov.sh $O/cmov"
  rows "ct/run.sh, taint, Rust without the flag on conditional moves" "short scenarios" "bash $C/run.sh $G few ct7 --builds rust-O2 --methods shadow > ct7.txt; echo \$(grep -c LEAK ct7.txt) of \$(grep -c ' shadow ' ct7.txt) scenarios show a leak \$(grep -o 'secret branch: [a-z]*' ct7.txt | sort -u); ! grep -q FAILED ct7.txt"; wait; }

calls() { n=950; local K=$M/../../kit/calls x; full || [ "$GROUPS_" != "  " ] || return; [ -d calls ] || row "kit/calls/tapes.sh" "the tests on printed C again" "JOBS=$J bash $K/tapes.sh $M $O $MODE ' on c[ ,]|of c [|]|edge/run|versus|both|mixed|drive|false|adaptive.*printed' reference units parties coordinator ports runs | tail -n 6 | tr '\n' ' '"
  for x in 'C c gen/c gen' 'clang c gen/c gen' 'sanitizer c gen/c gen' 'Rust rust gen/rust gen' 'C c gen-caller gen-caller' 'sanitizer c gen-caller gen-caller' 'C c gen-phase gen-phase' 'sanitizer c gen-phase gen-phase' 'C c gen-batch gen-batch' 'sanitizer c gen-batch gen-batch'; do set -- $x
    rows "kit/calls/play.c, $4 in $1 against the binary" "calls of each kind in the tests" "CC=$([ $1 = clang ] && echo clang) bash $K/build.sh $2 $M/$3 play.$n $([ $1 = sanitizer ] && echo -fsanitize=address) && ./play.$n -e calls/$4.{lines,tape}"; done
  for x in gen/c gen-phase gen-batch; do rows "kit/calls/tables.py, answers.py, $x under the sanitizer against Rust" "tables, procedures" "$P $K/tables.py $M/$x/prog.c $M/gen/rust/src/lib.rs $M/gen/c/prog.c && gcc -O1 -w -fsanitize=address -I$M/$x $K/../drv/procs.c -o procs.$n && $P $K/answers.py ./procs.$n calls/procedures"; done; wait; }

tools() { n=1000; local b k; export TRIES=2; ulimit -S -s 8192
  for b in b t; do rows "demo.sh on $b" "3 of 4, then 2 of 4" "MOULIN_UNLOCKED=1 COORD_WAIT=30000 bash $M/caller/demo.sh $b demo.$b.\$T"
    rows "callertest.py on $b" - "$P $H/callertest.py $b st.$b.\$T"; rows "cuts.py on $b" - "$P $H/cuts.py $b cuts.$b.\$T"; rows "approvers.py on $b" "2 of 3" "$P $H/approvers.py $b approvers.$b.\$T"; done
  rows "pairs.py on b" "2 of 4" "$P $H/pairs.py b pairs.\$T"; rows "stream.py on b" - "$P $H/stream.py b stream.\$T > /dev/null"
  rows "texts.py, sanitizers" "$(size 3000 30000) texts" "$P $H/texts.py b texts.\$T $(size 3000 30000) | cut -c5-"; rows "marks.py" - "$P $H/marks.py marks.\$T"
  rows "kit/caller/checks.py, the tests of the calling program against a reference: printed C under sanitizers, binary" "$(size 4000 20000) cases" "$P $M/../../kit/caller/checks.py $M checks.\$T $(size 4000 20000) asan $A | cut -c5-"
  rows "binary/tests/spy.sh" "the demo" "bash $M/binary/tests/spy.sh spy.\$T"
  rows "kit/caller/parts.sh" "single functions" "bash $M/../../kit/caller/parts.sh $M b parts.\$T"
  rows "kit/caller/left.sh, secrets in memory at calls out" "the demo, callertest.py" "bash $M/../../kit/caller/left.sh $M b left.\$T | tail -n 1"
  rows "binary/tests/spy.sh, the binary of the tests of the calling program" "the demo" "OF=checks bash $M/binary/tests/spy.sh spyc.\$T"
  [ $A = a64 ] || rows "kit/caller/checks.py, taint under valgrind: gcc, clang, binary" "$(size 600 2000) cases" "$P $M/../../kit/caller/checks.py $M taint.\$T $(size 600 2000) gcc-taint clang-taint x64-taint | cut -c5-"
  [ $A = a64 ] || rows "the same (control)" "a comparison that stops early" "set +o pipefail; cp -r $M/gen-caller leak.\$T.p; sed -i 's/d |= .*/if (a[i] != b[i]) return 0;/' leak.\$T.p/prog.c; PRINT=$O/leak.\$T.p $P $M/../../kit/caller/checks.py $M leak.\$T 50 gcc-taint 2>&1 | grep -c 'depends on uninit'"
  rows "binary/tests/unwiped.sh (control)" "a binary that skips one wipe" "bash $M/binary/tests/unwiped.sh unwiped.\$T"; wait; full || return
  rows "wide.py on b" "17 of 25, eight liars" "$P $H/wide.py b wide.\$T | cut -c3-"; wait; rows "many.py on b" "85 of 128" "$P $H/many.py b many.\$T"; wait
  for k in 0 20 40 60 80 100 120 140; do rows "callerholes.py (control)" "holes $k to $((k + 19))" "$P $H/callerholes.py b holes.$k.\$T $k $((k + 20)) | grep -v \"key generation\""; done; wait; }
planted() { n=1050; local k; full || return; ulimit -S -s 8192
  cp -r c p4; job "IMG=$O/b bash $H/plants-coord.sh p4" > log/p4 2>&1; cp b/moulin b/lib.so b/image.o p4
  for k in 0 $(seq 39 51) 64 65; do job "export PLANT=$k REACH=$O/reach.$k; for t in 1 2 3; do $P $H/pairs.py p4 pl.$k.a\$t && $P $H/stream.py p4 pl.$k.b\$t && $P $H/callertest.py p4 pl.$k.c\$t && u+=. || s+=.; [ \$u. != ... ] || exit 0; [ \$s. != ... ] || break; done; touch pl.$k.seen" > log/pl.$k 2>&1 & done; wait
  row "plants-coord.sh 39 to 51, 64, 65 (control)" "pairs.py, stream.py, callertest.py; seen: fails in two runs of three" "u=\$(echo \$(for k in \$(seq 39 51) 64 65; do [ -e pl.\$k.seen ] || echo \$k; done)); echo \$(ls pl.??.seen | wc -l) of 15 seen, unseen: \$u, reached by \$(cat reach.0 reach.43 | tr ' ' '\n' | grep -cx 43) runs of the coordinator; [ ! -e pl.0.seen ] && [ \"\$u\" = 43 ]"; }

times() { n=1200; local x b; full || return
  for x in '3of5 3 1 5 3 5 2' '17of25 17 8 25 9 25 5' '17of17 17 8 25 9 17 1' '67of100 67 33 100 67 100 16'; do set -- $x; job "SHORT=1 THREADS=4 $P $H/record.py c $*" > log/rec-$1 2>&1 & done; wait
  for x in 3of5 17of25 17of17 67of100; do for b in c b; do job "SECS=60 $P $H/bench.py $b $x > time.$x.$b; $P $H/bench.py $b $x coord >> time.$x.$b" > log/bench.$x.$b 2>&1 & done; done; wait
  { lscpu | sed -n 's/^Model name: *//p'; cat time.*; } > times-$A.txt; row "record.py, bench.py" "four records on c and b" "echo \$(cat time.* | grep -c ' runs\$') of 8 replays equal; [ \$(cat time.* | grep -c ' runs\$') = 8 ]"; }

( for g in reference calls; do want $g && ( $g ); done ) & for g in leakage coordinator units parties runs ports rates; do want $g && $g & done; wait
want tools && { tools & planted & wait; }; want times && ( times )
{ echo "c: printed C (gcc -O2); b: binaries for $A; c-rust: printed Rust with checks; c-asan: printed C under sanitizers; t: calling programs on printed C. Mode: $MODE."; cat line/*; } > results-$A.txt
grep -c ' | pass' results-$A.txt; ! grep ' | FAIL' results-$A.txt
