#!/bin/bash
# all.sh OUT [quick|full] [GROUP...]: runs the tests in the folder OUT and writes one line for each (name | size | result) to OUT/results-x64.txt or results-a64.txt,
# and processor times to OUT/times-x64.txt or times-a64.txt. Binaries are those for the processor at hand. A second call on OUT repeats only what has not passed.
# Groups: runs reference changed units parties ports rates holes leakage calls tools times. ROWS: a pattern for the names of the tests to run. JOBS: tests side by side. BC_JAR: Bouncy Castle as a second verifier. ACVP: the folder of NIST's vectors for ML-KEM. Sizes are in sizes.sh.
H=$(dirname "$(realpath "$0")"); M=$(dirname $H); mkdir -p "$1" || exit 2; O=$(realpath "$1"); MODE=${2:-quick}; shift $(($# < 2 ? $# : 2)); WANT=" $* "; cd "$O" || exit 2; mkdir -p log line
A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); P=python3
export RUSTUP_TOOLCHAIN=$(cd "$H" && rustc --print sysroot)      # the release that machine/rust-toolchain.toml names, also in OUT
export H M O A PYTHONDONTWRITEBYTECODE=1 NUMBA_CACHE_DIR=$O/numba OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 ASAN_OPTIONS=detect_leaks=0 TRACES=$O/traces BC_OUT=$O/bc; ulimit -S -s 1000000
full() { [ $MODE = full ]; }; size() { full && echo $2 || echo $1; }; want() { [ "$WANT" = "  " ] || [[ $WANT = *" $1 "* ]]; }
. $H/sizes.sh
rm -f slots; mkfifo slots; exec 9<> slots; for ((i = 0; i < ${JOBS:-$(OMP_NUM_THREADS= nproc)}; i++)); do echo >&9; done
job() { read -u 9; TAPE=${TAPES:+$TAPES/$(cksum <<< "$1" | cut -d" " -f1)} bash -o pipefail -c "$1" 9>&-; local e=$?; echo >&9; return $e; }
# once NAME COMMAND: a step that other tests need
once() { [ -e log/$1.done ] || { job "$2" > log/$1 2>&1 < /dev/null && touch log/$1.done; }; }
# row NAME SIZE COMMAND: the result is the status and the last LAST lines. D names a folder that does not exist. TRIES: tests with deadlines can run again on a loaded machine.
row() { n=$((n + 1)); local f=$(printf %04d $n) e t; [[ "$1 | $2" =~ $ROWS ]] || return; grep -qs ' | pass' line/$f && return
  for ((t = 1; ; t++)); do rm -rf "w.$f"*; job "export D=w.$f; $3" > log/$f.$t 2>&1 < /dev/null; e=$?; [ $e = 0 ] || [ $t -ge ${TRIES:-1} ] && break; done
  echo "$1 | $2 | $([ $e = 0 ] && echo pass || echo FAIL)$([ $t = 1 ] || echo " at try $t")$(grep -v '^ok \|^$' log/$f.$t | tail -n ${LAST:-1} | sed "s|$O/||g; s|^|; |" | cut -c1-${WIDE:-400} | tr -d '\n')" > line/$f; [ $e != 0 ] && echo "FAIL $1 | $2" || rm -rf "w.$f"*; }
rows() { row "$@" & n=$((n + 1)); }      # side by side
sum() { awk -v w="$1" '{for (i = 2; i <= NF; i++) if ($i ~ "^" w) s += $(i - 1)} END {print s + 0, w}'; }
# versus 'BUILD...' ARGUMENTS: edge/run.c on each build; the outputs must be equal. rust and binary call the libraries c-rust and b.
versus() { local b x e=0; for b in $1; do x=$b; case $b in rust) L=c-rust; x=lib;; binary) L=b; x=lib;; esac; LIB=$O/$L/lib.so e/$x "${@:2}" > $D.$b || e=1; cmp $D.$b $D.${1%% *} || e=1; done
  ! grep -h 'FAULT\|DIFFERS' $D.* || e=1; tail -n 1 $D.${1%% *}; return $e; }
bouncy() { python3 -c "import sys; sys.path.insert(0, '$M/ref'); import stock; x = stock.bouncy([list(map(bytes.fromhex, l.split())) for f in sys.argv[1:] for l in open(f)]); print(sum(x), 'of', len(x), 'accepted'); sys.exit(not all(x))" "$@"; }
export -f sum versus bouncy

once c "bash $H/build.sh c" & once t "make -s -C $M/caller OUT=$O/t" & once b "make -s -C $M/binary OUT=$O/b && cp -r $M/gen/rust b" & wait
once rust "bash $H/variants.sh c rust" & once clang "bash $H/variants.sh c clang3" & once e "bash $H/edge/build.sh c e gcc-O2 clang-O2 asan lib" &
once other "bash $M/../../$OTHER/moulin/tests/build.sh other" & wait
for f in c t b rust clang e; do [ -e log/$f.done ] || { echo "no build: log/$f"; exit 1; }; done

runs() { n=100; local b
  rows "check/run.py, printed C" "two keys, resharing" "mkdir \$D; $P -I $M/check/run.py \$D"; TRIES=2 rows "binary/check/run.py, binary" "the same, linked bytes, demo" "mkdir \$D; $P -I $M/binary/check/run.py \$D"; wait; }

traces() { n=200; local x; mkdir -p traces; row "ref/selftest.py" kem "$P $M/ref/selftest.py kem"
  for x in $CASES; do rows "ref/selftest.py, key generation, batches, resharing" $x "$P $M/ref/selftest.py $x"; done; wait
  for x in $MORE; do rows "ref/selftest.py" $x "$P $M/ref/selftest.py $x"; done; wait; }

reference() { n=230; local b x
  for b in c b c-rust c-clang3; do rows "replay.py on $b" "all traces" "ls traces/*.bin | xargs -P4 -n1 $P $H/replay.py $b > \$D; e=\$?; cat \$D; echo \$(wc -l < \$D) traces, \$(sum calls < \$D); exit \$e"; done
  rows "edge/run.c, sanitizers" "traces up to 15 parties" "for x in \$(ls traces/*.bin | grep -v of25); do e/asan \$x 0 0 >> \$D || exit 1; done; echo \$(grep -c ^end \$D) traces, \$(sum true < \$D) calls, \$(sum differ < \$D)"
  for x in $(size 0 "0 1"); do rows "mixed.py, parties of the reference with the coordinator in C" "case $x" "$P $H/mixed.py c/coord.so $x"; done
  [ -z "$EMPTY" ] || for b in c b; do rows "edge/empty.py on $b" $EMPTY "$P $H/edge/empty.py $b traces/$EMPTY.bin"; done; wait; }

changed() { n=300; local b x k
  for x in $(size "$KEYS" "$KEYS $BATCHES"); do rows "edge/run.c, changed calls: gcc -O2, clang -O2, Rust with checks, binary" $x "versus 'gcc-O2 clang-O2 rust binary' traces/$x.bin $(size 2 4) 1 5"
    rows "edge/run.c, changed calls: gcc -O2, sanitizers" $x "versus 'gcc-O2 asan' traces/$x.bin 2 2 1"
    rows "edge/pycheck.py, changed calls against the reference" $x "DEEP=2 DUMP=\$D.dump e/gcc-O2 traces/$x.bin 1 3 1 > /dev/null && $P $H/edge/pycheck.py \$D.dump"
    for b in c b; do rows "diffmut.py on $b, against the reference" $x "ONLINE=$([[ $KEYS = *$x* ]] || echo 1) $P $H/diffmut.py $b traces/$x.bin 1 1 py | cut -d';' -f1"; done; done
  while read x; do rows "edge/run.c, one ready store: gcc -O2, Rust with checks, binary" "m f K position void fill = $x" "SYN='$x' versus 'gcc-O2 rust binary' - 3 1"; full || break; done <<< "$STORES"
  full && [ -z "$ROWS" ] || { wait; return; }
  ( once hostile "bash $H/edge/hostile.sh build c hostile && bash $H/edge/build.sh hostile hostile gcc-O2 lib"
    for x in ${KEYS%% *} ${BATCHES%% *}; do for k in 69 70 73 75 76 79 80 90; do rows "edge/hostile.sh, answers under label $k by four patterns: gcc -O2, Rust with checks" $x "export LABELS=$k; for b in gcc-O2 lib; do bash $H/edge/hostile.sh run hostile \$b traces/$x.bin > \$D.\$b; done
      echo \$(grep -c ' state ' \$D.lib) calls, \$(awk '/^oracle/ {n++; next} {h[n] = h[n] \$0} END {for (i in h) u[h[i]]; print length(u)}' \$D.lib) distinct runs; cmp \$D.* && [ \$(grep -c ^end \$D.lib) = 4 ] && ! grep FAULT \$D.*"; done; done; wait ) & n=$((n + 16))
  ( once rec25 "THREADS=4 $P $H/record.py c rec25 $REC25"; row "edge/run.c, a recorded party: gcc -O2, Rust with checks, binary, sanitizers" "17 of 25" "$P $H/edge/torec.py rec25 rec25.bin && versus 'gcc-O2 rust binary asan' rec25.bin 0 0" ) & wait; }

units() { n=400; local b
  rows "kit/coordmath.py" "arithmetic, hashes and encodings of the coordinator" "$P $M/../../kit/coordmath.py $M \$D"
  rows "kit/lengths.py, coordinator under the sanitizer" "messages of wrong lengths in each round" "mkdir \$D; cp c/lib.so \$D; gcc -O1 -w -fPIC -fopenmp -shared -fsanitize=address -Ic/c $M/caller/coord.c -o \$D/coord.so && ASAN_OPTIONS=detect_leaks=0:quarantine_size_mb=4 LD_PRELOAD=$(gcc -print-file-name=libasan.so) $P $M/../../kit/lengths.py $M \$D"
  for b in gcc-O1 $(size "" "rust-checked clang-san"); do rows "edge/units.py, $b" "procedures at the borders of their contracts" "bash $M/../../kit/build.sh c \$D $b && $P $H/edge/units.py c \$D/$b"; done
  rows "kit/kem.py, printed ML-KEM in C and Rust against the cryptography package${ACVP:+ and the vectors of NIST}" "$(size 100 1000) keys" "bash $M/../../kit/build.sh c \$D gcc-O2 rust-O2 && $P $M/../../kit/kem.py $(size 100 1000) \$D/gcc-O2 \$D/rust-O2"
  full && rows "edge/slips.sh (control)" "slips at borders" "bash $H/edge/slips.sh c \$D"; wait; }

parties() { n=500; local b x
  for b in c b; do
    for x in 1 2 3; do rows "plays.py on $b" "part $x" "$P $H/plays.py $b $(size quick) $x"; done
    for x in $JUDGE; do rows "judge.py on $b" "3 of 7, kappa $x" "KAP=$x STEP=$(size 8 1) RACE=$(size 1 3) OMP_NUM_THREADS=4 $P $H/judge.py $b"; done
    rows "stale.py on $b" "used stores, other arrays" "$P $H/stale.py $b"; rows "erased.py on $b" "two batches" "$P $H/erased.py $b"; rows "blank.py on $b" "key runs" "$P $H/blank.py $b"
    rows "plays2.py on $b" "false conversions; against $OTHER" "WTESTS=$M/../../$OTHER/moulin/tests $P $H/plays2.py $b other"
    LAST=2 rows "keys.py on $b" "3 of 3, $(size 10 400) keys" "$P $H/keys.py $b 3 1 3 $(size 10 400) a"
    [ -z "$BADKEY" ] || rows "keys.py on $b, a key that fails its test" "run $BADKEY" "START=$BADKEY $P $H/keys.py $b 3 1 3 1 a | grep 'stops.* files 0 '"; done; wait; }

ports() { n=600; local T=$M/honest/tests x r=
  once tie "bash $T/mkcoord.sh c tie.so" & while read x; do set -- $x; r="$r $1"; once $1 "$P $M/$2 c ${1%.coord} ${*:3}" & done <<< "$RECORDS"; wait
  for x in $r; do rows "honest/tests/tie.py, the coordinator in C against the port of its Lean function" $x "$P $T/tie.py ./tie.so $x"; full || break; done
  full && rows "honest/tests/planted.sh (control)" "changes of the port" "bash $T/planted.sh $O/tie.so '$PLANTED' \$D"; wait; }

rates() { n=700; local x k; full || return; export WIDE=900
  { while read x; do set -- $x; for k in $(seq $5); do once bits.$3.$k "OUTJSON=bits.$3.$k SIGS=sigs.$3.$k $P $H/bits.py b $1 $2 $3 $4 $1 3 $k" & done; done <<< "$BITS"; }
  [ -z "$SIM" ] || { once sim "$P $H/rates/sim.py sim 1 $SIM" & for k in $(seq $KEYS25); do once run25.$k "$P $H/rates/run.py b run25.$k key$k 3" & done; }
  for x in 1 8 33; do for k in $(seq 12); do once hints.$x.$k "$P $M/ref/hints.py 100 $k $x 16" & done; done
  [ -z "$MARGINS" ] || rows "ref/margins.py, responses over the cap on hints by offsets and margin (simulated)" "440 nonces, f = 8" "$P $M/ref/margins.py 440 1"; wait
  { while read x; do set -- $x; LAST=11 rows "bits.py, bitsum.py on b, values read from the shares" "$1 of $3, kappa $4, $(($5 * 3)) batches on $5 keys" "$P $H/bitsum.py bits.$3.?"; done <<< "$BITS"; }
  for x in 1 8 33; do rows "ref/hints.py, responses over the cap on hints (simulated)" "f = $x, 12 keys, 8,192 offsets" "cat log/hints.$x.[0-9]* | awk '{a += \$6; b += \$8; c += \$11} END {print a, \"of\", b, \"over;\", c, \"lists without a pair\"; exit b == 0}'"; done
  [ -z "$SIM" ] || { LAST=30 rows "rates/run.py, stats.py on b, against the simulation" "17 of 25, kappa 5, $((KEYS25 * 3)) batches on $KEYS25 keys" "$P $H/rates/stats.py sim run25.?*"
    LAST=30 rows "rates/sim.py, stats.py" "keys, batches = $SIM" "$P $H/rates/stats.py sim"; }
  [ -z "$BC_JAR" ] || rows "Bouncy Castle on the signatures of these runs" - "bouncy sigs.*"; wait; }

holes() { n=800; local x y k j m ended='ended() { for x in log/$1.*; do [ -e ${x%.done}.done ] || return 1; done; }; ended'; full || return; export SECS=${SECS:-1500}
  for m in holes mutants; do ( once $m "cp -r c $m && $P $H/plant.py $m ${m#holes} && gcc -O1 -w -fPIC -shared -I$m/c $H/lib.c -o $m/lib.so && $P $H/hunt.py $m"; j="$P $H/hunt.py $m"
    for x in $KEYS $BATCHES $LARGE; do for k in 0 1 4 8; do once $m.1.$x.$k "WHO=$k $j replay:$x" & done; done; wait
    for x in $KEYS $BATCHES; do y=$([[ $KEYS = *$x* ]] && echo "60 WHO=0,-1" || echo 12); for k in 1 8 15 22 29 36; do once $m.2.$x.$k "CALLS=$k,$((k + 7)),$y STARTS=${k%%[2-9]*} $j changed:$x" & once $m.3.$x.$k "FORGE=1 CALLS=$k,$((k + 7)),$y $j changed:$x" & done; done; wait
    for x in $BATCHES; do once $m.4.$x "$j single:$x" & for k in $AIMS; do once $m.5.$x.$k "$j ${k/aim/aim:$x}" & done
      for k in 0 1 2 3 4 5; do once $m.6.$x.$k "MOD=$k,6 DONE=$m/done.$k $j rest:$x" & done; done; wait ) & done; wait
  WIDE=900 rows "plant.py, hunt.py: holes planted in the printed C (control)" "honest, changed and forged calls, up to $SECS s a job" "$ended holes && $P $H/hunt.py holes table | awk '{s = \$2 == \"replay\" || \$2 == \"changed\"; a += \$2 == \"replay\"; b += \$2 == \"changed\"; if (!s) u = u \" \" \$NF} END {print a + b, \"of\", NR, \"seen (honest calls\", a \", changed or forged calls\", b \"); unseen:\" u}'"
  WIDE=1500 rows "plant.py, hunt.py: mutants of tests and guards (control)" "the same" "$ended mutants && $P $H/hunt.py mutants table | awk -F' [|] ' 'NF > 2 {n++; if (\$1 ~ /replay|changed/) s++; else {split(\$2, x, \" \"); u[x[1]]++}} END {printf \"%d of %d seen; unseen by procedure:\", s, n; for (k in u) printf \" %s %d\", k, u[k]; print \"\"}'"; wait; }

leakage() { n=900; local C=$H/ct G=$M/gen I=$M/binary/gen/$A b x k; full || return
  once scen "$P $C/scen.py c scen" & once low "mkdir low.g && cp -r $G/c $G/rust low.g && sed -i '$LOWER' low.g/c/prog.c && ! cmp -s $G/c/prog.c low.g/c/prog.c && bash $H/build.sh low low.g && $P $C/scen.py low low.scen $LOWSCEN" & wait
  x="$(ls scen | wc -l) lives, $(sum calls < log/scen), $(sum side < log/scen) calls"
  [ $A = x64 ] || { LAST=45 WIDE=120 row "ct/arm.sh, binary: traces on other secrets, factors, residue, five planted leaks" "$x" "bash $C/arm.sh $I scen \$D"; return; }
  # brief: findings, blocks that ran, calls compared, calls that leave registers, and the count of results
  brief() { awk '/LEAK|FAILED|DIFFERENT|MISSED/ {print} $3 == "cover" {s = $4 " of " $6 " blocks ran; "} $3 == "halves" {c += $6} $3 == "residue" {a += $9; b += $11}
    END {print s (c ? c " calls compared; " : "") (b ? "registers differ after " a " of " b " calls; " : "") $0}'; }; export -f brief; export IMG=$I
  for b in image caller-gcc caller-rust clang-O2; do rows "ct/run.sh on $b: static, byte taint" "$x" "bash $C/run.sh $G scen \$D --builds $b --methods static,shadow --limit 9000 | tee \$D.log | brief"; done
  for b in image caller-gcc; do rows "ct/run.sh on $b: traces on other secrets, wide factors and shift amounts" "${x%,*}" "CT_HALVES=1 NOSIDE=1 VARY=3 bash $C/run.sh $G scen \$D --builds $b --methods halves --limit 9000 | tee \$D.log | brief"; done
  for b in image caller-gcc caller-rust; do rows "ct/run.sh on $b: residue in stack, workspace, public store and registers" "${x%,*}" "NOSIDE=1 bash $C/run.sh $G scen \$D --builds $b --methods residue --runs 2 --limit 9000 | tee \$D.log | brief"; done
  rows "ct/run.sh on caller-gcc: byte taint with the filter on challenges lowered, so that phases end without one" "$(sum calls < log/low), $(sum side < log/low) calls" "bash $C/run.sh low.g low.scen \$D --builds caller-gcc --methods shadow --limit 9000 | tee \$D.log | brief"
  for b in caller-gcc clang-O2 caller-rust; do rows "ct/depth.sh on $b: stack reached by each entry, of the bytes wiped" "$x" "bash $C/depth.sh $G scen \$D $b | tee \$D.out && ! grep -q OVER \$D.out"; done
  for b in clang-O3-v3 gcc-O3-v3; do rows "ct/depth.sh on $b, reported only (OVER: beyond the wipe)" "$x" "bash $C/depth.sh $G scen \$D $b"; done
  [ ! -e $C/cmov.sh ] || rows "ct/cmov.sh, the flags of cargo" "one sample and a control" "bash $C/cmov.sh \$D"
  for k in $(seq 0 $LEAKS); do once plant.$k "bash $C/plants.sh $([ $k = 5 ] && echo low.g low.scen || echo $G scen) plant.$k $k" & done; wait
  row "ct/plants.sh (control)" "$LEAKS leaks planted in the printed C, gcc -O2" "u=; for k in \$(seq $LEAKS); do grep -q LEAK log/plant.\$k || u=\"\$u \$k\"; done; echo $LEAKS leaks, unseen:\${u:- none}; [ -z \"\$u\" ] && grep -q clean log/plant.0 && ! grep 'LEAK\|FAILED' log/plant.0"; }

calls() { n=950; local K=$M/../../kit/calls x; full || [ "$GROUPS_" != "  " ] || return; row "kit/calls/tapes.sh" "the tests on printed C again" "[ -d calls ] || bash $K/tapes.sh $M $O $MODE '(replay|diffmut|plays2?|stale|erased|blank|keys).py on c[ ,]|corruption on c|pycheck|run.c, (changed calls: gcc -O2, clang|one ready)|mixed' reference changed parties ports runs | tail -n 4 | tr '\n' ' '"
  for x in 'C c gen/c gen' 'clang c gen/c gen' 'sanitizer c gen/c gen' 'Rust rust gen/rust gen' 'C c gen-caller gen-caller' 'sanitizer c gen-caller gen-caller'; do set -- $x
    rows "kit/calls/play.c, $4 in $1 against the binary" "calls of each kind in the tests" "CC=$([ $1 = clang ] && echo clang) bash $K/build.sh $2 $M/$3 play.$n $([ $1 = sanitizer ] && echo -fsanitize=address) && ./play.$n -e calls/$4.{lines,tape}"; done
  for x in gen/c; do rows "kit/calls/tables.py, answers.py, $x under the sanitizer against Rust" "tables, procedures" "$P $K/tables.py $M/$x/prog.c $M/gen/rust/src/lib.rs $M/gen/c/prog.c && gcc -O1 -w -fsanitize=address -I$M/$x $K/../drv/procs.c -o procs.$n && $P $K/answers.py ./procs.$n calls/procedures"; done; wait; }

tools() { n=1000; local b; export TRIES=2; ulimit -S -s 8192
  for b in b t; do rows "caller/demo.sh on $b" "key, resharing, retiring" "MOULIN_UNLOCKED=1 bash $M/caller/demo.sh $b \$D | tee \$D.out && [ \$(grep -c ' pass the stock verifier' \$D.out) = 2 ]"
    rows "callertest.py on $b" - "$P $H/callertest.py $b \$D"; rows "faults.py on $b" - "$P $H/faults.py $b \$D"; rows "cuts.py on $b" - "$P $H/cuts.py $b \$D"; rows "many.py on $b" "3 of 5" "$P $H/many.py $b \$D 3 1 5 32 2 3"; done
  rows "marks.py" "two marks" "$P $H/marks.py \$D"; rows "marks.py" "against $OTHER" "make -s -C $M/../../$OTHER/moulin/caller OUT=$O/\$D.o && $P $H/marks.py \$D t \$D.o"
  rows "kit/caller/checks.py, the tests of the calling program against a reference: printed C under sanitizers, binary" "$(size 4000 20000) cases" "$P $M/../../kit/caller/checks.py $M \$D $(size 4000 20000) asan $A | cut -c5-"
  rows "binary/tests/spy.sh, entries, callbacks and returns of the binary" "the demo" "bash $M/binary/tests/spy.sh \$D"
  rows "kit/caller/parts.sh" "single functions" "bash $M/../../kit/caller/parts.sh $M b \$D"
  rows "kit/caller/left.sh, secrets in memory at calls out" "the demo, callertest.py" "bash $M/../../kit/caller/left.sh $M b \$D | tail -n 1"
  rows "binary/tests/spy.sh, the binary of the tests of the calling program" "the demo" "OF=checks bash $M/binary/tests/spy.sh \$D"
  [ $A = a64 ] || rows "kit/caller/checks.py, taint under valgrind: gcc, clang, binary" "$(size 600 2000) cases" "$P $M/../../kit/caller/checks.py $M \$D $(size 600 2000) gcc-taint clang-taint x64-taint | cut -c5-"
  [ $A = a64 ] || rows "the same (control)" "a comparison that stops early" "set +o pipefail; cp -r $M/gen-caller \$D.p; sed -i 's/d |= .*/if (a[i] != b[i]) return 0;/' \$D.p/prog.c; PRINT=$O/\$D.p $P $M/../../kit/caller/checks.py $M \$D 50 gcc-taint 2>&1 | grep -c 'depends on uninit'"
  rows "binary/tests/spy.sh (control)" "a binary whose last wipe is cut short" "bash $M/binary/tests/unwiped.sh \$D"; wait; full || return
  for b in 0 5 10 15 20 25; do rows "callerholes.py (control)" "holes $b to $((b + 4))" "$P $H/callerholes.py t \$D $b $((b + 5))"; done; wait; }

times() { n=1100; local x b k=0; full || return
  while read x; do set -- $x; once time.$1 "THREADS=4 $P $H/record.py c time.$1 ${*:2}" & done <<< "$TIMES"; wait
  while read x; do set -- $x; for b in c c-clang3 b; do k=$((k + 1)); once bench.$1.$b "SECS=90 $P $H/bench.py $b time.$1" & done; done <<< "$TIMES"; wait
  while read x; do set -- $x; once bench.$1.r1 "$P $H/bench.py c time.$1 coord"; once bench.$1.r8 "OMP_NUM_THREADS=8 $P $H/bench.py c time.$1 coord"; done <<< "$TIMES"
  { echo "$(lscpu | sed -n 's/^Model name: *//p'); $(gcc --version | head -1); $(clang --version | head -1)"; cat $(ls log/bench.* | grep -v done) | sed 's/ time\./ /'; } > times-$A.txt
  row "record.py, bench.py on c, c-clang3, b" "$((k / 3)) recorded runs" "k=\$(grep -c ' runs\$' times-$A.txt); echo \$k of $k replays equal; [ \$k = $k ]"; }

( { want reference || want changed || want holes; } && traces; for g in reference changed holes calls; do want $g && $g & done; wait ) &
for g in leakage rates units parties runs ports; do want $g && $g & done; wait
for g in tools times; do want $g && ( $g ); done
{ echo "c: printed C, gcc -O2; b: binary for $A, with the coordinator in C; c-rust: printed Rust with checks; c-clang3: clang -O3; t: calling programs on printed C. Mode: $MODE."; cat line/*; } > results-$A.txt
grep -c ' | pass' results-$A.txt; ! grep ' | FAIL' results-$A.txt
