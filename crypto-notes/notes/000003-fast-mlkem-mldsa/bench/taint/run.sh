#!/bin/bash
# run.sh OUT CORE [TEST..]: prints lines of ../results/taint.tsv for gcc and clang (CFLAGS: one option, by default -O2). A TEST is steptaint, valgrind or scan of tools/ct, or residue
# (by default those of this architecture). It covers the targets that it executes, or TARGETS (numbers of fastpq.h). Builds in OUT are reused.
here=$(cd "$(dirname "$0")" && pwd); tools=$here/../../../../tools/ct; [ $# -ge 2 ] && mkdir -p "$1" && out=$(cd "$1" && pwd) || { sed -n 2,3p "$0"; exit 2; }; core=$2; shift 2
has() { grep -qw $1 /proc/cpuinfo; }
case $(uname -m) in
x86_64) tests=${*:-steptaint valgrind scan residue} here_run="0 $(! has avx2 || echo 1) $(! has avx512vl || echo 2) $(! has avx512_vbmi2 || echo 3 7)" ;;
*) tests=${*:-valgrind scan residue} here_run="0 4 $(! has sha3 || echo 5 6 8)" ;;
esac
options=(--inputs $here/../ct/classes.py --accept $here/accept.txt --workers ${JOBS:-4})
names=(portable avx2 avx512y avx512 neon sha3 apple zen v2)
all='marked| sha3 |mlkem' # the other operations of plain branch on values that have marks
tally() { # build < output of a test
  awk -v test=$test -v core="$core" -v build="$cc $($cc -dumpversion | cut -d. -f1) $1" 'BEGIN { OFS = "\t"; split("portable avx2 avx512y avx512 neon sha3 apple zen v2", name) }
    /^(ok|FAIL) / { t = $2 == "cpu" ? name[$3 % 256 + 1] : $2 ~ /[+]/ ? substr($2, index($2, "-") + 1, index($2, "+") - index($2, "-") - 1) ", left behind" : substr($2, index($2, "-") + 1); if (!(t in n)) order[++k] = t
                    if ($4 ~ /^control/) c[t]++; else n[t]++; bad[t] += $1 == "FAIL"; if ($6 ~ /^instr/) steps[t] += $5 }
    END { for (i = 1; i <= k; i++) { print test, core, build, order[i], n[order[i]], c[order[i]] + 0, bad[order[i]], steps[order[i]]; wrong += bad[order[i]] + !n[order[i]] }; exit wrong || !k }' || status=1
}
run() { python3 $tools/"$@" | tee $out/last; grep -qE '^[0-9]+ operations,' $out/last || echo "FAIL $test-$t the tool stopped"; }
control() { # adapter[+option] calls regex report tool..: the tool has to make this report on each of these calls
  local at=$b/0/${1%+*}.so:$t; [ $1 = ${1%+*} ] || at=$at+${1#*+}
  python3 $tools/"${@:5}" $at --only "$3" "${options[@]}" | awk -v name=$1 -v calls=$2 -v report="^ +($4)" -v lib=$test-${names[t]} '
    /^(ok|FAIL) / { call[++n] = $3 " " $4 } $0 ~ report { seen[n] = 1 }
    END { for (i = 1; i <= (n > calls ? n : calls); i++) print seen[i] && i <= calls ? "ok" : "FAIL", lib, name, "control", call[i] }'
}
controls() { # tool..: a withheld mark, and branches on secrets planted in the library
  control withheld+omega 3 'mldsa.. sign_refusals' branch "$@"; control withheld+rho 6 ' keygen\b' 'branch|address|value' "$@"
  control planted-marked 3 'mldsa.. keygen\b' branch "$@"; control planted-plain 14 'caps|sha3_256|shake128' branch "$@"
}
for cc in gcc clang; do
  b=$out/$cc$CFLAGS; [ -e $b/7/planted-marked.so ] || CC=$cc bash $here/../ct/build.sh $b taint || exit 2
  for test in $tests; do
    case $test in
    residue)
      for o in -O1 -O2 -O3 -Os '-O2 -fno-omit-frame-pointer -fstack-protector-strong'; do
        r=$b/residue${o// /}; [ -e $r/residue ] || make -s -j8 -C $here/../../code OUT=$r CC=$cc CFLAGS="$o -g -DFASTPQ_TAINT" $r/residue
        $r/residue > $r.txt; tally "$o" < $r.txt
      done; continue ;;
    valgrind) targets="0 $([ $(uname -m) = x86_64 ] && echo 1 || echo 4)" ;;
    *) targets=$here_run ;;
    esac
    for t in ${TARGETS:-$targets}; do
      # portable and avx2 do not clear the AVX-512 registers, so the C library is kept from using them
      [ $t -gt 1 ] && unset GLIBC_TUNABLES || export GLIBC_TUNABLES=glibc.cpu.hwcaps=-AVX512F,-AVX512VL,-AVX512BW
      case $test in
      steptaint)
        run steptaint/steptaint.py $b/0/{plain,marked}.so:$t --only "$all" --one-path "${options[@]}"
        controls steptaint/steptaint.py --one-path; control withheld+refusals 3 'mldsa.. keygen\b' path steptaint/steptaint.py --one-path
        run steptaint/steptaint.py $b/0/{plain,marked}.so:$t+public-message --only "$all" --cleared "${options[@]}" ;;
      valgrind)
        run valgrind/taint.py $b/0/{plain,marked}.so:$t --only "$all" "${options[@]}"
        controls valgrind/taint.py ;;
      scan)
        run scan/scan.py $b/0/{plain,marked}.so:$t+public-message --only "$all" "${options[@]}" ;;
      esac
    done > $out/$test-$cc$CFLAGS.txt
    tally ${CFLAGS:--O2} < $out/$test-$cc$CFLAGS.txt
    for t in ${TARGETS:-$targets}; do grep -v control $out/$test-$cc$CFLAGS.txt | grep -qE "^ok +[a-z]+-${names[t]}\b" || { echo "no call on ${names[t]}" >&2; status=1; }; done
  done
done
exit ${status:-0}
