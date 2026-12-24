#!/bin/sh
# taint.sh [DIR]: make check-taint of ../../code/small over compilers (CCS, default gcc and clang) and levels, then check-rust-taint over levels; one line a build.
# PART=c or rust runs one part.  PART=no-barrier is a control for compilers: the portable C without its value barriers, with the places that valgrind reports.
# valgrind is the one that ../../code/small/tools/valgrind.sh builds; both targets fail if it misses one of their controls.
cd "$(dirname "$0")"; d=${1:-build}; mkdir -p $d; t=$(realpath $d)/t$$; small=$(realpath ../../code/small); bad=0; trap 'rm -rf "$t" "$t.log"' EXIT
tune=-march=haswell cpu=haswell; [ "$(uname -m)" = aarch64 ] && tune=-mcpu=neoverse-n1 cpu=neoverse-n1
verdict() { if "$@" > $t.log 2>&1; then echo no report; else echo FAIL; sed 's/^/     /' $t.log | head -n 24; bad=1; fi; }
[ "${PART:-c}" = c ] && for cc in ${CCS:-gcc clang}; do for flags in -O1 -O2 -O3 -Os "-O3 $tune"; do
    printf '%s %s: ' "$($cc --version | head -n 1)" "$flags"
    verdict make -s -C $small OUT=$t CC=$cc CFLAGS="$flags -gdwarf-4" check-taint
done; done
[ "${PART:-rust}" = rust ] && for level in 1 2 3 s z 3+; do
    printf '%s opt-level=%s: ' "$(rustc --version)" "$(echo $level | sed "s/+/ target-cpu=$cpu/")"
    verdict env CARGO_TARGET_DIR=$t CARGO_PROFILE_RELEASE_OPT_LEVEL=${level%+} RUSTFLAGS="$([ $level = 3+ ] && echo -Ctarget-cpu=$cpu)" make -s -C $small check-rust-taint
done
[ "$PART" = no-barrier ] && mkdir -p $t && cp -r $small $t/small && perl -ni -e '/__asm__\("" : ("\+r"\(x\)|VECTOR)/ ? $n++ : print; END { $n == 2 or die }' $t/small/c/machine.h $t/small/c/words.h &&
for cc in ${CCS:-gcc clang}; do for flags in -O1 -O2 -O3 -Os; do
    make -s -C $t/small OUT=$t/o CC=$cc CFLAGS="$flags -gdwarf-4" $t/o/taint || exit 2
    valgrind -q $t/o/taint 0 2> $t.log || exit 2
    echo "$cc $flags: $(grep -A1 -E 'Conditional jump|Use of uninit' $t.log | sed -n -E 's/.* at 0x[0-9A-F]+: (.*)/\1/p' | sort | uniq -c | awk '{ printf "%s%s %s", (NR > 1 ? ", " : ""), $2, $3 } END { if (!NR) printf "no report" }')"
done; done
exit $bad
