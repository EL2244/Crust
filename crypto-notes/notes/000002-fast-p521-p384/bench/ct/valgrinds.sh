#!/bin/sh
# valgrinds.sh RELEASED PATCHED: one architecture's lines of results/valgrinds.txt.  The two folders hold valgrind built from the same source, as released and by
# ../../code/small/tools/valgrind.sh.  Each runs the controls of make check-taint in ../../code/small, and on x86-64 the functions of steptaint/leaks.c.
# Fails unless the second reports all controls.
cd "$(dirname "$0")"; t=$(mktemp -d) || exit 1; trap 'rm -rf "$t"' EXIT; status=0
make -s -C ../../code/small OUT=$t/small $t/small/taint || exit 2
echo "# sh valgrinds.sh on $(uname -m), $(cc --version | head -n 1): build and option, then the verdict on each control"
for run in "released $1" "released $1 --vex-guest-chase=no" "patched $2"; do
    read -r name bin option << END
$run
END
    printf '%s' "$($bin/valgrind --version) $name${option:+ $option}:"
    for c in control near far joined; do
        $bin/valgrind -q $option --error-exitcode=42 $t/small/taint 0 $c 2> /dev/null
        case $? in 42) r=reported ;; 0) r=missed; [ $name = released ] || status=1 ;; *) exit 2 ;; esac
        printf ' %s %s' $c $r
    done; echo
done
[ "$(uname -m)" = x86_64 ] || exit $status
PATH=$1:$PATH bash steptaint/valgrind.sh $t > $t/released && PATH=$2:$PATH bash steptaint/valgrind.sh $t > $t/patched || exit 2
echo "# functions of leaks.c with different verdicts, both with --vex-guest-chase=no, of $(grep -vc not-run $t/patched) run: released, patched"
paste -d' ' $t/released $t/patched | awk '$2 != $4 { print $1, $2, $4 }'
exit $status
