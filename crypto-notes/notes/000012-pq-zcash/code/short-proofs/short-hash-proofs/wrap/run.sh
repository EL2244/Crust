#!/bin/bash
# run.sh [COUNT [NAME..]]: sizes and times on one core, for COUNT inner proofs (at most 8). Run build.sh and inputs.sh first.
# A line gives the mean size, the mean time to prove (grinding makes it vary, by up to 40% in a mean of eight), with the inner wrap where there is one, and the median time to check.
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1
count=${1:-8}; shift
shape() { grep "^$1 " shapes/wrap.txt | cut -d' ' -f2; }
field() { grep -o "[0-9.]* $1" | head -1 | cut -d' ' -f1; }
median() { sort -n | awk '{ a[NR] = $1 } END { print a[int((NR + 1) / 2)] }'; }
grep -m1 'model name' /proc/cpuinfo | cut -d: -f2
# name, inner proofs, inner wrap or -, program, tool, shape
while read name base inner program tool sh; do
  [ $# = 0 ] || [[ " $* " = *" $name "* ]] || continue
  [ -e work/$program.prog ] || continue
  [ $tool = wrap ] && s=$(shape $sh) || s=shapes/compress-$sh.txt
  : > work/$name.log
  for ((i = 0; i < count; i++)); do
    t=0; from="work/$base.rec 0 $i"
    if [ $inner != - ]; then
      t=$(bin/wrap p work/$base.prog $(shape $inner) $from work/$name.inner | field core-s); from="work/$name.inner.rec 0 0"
    fi
    o=$(bin/$tool p work/$program.prog $s $from work/$name.proof)
    c=$(bin/$tool v work/$program.prog $s work/$name.proof.x work/$name.proof 21 | grep -o 'check [0-9.]*' | cut -d' ' -f2)
    echo $(stat -c %s work/$name.proof) $(echo "$o" | field core-s | awk -v t=$t '{ print t + $1 }') $c >> work/$name.log
  done
  echo "$name: $(awk '{ s += $1; if (!m || $1 < m) m = $1; if ($1 > x) x = $1 } END { printf "%.0f B (%d to %d)", s / NR, m, x }' work/$name.log)," \
    "prove $(awk '{ s += $2 } END { printf "%.2f", s / NR }' work/$name.log) s, check $(cut -d' ' -f3 work/$name.log | median) ms; $(echo "$o" | grep -o '^calls [0-9]*') in the table"
done <<E
wrap test - test wrap wrap
wrap-classes test - test wrap wrap-classes
wrap-448 test - test wrap wrap-448
wrap-528 test - test wrap wrap-528
wrap-480 test - test wrap wrap-480
compress-fast test - test-exports compress fast
compress-small test - test-exports compress small
compress-staggered test - test-exports compress staggered
compress-staggered-sorted test - test-exports compress staggered-sorted
compress-units test - test-exports compress units
double-wrap test inner test-inner5 wrap double
double-compress test inner test-inner6 compress double
double-compress-units test inner test-inner6 compress double-units
pair-wrap pair - pair wrap pair
pair-double-wrap pair pair-inner pair-inner5 wrap pair-double
pair-double-compress pair pair-inner pair-inner6 compress pair-double
E
