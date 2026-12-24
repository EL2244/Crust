#!/bin/sh
# bench.sh test|time DIR : the wallet proof and its options (options.txt). test prints proofs.out and time prints bench.out; run time on one quiet core.
H=$(cd "$(dirname "$0")" && pwd); export RAYON_NUM_THREADS=1
while read n p b s; do d=$2/$n; mkdir -p $d; [ -d $d/bin -o $n = main ] || cp -r $2/main/bin $d/
  echo "== $n: shape $s"; [ -f $d/fd ] || sh $H/proofs.sh build $d $p $b $s > $d/log || exit 1
  [ -x $d/bin/wallet ] || { echo "$d/bin/wallet was not built" >&2; exit 1; }
  if [ $1 = test ]; then cat $d/log; $d/bin/wallet test $d; [ $n != main ] || $d/bin/wallet words $d; else $d/bin/wallet time $d 41; fi
done < $H/options.txt
[ $1 = test ] && exit
d=$2/main; for n in 512 4096; do [ -f $d/t$n ] || RAYON_NUM_THREADS=8 $d/bin/cell bulk 4 1536 1 4096 $(cat $d/fd) $d/mints.4096 0 $n /dev/null /dev/null $d/t$n
  echo "a block of $n payments, without its proof:" $(for i in 1 2 3 4 5; do sh $H/proofs.sh apply $d 4096 $d/t$n /dev/null; done | sort -n | sed -n 3p); done
sh $H/proofs.sh make $d 4096 0 16 $d/x; echo "checking, warm:" $($d/bin/check $d/prog -t $d/x.rec 5)
