# common.sh : sourced by run.sh, tests.sh and times.sh. image SHAPE sets T, prog, img and pin for a file in ../shapes
H=$(cd "$(dirname "$0")/.."; pwd); cd "$1" || exit 1; shift
ulimit -s 65536; export OMP_STACKSIZE=64M SECRET=secret; [ -f secret ] || head -c 32 /dev/urandom > secret
shapes() { if [ $# -gt 0 ]; then echo "$@"; else ls $H/shapes | sed -n 's/^recursive-design-\(.*layers.*\)\.txt/\1/p'; fi; }
image() { # a shape is for the program with its number of calls
 grep -v '^#' $H/shapes/recursive-design-$1.txt > shape.$1; img=image.$1; nb=$(sed -n '1s/.* nb=\([0-9]*\).*/\1/p' shape.$1)
 prog=sent; [ $(od -An -tu4 -j12 -N4 suffix) = $nb ] && prog=suffix
 T=$H/bin/terminal; grep -q ' R=12 ' shape.$1 && T=$H/bin/terminal-twelve; grep -q lam=128 shape.$1 && T=$T-128
 pin=$(D=$PWD; cd "$H" || exit; export LC_ALL=C; $T m $D/$img 1 1 1 $D/$prog $D/shape.$1 terminal/* recursive-design/master_table.h \
  ../projected-quotient-staggered/certificate.cpp ../../shared/terminal-{layers,common}/*.h | cut -c1-64)
}
pairs() { for i in input.*; do echo $i list; done; }
