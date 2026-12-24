#!/bin/sh
# run.sh [DIR]: builds the tool into DIR and tests it on leaks.c and controls.c.  Needs a processor with AVX-512 IFMA.
cd "$(dirname "$0")"; mkdir -p ${1:-build}; dir=$(realpath ${1:-build})
make -s -C .. OUT=$dir CC=gcc step || exit 2
cargo build -q --locked --release --target-dir $dir/target && cp $dir/target/release/steptaint $dir || exit 2
for f in leaks controls; do cc -O2 -g -shared -fPIC -o $dir/$f.so $f.c || exit 2; done
for place in "" 3,5,1,9fc0; do
    env -u STEPTAINT_PLACE -u STEPTAINT_KINDS ${place:+STEPTAINT_PLACE=$place} python3 steptaint.py --build $dir --expect $dir/leaks.so > $dir/leaks.log; status=$?; grep -v '^ok' $dir/leaks.log; [ $status = 0 ] || exit 2
done
python3 steptaint.py --build $dir $dir/controls.so > $dir/controls.log
[ "$(sed -n -E 's/^FAIL .* ([a-z_]+): .*/\1/p' $dir/controls.log | sort | xargs)" = "branch branch_rare lookup_large lookup_small" ] && echo "controls: the four leaks are reported"
