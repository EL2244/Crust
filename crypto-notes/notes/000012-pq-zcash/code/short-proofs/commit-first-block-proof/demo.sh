#!/bin/bash
# demo.sh [shape names]
#
# Proves a sample circuit under each named shape and checks the resulting wire. Run it after "build.sh main".
# With no arguments it takes every shape named in the first column of shapes.txt.
# For each shape it prints one line: the number of calls, the number of rows, the wire's length in bytes,
# the block string's length in bytes, and the checker's verdict on the wire.
# A block string is the wire less 32 bytes of statement plus 1,320 bytes of accumulator.

cd "$(dirname "$0")" || exit

# Large stacks for the tools and for their OpenMP threads
ulimit -s 65536
export OMP_STACKSIZE=64M

run_dir=bin/run
mkdir -p $run_dir
circuit=$run_dir/circuit.bin
witness=$run_dir/one.bin

# Bytes that a block string adds to the wire: 1,320 of accumulator, less 32 of statement
block_extra=$((1320 - 32))

# Make the sample circuit file and its witness only once; later runs reuse them
for p in verifier check prover; do [ -x bin/$p ] || { echo "run build.sh main first" >&2; exit 1; }; done
[ -f $witness ] || python3 ../../shared/flat-proof/sample_circuit.py 509 65 3 1 $circuit $witness || exit 1

# Lays out the circuit under one shape, proves the witness, checks the wire and prints the summary line
prove_shape() {
    local name=$1
    # The shape string is the second column of the shape's line in shapes.txt
    local shape=$(grep "^$name " shapes.txt | cut -d' ' -f2)
    [ -n "$shape" ] || { echo "no shape $name in shapes.txt" >&2; exit 2; }
    local prog=$run_dir/$name.prog
    local info=$run_dir/$name.info
    local wire=$run_dir/$name.wire

    # Remove what an earlier run left, so that a step that fails cannot pass on it
    rm -f "$prog" "$prog.tab" "$prog.dec" "$wire"

    # Build the verifier program for the circuit file under this shape; keep the last line of its output
    bin/verifier $circuit $shape /dev/null 0 8 $prog | tail -1 > $info
    # The program's pin is the second field of the checker's output on the program alone
    local pin=$(bin/check $prog - | cut -d' ' -f2)

    # Prove the witness, which writes the wire
    echo p $witness $wire | bin/prover $prog $pin > /dev/null
    [ -s $wire ] || { echo "$name: no proof" >&2; exit 1; }
    local bytes=$(stat -c %s $wire)

    # The verifier's last line gives the calls in field 2 and the rows in field 10
    local calls=$(cut -d' ' -f2 $info)
    local rows=$(cut -d' ' -f10 $info)
    # Check the wire; the verdict is the first word of the checker's first line
    local verdict=$(bin/check $prog $pin c $wire | head -1 | cut -d' ' -f1)

    echo $name: calls $calls, rows $rows, wire $bytes B, block string $((bytes + block_extra)) B, $verdict
    [ "$verdict" = accept ] || exit 1
}

for name in ${@:-$(cut -d' ' -f1 shapes.txt)}; do
    prove_shape "$name"
done
