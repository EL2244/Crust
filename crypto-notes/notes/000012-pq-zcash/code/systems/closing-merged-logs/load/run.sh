# run.sh : one core. Calls alone, filling the shape; then the steps that closing_counts.py counts for its two spend proofs
cd "$(dirname "$0")" || exit 1; export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1; cargo build -q --release 2>/dev/null || exit 1
B=${CARGO_TARGET_DIR:-target}/release/load; WIDE=17,106,1,0,0,1,768,7,11,209,16,4,10,84,15,4,9,30,15/81,1029,4@3      # the wide shape of the cell prototype
line() { n=$1; shift; o=$("$B" $WIDE "$@") || exit 1; echo "$n: $o"; }
line "calls alone" 16 1 in=100 out=6000 bit=0 square=0 product=0 dot=8 linear=0
line multipliers 4 1 $(python3 ../closing_counts.py steps multipliers)
line modulus 16 6 $(python3 ../closing_counts.py steps modulus)
