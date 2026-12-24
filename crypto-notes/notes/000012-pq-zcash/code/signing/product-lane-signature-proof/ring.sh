#!/bin/sh
# The size of the ring check in each circuit of signature-rows, and the lane's cost to a merge proof.
# A block holds 200 committed words and 192 word constraints. Times are for one core; PIN is a prefix such as "taskset -c 2".
cd "$(dirname "$0")/../../shared/signature-rows" || exit 1
RUSTFLAGS='-C target-cpu=native' cargo build -q --release --bins || exit 1
B=${CARGO_TARGET_DIR:-target}/release
export RAYON_NUM_THREADS=1
echo "-- blocks: ring check with its inputs; range and hint checks; whole signature check"
while read -r set var name; do
  o=$("$B/one_row" "$set" "$var" 0 12,50,1,1,8,0,604,6,13,44,18,4,13,27,18@40 0 0) || exit 1
  printf '%s\n' "$o" | python3 -c "
import re, sys
t = sys.stdin.read().splitlines()[0]
p = {n: (int(w), int(r)) for n, w, r in re.findall(r'\"([a-z, ]+)\", (\d+), (\d+)', t)}
def blocks(*parts):
    w, r = (sum(p[k][i] for k in parts) for i in (0, 1))
    return max(-(-w // 200), -(-r // 192))
fused = $var in (3, 4)   # these circuits make the range and hint checks inside the ring check
ring = blocks('inputs', 'ring', 'ranges, hints') if fused else blocks('inputs', 'ring')
print('$set $name:', ring, 'included' if fused else blocks('ranges, hints'), re.search(r'blocks (\d+)', t)[1], '| key words hashed', re.search(r'key words (\d+)', t)[1], '| matrix entries', re.search(r'leaves (\d+)', t)[1])" || exit 1
done <<T
65 5 product lane, public matrix
87 5 product lane, public matrix
65 6 product lane, hidden matrix
87 6 product lane, hidden matrix
65 3 fused adders, public matrix
87 3 fused adders, public matrix
65 4 wider fused adders, public matrix
87 4 wider fused adders, public matrix
65 2 adders, hidden matrix
87 2 adders, hidden matrix
T
echo "-- accumulating the lane's claim for one wallet proof (k = 6 or 8, variant 5 or 6): the cost is lanes + right"
$PIN "$B/claim_cost" || exit 1
echo "-- deciding the accumulated claims, with one, four and six signature circuits (ms)"
for p in 2 0,1,2,3 0,1,2,3,4,5; do o=$(PICK=$p PER=1 $PIN "$B/capacity") || exit 1; printf '%s\n' "$o" | tail -1; done
