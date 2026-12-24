# room_halt.sh: both stages, with room for 8, 9 and 11 notes, on the chain's two validators (bash build.sh base in ../logged-design/chain first)
cd "$(dirname "$0")"; V=../logged-design/chain/build/validate
[ -x "$V" ] || { echo "run bash build.sh base in ../logged-design/chain first" >&2; exit 1; }
for s in Q M; do for r in 8 9 11; do
  d=$(mktemp -d) || exit; DUMP=$d python3 room_halt.py $r $s; echo "  second validator: $(QUIET=1 $V $d/*.ch)"; rm -r "$d"
done; done
