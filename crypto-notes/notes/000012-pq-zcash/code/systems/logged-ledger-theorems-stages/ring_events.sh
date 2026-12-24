# writes ring_events.out
cd "$(dirname "$0")" || exit
for a in "1 1000" "2 200 noplant" "3 400 noseat"; do echo "== ring_events.py $a"; python3 ring_events.py $a || exit; done > ring_events.out
