# run.sh: the checks (ML), (Fo) and (Rw) on tables, the tests that tie those tables to the programs, and the planted faults. After ../run.sh build. About 25 minutes on 6 cores, 16 GB
cd "$(dirname "$0")/.."; . ./common.sh; JOBS=${JOBS:-6}; . formal/plant.sh; ulimit -v 16000000; F=build/formal; mkdir -p $F; B=$H/build/base; bash lift/build.sh $B base || exit 1; cap 200
g++ $N -O1 -I. -Iformal formal/slot_tables.cpp build/t200.o -o $F/slots -ldl & g++ $N -O1 -I. -Iformal -c formal/cap_tables.cpp -o $F/cap.o &
g++ ${N//$T/$B} -O1 -DUNLIFTED -I. -Iformal formal/slot_tables.cpp build/t200.o -o $F/base -ldl &
rm -rf "$F/engine"; cp -r $T/node/engine $F   # a copy whose Check records the two sides' difference in each test
edits() { s=$1; shift; for e; do sed -e "$e" $s | cmp -s - $s && { printf '%s: no match for %s\n' $s "$e" >&2; exit 1; }; set -- "$@" -e "$e"; shift; done; sed "$@" $s || exit 1; }   # sed, and each edit must take
edits $T/node/engine/check.h '2a #include <vector>\nextern std::vector<std::pair<int,K>> DEFECTS;' 's|^#define NE(x,y,m) |&DEFECTS.push_back({m,kx(x,y)}); |' 's|K d=hs(&lp); |&DEFECTS.push_back({384,d}); |' 's|if(bt)NE(p\[64\],r->y\[0\],2)|if(bt){NE(p[64],r->y[0],2)}|' > $F/engine/check.h
g++ -I$F/engine $N -I. formal/ties.cpp build/t200.o -o $F/ties -ldl & wait
three(){ for k in void content node; do $1 $A $k > $2/$k; done; python3 formal/slots.py $2/void $2/content $2/node $F/unlifted; }
$F/base $B/lib build/data $B/lib/leaf.so content > $F/unlifted; three $F/slots $F; $F/ties $A build/contents.bin 500
for s in "16 9" "75 34" "300 133" "910 402" "910 608" "2048 1025"; do shape $s; g++ $F/cap.o build/t$g.o -o $F/cap -ldl || exit 1; $F/cap $A $s > $F/table; echo "(Rw) $(python3 formal/rw.py $F/node $F/table)"; done
slots(){ three $1/p $1 2>&1 | tail -1; }; rw(){ $1/p $A 16 9 > $1/table; python3 formal/rw.py $F/node $1/table 2>&1 | tail -1; }
shape 16 9; echo "planted faults, (ML) and (Fo):"; plants plants_slots.txt slot_tables slots; echo "planted faults, (Rw):"; plants plants_rw.txt cap_tables rw
