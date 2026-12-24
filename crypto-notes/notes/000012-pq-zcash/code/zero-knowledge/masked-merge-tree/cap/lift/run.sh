# run.sh: the checks on the lifted group's tables, at three capacities. About 5 minutes
cd "$(dirname "$0")/.."; . ./common.sh; D=$H/build/tables; U=$CH/../../logged-ledger-theorems-soundness/tables; mkdir -p $D; python3 lift/patch.py $D/lifted && python3 lift/patch.py $D/base base || exit 1
cd "$D" || exit; bash $CH/payment/data.sh M; . $CH/payment/config.sh M
one(){ G="g++ $F -DTEST -DBLD=SRC -DKS=$2 -I$CH -I$D/$1/payment -I$SH/tower-kernels"; P=$D/$1/payment; mkdir -p $1.$2/d; cp *.bin $1.$2; cd "$1.$2" || exit; cp ../d/k$2.stm d
 python3 -c "s=open('d/k$2.stm','rb').read(); open('d/k$2.wit','wb').write(open('../d/k$2.wit','rb').read()+(bytes(32)+s[624:688]+s[16:20]+bytes(4))*('$1'=='lifted'))"   # salt, root, anchor
 $G -c $P/circuit.cpp -o c.o; $G -c $P/vector.cpp -o v.o; g++ c.o v.o -o vector; ./vector d/k$2.stm d/k$2.wit ../$1$2 > /dev/null
 [ $1 = base ] || { $G $U/free_cells.cpp -o free; ./free > ../$1$2.free; $G $P/test_census.cpp -o census; ./census | head -1 > ../census$2; }; }
for k in 128 256 512; do for t in lifted base; do (one $t $k) & done; done; wait
for k in 128 256 512; do echo "census: $(cat census$k)"; done
for f in "ac tag" "zero fill" "root gate in"; do echo "census without '$f': $(cd lifted.128 || exit; ./census "$f" | grep '^K ')"; done
python3 $H/lift/tables.py $D 128 256 512
