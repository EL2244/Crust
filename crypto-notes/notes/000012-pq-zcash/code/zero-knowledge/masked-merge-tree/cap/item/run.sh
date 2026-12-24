# run.sh: the programs of the items against the tests that they stand for. After ../run.sh build and ../lift/run.sh. About 10 minutes
cd "$(dirname "$0")/.."; . ./common.sh; P=build/programs; mkdir -p $P/lifted $P/base; shape 910 402; build/items$g $A programs build/w910.4 build/contents.bin 910 402 $P > $P/numbers
for t in lifted base; do g++ -std=c++17 -O1 -march=native -w -I$CH -Ibuild/tables/$t/seal item/programs.cpp -o $P/write -pthread -ldl; $P/write build/tables/${t}256.ser $P/$t $([ $t = base ] && echo $CH/build/lib || echo $L/merge) > $P/$t/numbers; done
python3 item/programs.py $P
