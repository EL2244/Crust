# common.sh: paths, flags and the build of a table, for the scripts of this folder. It is sourced from this folder.
ulimit -s 1000000; H=$PWD; CH=$H/../../../systems/logged-design/chain; SH=$H/../../../shared; T=$H/build/lifted; L=$T/lib; A="$L build/data $L/leaf.so"; mkdir -p build/data
O="-std=c++17 -O2 -march=native -mprefer-vector-width=512 -mno-vzeroupper -fno-strict-aliasing -fno-aggressive-loop-optimizations -w"
N="$O -I$CH -I$T/node -I$T/node/engine -I$SH/tower-kernels/node"; S="-std=c++17 -O3 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -I$CH -I$T/seal -Iitem"
cap(){ [ build/cap$1 -nt build/main.o ] && return; g++ $O -DGROUPS=$1 -Itable -I$SH/group-proof -I$SH/tower-kernels -c table/table.cpp -o build/t$1.o && g++ build/main.o build/t$1.o -o build/cap$1 -ldl &&
 g++ build/items.o build/seal.o build/back.o build/t$1.o -o build/items$1 -pthread -ldl || exit 1; }
shape(){ cap 200; g=$(build/cap200 $A shape $*); cap $g; }   # the table is compiled for its number of groups
