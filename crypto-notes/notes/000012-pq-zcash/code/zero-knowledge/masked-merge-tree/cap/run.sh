#!/bin/bash
# run.sh: builds the libraries, 910 payments and their trees, then writes blocks.out, test.out, items.out, sizes.out, times.out, block.out and block_times.out.
# run.sh build | test | items | sizes | block: one step. PIN is put before each timed command. About 20 minutes on 12 cores, 4 GB. formal/run.sh and lift/run.sh come after the build.
cd "$(dirname "$0")"; . ./common.sh
# contents, merger, then the shape: contents and cards (N + 1)
BLOCKS="16:0:16:9 16:4:16:9 75:0:75:34 75:16:75:34 300:16:300:133 910:0:910:402 910:64:910:402 910:16:910:402 910:4:910:402 910:1:910:402 910:4:910:608"
if [ -z "$1" -o "$1" = build ]; then
 bash lift/build.sh $T || exit 1
 (. $CH/payment/config.sh M; cd build/data || exit; python3 $CH/payment/chain_id.py . >/dev/null; R="python3 $CH/payment/make_ring.py 256"
  $R k256 7 2 256 1 1 3 0 85; $R ring0 11 16 200 0 2 21845 3 49 20; $R ring1 12 16 256 1 3 39321 0 7 255) || exit 1
 g++ $N world.cpp -o build/world -pthread -ldl & P=$!; for p in main items; do g++ $N -c $p.cpp -o build/$p.o & P="$P $!"; done
 g++ $S -c item/items.cpp -o build/seal.o & P="$P $!"; g++ $S -c $T/seal/back.cpp -o build/back.o & for p in $P $!; do wait $p || exit 1; done
 [ -f build/contents.bin ] || build/world $L build/data contents 910 build/contents.bin > blocks.out
 for b in $BLOCKS; do IFS=: read n mu s <<< $b; [ -f build/w$n.$mu ] || build/world $L build/data tree build/contents.bin $n $mu build/w$n.$mu >> blocks.out; shape ${s//:/ }; done; shape 20 8
fi
if [ -z "$1" -o "$1" = test ]; then shape 20 8; build/cap$g $A test build/w16.0 20 8 > test.out || exit 1; fi
if [ -z "$1" -o "$1" = items ]; then shape 20 8; build/items$g $A test build/w16.0 build/contents.bin 20 8 > items.out || exit 1; fi
if [ -z "$1" -o "$1" = sizes ]; then grep -m1 "model name" /proc/cpuinfo | sed 's/.*: //' > times.out; : > sizes.out
 for b in $BLOCKS; do IFS=: read n mu s <<< $b; shape ${s//:/ }; echo "block $b" >> times.out; $PIN build/cap$g $A run build/w$n.$mu ${s//:/ } ${REPS:-5} >> sizes.out 2>> times.out || exit 1; done
fi
if [ -z "$1" -o "$1" = block ]; then grep -m1 "model name" /proc/cpuinfo | sed 's/.*: //' > block_times.out; : > block.out
 for b in $BLOCKS; do IFS=: read n mu s <<< $b; shape ${s//:/ }; echo -n "block $b, " >> block_times.out; $PIN build/items$g $A run build/w$n.$mu build/contents.bin ${s//:/ } ${REPS:-5} >> block.out 2>> block_times.out || exit 1; done
fi
