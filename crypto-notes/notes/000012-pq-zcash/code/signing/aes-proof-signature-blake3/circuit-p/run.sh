#!/bin/bash
# run.sh : builds into build/ and prints the counts of run.out
cd "$(dirname "$0")"||exit 1;S=p;. ../../../shared/aes-signer/circuit/common.sh
set_ short 81,3328,7,8,15,5,10,6,107,5&&set_ fast 82,1024,6,8,20,5,0,9,98,5||exit 1
set_ p5s 83,3072,7,16,17,6,10,2,113,7 "-DHID=20 -DREL=relP5"&&set_ p5f 84,1536,6,16,20,6,0,1,110,7 "-DHID=20 -DREL=relP5"||exit 1
rows short "" 1 2 17;cat short1.phases;rows fast "" 1 2 15;rows p5s hidden 1 2 13;rows p5f hidden 1 2 12
vector fast vec.json 0;vector fast vec.json 1;vector short vec.json 2;vector short vec.json 3;vector p5s vec-outer.json 0;vector p5f vec-outer.json 1
link
for a in "short 81 1" "short 81 17" "fast 82 2";do set -- $a;python3 "$H/appendix_vectors.py" $2 $3 $1$3 "$VEC/vec.json" appendix-$2-$3.json||exit 1;done
census short 496;census fast 496;HS=1 census p5s 0
python3 "$H/forger.py" . "$H/expander.cpp"&&g++ $F -Iforger -DPAR=81,3328,7,8,15,5,10,6,107,5 -shared -fPIC -Wl,-Bsymbolic forger/expander.cpp $X -o forger.so||exit 1
for o in "" col vtop final nonce grind distinct cap agrind col,final vtop,col cap,col field,cap,col bit,field,cap,range,col anonce,agrind;do CUT=$o WV=forger.so sh "$L/lay.sh" short2.wit cut 16000 >/dev/null&&python3 "$H/false_rows.py" cut short.so forger.so $o||exit 1;done
