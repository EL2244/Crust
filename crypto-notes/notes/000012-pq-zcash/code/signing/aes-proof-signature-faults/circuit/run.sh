#!/bin/bash
# run.sh : builds into build/ and prints the counts of run.out
# the first number of a set is its format
cd "$(dirname "$0")"||exit 1;S=c;. ../../../shared/aes-signer/circuit/common.sh
set_ short 1,3328,7,8,15,5,10,6,107,5&&set_ fast 2,1024,6,8,20,5,0,9,98,5||exit 1
set_ p5s 3,3072,7,16,17,6,10,2,113,7 "-DHID=20 -DREL=relP5"&&set_ p5f 4,1536,6,16,20,6,0,1,110,7 "-DHID=20 -DREL=relP5"||exit 1
set_ p4s 7,3072,7,16,17,6,10,2,113,7 "-DHID=18 -DREL=relP4"&&set_ p4f 8,1536,6,16,20,6,0,1,110,7 "-DHID=18 -DREL=relP4"||exit 1
rows short "" 1 2 3 7 8 17;cat short1.phases;rows fast "" 1 2 6 7 15;rows p5s hidden 1 2 13;rows p5f hidden 1 2 12;rows p4s hidden 1 2 14;rows p4f hidden 1 2 13
vector fast vec.json 0;vector fast vec.json 1;vector short vec.json 2;vector short vec.json 3;vector p5s vec-outer.json 0;vector p5f vec-outer.json 1;vector p4s vec-outer.json 2;vector p4f vec-outer.json 3
link
for n in short p5s;do python3 "$H/aes_rows.py" $n.json aes.wit&&x=$(sh "$L/lay.sh" aes.wit aes-$n 16000)||exit 1;echo "aes $n $x";done;$K aes aes-short short.so
census short 496;census fast 496;HS=1 census p5s 0
