# flags SET LN: the compile-time parameters, from ../keel_sizes.out
flags() { case $1,$2 in
100,6) echo -DSET=100 -DLAM=106 -DNCALL=1088 -DNCO0=68 -DTQ0=136 -DFB1=6 -DTP1=21 -DXR1=4;;
100,10) echo -DSET=100 -DLAM=106 -DNCALL=1088 -DNCO0=34 -DTQ0=272 -DFB1=7 -DTP1=21 -DXR1=4;;
112,6) echo -DSET=112 -DLAM=118 -DNCALL=1152 -DNCO0=72 -DTQ0=144 -DFB1=5 -DTP1=24 -DXR1=4;;
112,10) echo -DSET=112 -DLAM=118 -DNCALL=1152 -DNCO0=36 -DTQ0=288 -DFB1=7 -DTP1=24 -DXR1=4;;
124,6) echo -DSET=124 -DLAM=128 -DNCALL=1216 -DNCO0=76 -DTQ0=304 -DFB1=5 -DTP1=26 -DXR1=4;;
124,10) echo -DSET=124 -DLAM=128 -DNCALL=1216 -DNCO0=38 -DTQ0=304 -DFB1=7 -DTP1=26 -DXR1=4;;
esac; }
# layout SET LN CUTS KEEL: the outer table, from layout.c on the calls that block.c counts
layout() { case $1,$2,$3,$4 in
100,6,1,1) echo 13,7,31,13;; 100,6,1,0) echo 13,7,22,11;; 100,6,0,1) echo 13,7,27,14;; 100,6,0,0) echo 12,6,40,20;;
112,6,1,1) echo 13,7,32,15;; 112,6,1,0) echo 13,7,23,12;; 112,6,0,1) echo 13,7,30,14;; 112,6,0,0) echo 12,6,39,23;;
124,6,1,1) echo 14,8,21,12;; 124,6,1,0) echo 13,7,32,20;; 124,6,0,1) echo 13,7,39,23;; 124,6,0,0) echo 13,7,28,21;;
100,10,1,1) echo 14,8,43,18;; 100,10,1,0) echo 14,8,38,13;; 100,10,0,1) echo 14,8,21,17;; 100,10,0,0) echo 13,7,32,24;;
112,10,1,1) echo 14,8,45,19;; 112,10,1,0) echo 14,8,39,14;; 112,10,0,1) echo 14,8,22,19;; 112,10,0,0) echo 13,7,33,26;;
124,10,1,1) echo 15,9,24,9;; 124,10,1,0) echo 14,8,40,14;; 124,10,0,1) echo 14,8,23,20;; 124,10,0,0) echo 13,7,35,27;;
esac; }
