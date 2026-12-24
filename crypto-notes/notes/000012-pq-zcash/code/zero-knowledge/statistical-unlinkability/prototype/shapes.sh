# The circuits of Appendix G, for counts.sh and bench.sh, which define run and leaf. A type is id:slots:child:child-bits:depth:SHAPE.
TWO=12,51,1,1,9,0,480,6,12,56,19,5,12,28,18 WRAP=11,51,1,1,9,0,480,6,11,56,19,4,10,36,16 SHORT=11,51,1,1,9,0,416,6,12,47,14,4,12,28,15
MERGE=12,51,1,0,0,0,464,6,12,56,18,5,11,31,18 WIDE=11,51,1,1,9,0,496,6,11,57,18,4,10,36,17
run "two slots" 1:2:1:0:20:$TWO
run "two slots, shorter object" 1:2:1:0:20:12,51,1,1,9,0,448,6,13,46,20,5,12,28,16
run "two slots, 148 bits" 1:2:1:0:20:12,51,1,1,9,0,512,6,13,54,21,5,12,32,21
run "one slot" 1:1:1:0:20:$WRAP
run "one slot, shorter object" 1:1:1:0:20:$SHORT
run "merge, wrap, convert" 1:2:2:1:0:$MERGE 2:1:2:1:20:$WRAP 3:1:1:0:0:$WRAP
ONLY=4 run "with two application circuits" 1:2:4:2:0:$MERGE 4:1:4:2:20:$WIDE 5:1:1:0:0:$WIDE 6:0:0:0:1890:$WIDE 7:0:0:0:900:$WIDE
ONLY=2 run "terminal wrap of two slots" 1:2:1:0:20:$TWO 2:1:1:0:0:11,52,1,0,0,1,480,6,14,35,20,4,14,23,21
ONLY=2 run "terminal wrap of one slot" 1:1:1:0:20:$SHORT 2:1:1:0:0:11,52,1,0,0,1,400,6,14,34,19,4,14,22,21
leaf "leaf proof, coset leaves" 11,52,1,1,9,0,512,6,12,48,18,4,12,29,16
leaf "leaf proof, 32-byte salts" 11,52,1,1,0,0,512,6,12,48,18,4,12,29,16
