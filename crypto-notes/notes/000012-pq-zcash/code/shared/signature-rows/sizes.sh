#!/bin/sh
# Circuit size, capacity, security bits and recursive-verifier calls of each two-input, two-output proof.
RUSTFLAGS='-C target-cpu=native' cargo build -q --release --bin bench || exit 1
export INNER=10,50,1,1,8,0,141,6,12,37,20,4,12,24,19@41
while read -r ml rows shape name; do
  [ "$rows" = 1 ] && export ONE=1 || unset ONE
  echo "$name: $(ML=$ml "${CARGO_TARGET_DIR:-target}/release/bench" S 2 2 "$shape" 2>/dev/null)"
done <<T
87,5,0,4 1 10,50,1,1,8,0,142,6,12,37,20,4,12,24,19@40 unsigned
87,5,0,1 1 10,50,1,1,8,0,141,6,12,37,20,4,12,24,19@40 detached part
65,2,0,0 1 11,50,1,1,8,0,430,6,12,47,20,4,13,26,16@40 adders, inline, stock 65
87,2,0,0 1 12,50,1,1,8,0,604,6,13,44,18,4,13,27,18@40 adders, inline, stock 87
65,3,0,0 1 10,50,1,1,8,0,253,6,12,42,19,4,12,26,19@40 adders, inline, shared matrix 65
65,3,0,0 2 11,50,1,1,8,0,364,6,12,45,20,4,13,25,18@40 adders, inline, shared matrix 65, two rows
87,3,0,0 1 11,50,1,1,8,0,299,6,12,44,17,4,13,24,20@40 adders, inline, shared matrix 87
87,3,0,0 2 11,50,1,1,8,0,456,6,12,48,18,4,13,26,17@40 adders, inline, shared matrix 87, two rows
87,2,0,2 1 11,50,1,1,8,0,482,6,12,48,20,4,13,26,18@40 adders, second proof, stock 87
87,3,0,2 1 10,50,1,1,8,0,177,6,11,45,19,4,12,25,18@40 adders, second proof, shared matrix 87
65,6,0,0 1 11,50,1,1,8,0,285,6,12,43,19,4,13,24,19@40 product lane, inline, stock 65
87,6,0,0 1 11,50,1,1,8,0,382,6,12,46,19,4,13,25,19@40 product lane, inline, stock 87
87,6,0,0 2 12,50,1,1,8,0,623,6,13,44,19,4,13,27,18@40 product lane, inline, stock 87, two rows
87,6,0,0 2 12,50,1,1,8,0,623,6,14,38,19,4,15,23,15@40 product lane, inline, stock 87, two rows, shorter proof
65,5,0,0 1 10,50,1,1,8,0,189,6,12,40,17,4,12,25,19@40 product lane, inline, shared matrix 65
65,5,0,0 2 10,50,1,1,8,0,238,6,12,42,17,4,12,26,18@40 product lane, inline, shared matrix 65, two rows
87,5,0,0 1 10,50,1,1,8,0,206,6,12,40,20,4,12,25,20@40 product lane, inline, shared matrix 87
87,5,0,0 2 11,50,1,1,8,0,272,6,12,43,18,4,13,24,18@40 product lane, inline, shared matrix 87, two rows
65,5,0,2 1 9,50,1,1,8,0,67,6,12,33,17,4,12,22,18@40 product lane, second proof, shared matrix 65
87,5,0,2 1 9,50,1,1,8,0,84,6,12,34,19,4,12,23,16@40 product lane, second proof, shared matrix 87
87,5,0,2 1 9,50,1,1,8,0,84,6,10,45,18,4,12,23,16@40 product lane, second proof, shared matrix 87, faster prover
87,5,0,2 2 10,50,1,1,8,0,150,6,12,38,18,4,12,24,20@40 product lane, second proof, shared matrix 87, two rows
87,6,0,2 2 11,50,1,1,8,0,501,6,13,42,19,4,13,26,19@40 product lane, second proof, stock 87, two rows
87,5,0,3 2 11,51,1,1,8,0,510,6,13,42,19,4,14,24,17@40 product lane, wrapped, shared matrix 87, two rows
87,6,0,3 2 12,51,1,1,8,0,431,6,15,35,21,5,15,21,21@40 product lane, wrapped, stock 87, two rows
T
