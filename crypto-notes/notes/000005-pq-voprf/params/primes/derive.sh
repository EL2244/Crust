#!/bin/bash
# derive.sh lam b0 "[signed exponents]" "[primes whose product is taken as l]" > catN.json   (needs gp)
(echo "lam=$1;b0=$2;ex=$3;lf=$4;"; cat derive.gp) | gp -q -D colors=no -s 1G
