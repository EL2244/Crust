#!/bin/bash
# circuits.sh > circuits.out : the constraint tests of short-proofs/shorter-proofs-priced/payment-build on the signers that it lays out,
# after a check that its signers are those of format.txt. It needs what that folder's run.sh needs.
cd "$(dirname "$0")" || exit 1; PB=../../../short-proofs/shorter-proofs-priced/payment-build
for a in "S0 plain 22 16" "P0 plain 28 21" "R13 pooled 22 16" "A18 searched 25 18"; do set -- $a; FK=$3 SS=$4 python3 -c "
import sys; sys.path[:0]=['..','$PB']; import signer,signer_$2 as g; K=bytes(range(96)); m=bytes(32); s=signer.S('$1'); vk=s.pub(K)
print('$1: key, signature equal',vk==g.pub(K),s.sign(K,vk,m)[0]==g.sign(K,vk,m))" || exit 1; done
for a in "A S0 4" "A P0 8" "A A18 8" "U R13 4" "C Z 4"; do bash $PB/run.sh rows 64 $a || exit 1; done
