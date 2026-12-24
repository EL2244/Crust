# run.sh : builds everything and rewrites the outputs of payment-proof, chain and block-proof. With BLAKE2B_CHAIN=1 it runs the parts that make proofs, into NAME-chain.out
cd "$(dirname "$0")"; S=$([ "${BLAKE2B_CHAIN:-0}" = 0 ] || echo -chain)
for t in sizes two middle four sha $([ $S ] || echo deletions); do sh payment-proof/test.sh $t > payment-proof/test-$t$S.out; done
bash payment-proof/portable/test.sh > payment-proof/portable/test$S.out
for t in build model $([ $S ] || echo mutants) proofs attacks sha middle block; do bash chain/run.sh $t; done
[ $S ] && rm "chain/attacks$S.out" "chain/attacks-rows$S.out" "chain/flood$S.out" "chain/walk-rows$S.out"
bash block-proof/test.sh > block-proof/test$S.out; bash block-proof/test.sh middle > block-proof/test-middle$S.out
