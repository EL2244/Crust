#!/bin/bash
# time.sh BUILT OUT GROUP [options of run.py]: times one group of operations on the adapters of build.sh, in 5 to 15 minutes on four idle cores.
# TARGET=n picks another target than the processor's (fastpq.h). Needs make -C tools/ct at the root of the repository.
here=$(cd "$(dirname "$0")" && pwd); built=$1 out=$2/$3 group=$3; shift 3
case $group in
hashes) only='sha3 (sha|pieces)' ;;
kem512) only='mlkem512 (keygen$|enc|dec|prep)' ;;
kem) only='mlkem768 |mlkem1024 (keygen$|enc|dec|prep)' ;;
dsa65) only='plain.*mldsa65 (prepare_sk|sign_s)|marked.*mldsa65 (keygen|sign)' ;;
dsa44-87) only='plain.*mldsa(44|87) (prepare_sk|sign_s)|marked.*mldsa(44|87) (keygen|sign|sign_prepared_mu|sign_refusals)$' ;;
some) only='shake256|768 (keygen|encaps|decaps)$|65 (sign_s|keygen|sign_prepared_mu|sign_refusals)$' ;;
revealed) only='65 sign_(hints|challenge)' ;; # these vary what signing may reveal, and differ
zeros) only='512 decaps$|65 sign_s$|(65|87) sign_prepared_mu'; set -- --classes '(S|S2|T0):(random|0|low|high)' --seconds 15 --rounds 3 --target 0 --finer 0 --calls 200000 "$@" ;;
encoded) only='65 sign_s_encoded'; set -- --classes S1:0 --seconds 1 --rounds 1 --finer 12 --processes 24 "$@" ;;
*) echo 'groups: hashes kem512 kem dsa65 dsa44-87 some revealed zeros encoded' >&2; exit 2 ;;
esac
python3 $here/../../../../tools/ct/run.py $out $built/@/plain.so${TARGET:+:$TARGET} $built/@/marked.so${TARGET:+:$TARGET} --inputs $here/classes.py \
  --only "$only" --seconds 8 --rounds 2 --finer 5 --target 0.0003 "$@"
