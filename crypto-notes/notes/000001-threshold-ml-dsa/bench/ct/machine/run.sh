#!/bin/bash
# run.sh BUILD OUT GROUP [options of tools/ct/run.py]: times one group of calls; BUILD is the folder of build.sh, and OUT gets cells.csv. SSBD= leaves store bypass on.
H=$(dirname "$(realpath "$0")"); T=$H/../../../../../tools/ct; B=$1 O=$2 G=$3; shift 3; short="--seconds 10 --least 100 --finer 5" long="--seconds 30 --least 72 --finer 0" from=calls
case $G in
  parts) only="quorum-65 " o="--seconds 4 --finer 4" from=parts;;
  sign) only=" (begin|sign2|sign3)$|quorum-65 (make|control_sign2)$" o=$short;;
  sign1) only=" sign1$" o=$long;;
  keygen) only="quorum-65 keygen(0|1|[5-9]|1[0-68]|2[045])$" o=$short;;
  caller) only="caller " o=$short;;
  reshare) only="quorum-65 (join|leave)" o=$short;;
  batch) only="quorum-65 (assist[023]|batch(0|8|9|11|13|15))$" o=$short;;
  long) only="quorum-65 (keygen([234]|19|2[167])|batch19)$" o=$long;;
  *) sed -n 2p "$0"; exit 2;;
esac
# As the calling programs: SSBD on Intel's cores, but for Skylake-SP, Cascade Lake (model 85) and Sapphire Rapids (143).
awk '/^vendor_id/ {v = $3} /^cpu family/ {f = $4} /^model\t/ {exit !(v == "GenuineIntel" && !(f == 6 && ($3 == 85 || $3 == 143)))} END {if (v != "GenuineIntel") exit 1}' /proc/cpuinfo && o="$o ${SSBD---ssbd}"
make -s -C $T OUT=build
python3 $T/run.py $O $(for p in $B/$from/*; do echo $B/@/${p##*/}.so:$p; done) --only "$only" --rounds 1 $o "$@" | tee $O.log
# The operations named control_ have to differ, and nothing else may.
! grep '^moulin.*control_' $O.log | grep -qv ' differs ' || { echo "FAIL: a control did not differ"; exit 1; }
read -r verdict cells < <(tail -n 1 $O.log | sed 's/ [^ ]*control_[^ ]*//g'); case "$verdict $cells" in "FAIL " | PASS*) echo PASS;; *) exit 1;; esac
