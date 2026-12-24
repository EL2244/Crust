#!/bin/bash
# time.sh GROUP BUILT OUT CPUS LABEL [OPTION...]: the timing test of one group of cases, in about 15 minutes on four idle cores.
# BUILT is a folder made by build.sh, such as out/release. Writes OUT/cells.csv and OUT/figures.csv.gz.
#   q31 q48 short   calls under 50,000 cycles      base   those of them that have a form for AVX2, without it
#   middle long longer   steps of the protocol          planted   the planted leaks
#   further   some classes alone: words that look like pointers, short vectors, equal inputs
set -u
here=$(cd "$(dirname "$0")" && pwd); kit=$here/../../../../tools/ct; so=$2/@/x.so
quick='--seconds 5 --finer 3 --rounds 2'; slow='ext_inv|slot_round'; four='keccak_four|hash_four|stream|merkle'
slowest='--seconds 25 --finer 15 --rounds 1 --least 100 --no-controls --classes :(random|fixed|0|high|-1|small)$|rel:'
libs=$so:best; how="$quick --no-controls"
case $1 in
q31) only=" (?!$slow)\w*_31$" how=$quick ;;
q48) only=" ((?!$slow)\w*_48|gauss|coset|cbd_bits|shuffle)$" ;;
short) only=" (fp_(mul|sqr|add|wide|decode|fold|pow)|keccak|hash_.*|shake|$four|(hash|pw|tok)_near|tok_b64|tok_mac|api_mixed)$"
    ! grep -qs avx512vl /proc/cpuinfo || [ $(basename $2) = whole ] || libs+=" $so:v3,${four//|/,}" ;;
base) only=" ((zq_mul|zq_dot|acc|ntt_fwd|ntt_inv|rs|rows|project)_..|fp_(mul|sqr|pow)|keccak|shake|$four|gauss|coset)$" libs=$so:base ;;
middle) only=" (($slow).*|fp_(lanes|inv|all)|pw_(harden|door)|tok_client|(api|app)_near.*|step_(slot.*|evaluate_v192|(answer|flat|finalize|draw|client|ranges)_p192t))$"
    how='--seconds 12 --finer 6 --rounds 1 --least 100 --no-controls' ;;
long) only=' step_(evaluate_p192t|(answer|flat|draw)_v192|(finalize|client)_v192t)$' how=$slowest ;;
longer) only=' step_(commit.*|key.*|ranges_v192|finalize_b192)$' how=$slowest ;;
further) only=" ((?!$slow)\w*_48|slot_lift_31|fp_(add|mul)|gauss|coset|cbd_bits|shuffle|step_(slot|commit|client|key|answer)_.*)$"
    how='--seconds 12 --finer 0 --rounds 1 --least 100 --no-controls --classes address|small|middle|equal|opposite' ;;
planted) only=' (leak_(branch|once|index)|ok_mask)$' how+=' --planted' ;;
*) sed -n '2,6s/^# //p' "$0" >&2; exit 2 ;;
esac
# The allocator keeps its pages, so that no page fault falls inside a call.
export GLIBC_TUNABLES=glibc.malloc.trim_threshold=268435456:glibc.malloc.mmap_threshold=33554432
python3 $kit/run.py $3 $libs --inputs $here/classes.py --only "$only" --cpus $4 --label "$5" $how "${@:6}"
