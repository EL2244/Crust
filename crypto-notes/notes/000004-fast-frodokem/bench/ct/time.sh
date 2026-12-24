#!/bin/bash
# time.sh GROUP OUT CPUS LABEL: the timing test of one group of operations, in about 15 minutes on four idle cores.
# After build.sh and make -C tools/ct at the root of the repository. Writes OUT/cells.csv and OUT/figures.csv.gz.
set -u
here=$(cd "$(dirname "$0")" && pwd); kit=${KIT:-$here/../../../../tools/ct}
short="--seconds 8 --finer 5 --rounds 2"; long="--seconds 20 --finer 10 --rounds 1 --least 100"; four='(load|keygen|encaps|decaps)'
case $1 in
codec) lib=parts only='sample|decode|message|difference|select|pack|bytes_eq' how=$short ;;
routines) lib=parts only='derive|excess|unread|noise|words|draw|keccak|squeeze|sponge|rows|aes|prepare|tile' how=$short ;;
small) lib=whole only="(640|976)-AES $four|640-AES (expand|repeat)" how=$long ;;
middle) lib=whole only="(1344-AES|640-SHAKE) $four" how=$long ;;
large) lib=whole only="(976|1344)-SHAKE $four" how=$long ;;
repeat) lib=whole only='(640-AES|976-AES|640-SHAKE) repeat' how='--seconds 40 --finer 10 --rounds 3 --target 0 --least 100' ;;
copy) lib=parts only='excess|unread|noise|difference_long' how='--seconds 15 --finer 5 --rounds 2 --calls 60000' ;;
keccak) lib=parts only=keccak how='--seconds 15 --finer 5 --rounds 2 --calls 60000' ;;
planted) lib=whole only='(640-AES|1344-SHAKE) decaps' how=$long ;;  # after early-exit.sh
padded|bare) lib=$1 only=. how='--seconds 8 --finer 6 --rounds 1 --calls 80000' cache=:glibc.malloc.tcache_count=0 ;;  # after allocator.sh
*) echo "groups: codec routines small middle large repeat copy keccak planted padded bare" >&2; exit 2 ;;
esac
# The allocator keeps its pages, so that no page fault falls inside an operation.
export GLIBC_TUNABLES=glibc.malloc.trim_threshold=268435456:glibc.malloc.mmap_threshold=33554432${cache:-}
python3 "$kit"/run.py "$2" "${BUILT:-$here/out}"/$(uname -m)/@/"$lib".so --inputs "$here"/classes.py \
    --only "$only" --cpus "$3" --label "$4" $how "${@:5}"
