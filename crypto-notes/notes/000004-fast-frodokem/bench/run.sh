#!/bin/bash
# run.sh > raw/CPU.txt: times what build.sh built, three times over, one library and one operation a process,
# each on the quietest core. About twenty minutes.
# [VARIANT=WORD] run.sh others > raw/others/CPU.txt: only whole operations, each beside the other libraries. VARIANT
# is the choice of routines for a processor that does not report its model.
# run.sh pages > raw/pages/CPU.txt: decapsulation from copies of the code in other pages (pages.c). Five minutes.
# run.sh ports > raw/ports/CPU.txt: aarch64, the mixes of instructions and the routines. Two minutes.
# run.sh trim > raw/trim/CPU.txt: the crate's operations, also with glibc told to keep freed memory (ours-kept).
# run.sh sibling > raw/sibling/CPU.txt: decapsulation beside a load on the other thread of the core. Four minutes.
# GATE=1 drops samples with a busy sibling thread also where the system reports one thread a core.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); cd "$here/out" || exit
has() { grep -qwm1 -- "$1" /proc/cpuinfo; }
pin() { taskset -c "$(python3 "$here/quiet.py")" "$@"; }
# Exit status 3 says that the sibling thread was busy.
retry() { for _ in 1 2 3 4 5 6 7; do pin "$@"; [ $? = 3 ] || break; done; }
solo() { retry ./solo "$@"; }
kb() { retry ./kb "$@"; }
after() { retry ./after "$@"; }
# each PROGRAM LIBRARY 'SETS' OPERATIONS...
each() {
  local program=$1 lib=$2 sets=$3 s o; shift 3
  for s in $sets; do for o in "$@"; do $program "./$lib.so" "FrodoKEM-$s $o"; done; done
}
all() { ./solo "./$1.so" | grep -E "${2:-.}" | while read -r o; do solo "./$1.so" "$o"; done; }
# option PROGRAM NAME 'SETS' VARIABLE=VALUE...: ours-options.so under these variables
option() {
  local program=$1 name=$2 sets=$3; shift 3
  (export LABEL="ours-$name" "$@"; each "$program" ours-options "$sets" $held)
}
aes="640-AES 976-AES 1344-AES" shake="640-SHAKE 976-SHAKE 1344-SHAKE" held="keygen encaps decaps"
bytes="keygen import+encaps decaps" others=$(ls oqs-*.so team-*.so 2> /dev/null | sed 's/\.so$//')
V=FASTFRODO_VARIANT D=FASTFRODO_CPU_DISABLE

echo "# $(lscpu | sed -n 's/^Model name: *//p'), $(lscpu | sed -n 's/^Thread(s) per core: *//p') thread(s) a core"
rm -f idle.best ./*.case
if [ -n "${GATE:-}" ] || [ "$(cat /sys/devices/system/cpu/smt/active 2> /dev/null)" = 1 ]; then
  for _ in 1 2 3 4 5 6 7 8; do pin ./solo calibrate; done
  export GATE=1
fi
if [ "${1:-}" = pages ]; then
  pages() { pin ./pages "$@"; }
  for l in ours ours-options; do nm -nS $l.so | sed -n "s/^0*\(.*\) 0*\(.*\) t fastfrodo_frodo_\(aes_.*\)/routine $l \3 \1 \2/p"; done
  each pages ours "$aes" decaps
  for v in inner no-inner; do held=decaps option pages $v "$aes" $V=$v; done
  exit
fi
if [ "${1:-}" = ports ]; then
  for _ in 1 2 3; do all ports; all kernels; done
  exit
fi
if [ "${1:-}" = trim ]; then
  for _ in 1 2 3; do for s in $aes $shake; do for o in keygen import+encaps load+decaps encaps decaps; do
    each solo ours $s $o
    (export LABEL=ours-kept MALLOC_TRIM_THRESHOLD_=1000000000 MALLOC_MMAP_THRESHOLD_=16000000; each solo ours $s $o)
  done; done; done
  exit
fi
if [ "${1:-}" = sibling ]; then
  grep -q '[,-]' /sys/devices/system/cpu/cpu0/topology/thread_siblings_list || { echo "needs two threads a core" >&2; exit 64; }
  sibling() { retry ./sibling "$@" "$load"; }
  for _ in 1 2 3 4 5 6 7; do for load in idle chain wide sort same; do for v in inner no-inner; do
    held=decaps option sibling $v "976-AES 976-SHAKE" $V=$v
  done; done; done
  exit
fi
if [ "${1:-}" = others ]; then
  cat wolf-*.txt 2> /dev/null
  wolf=$(ls wolf-*.so 2> /dev/null | sed 's/\.so$//')
  # beside PROGRAM SET OPERATION LIBRARIES...
  beside() {
    local l
    (export LABEL=ours "$V=${VARIANT:-}"; each "$1" "ours${VARIANT:+-options}" "$2" "$3")
    for l in "${@:4}"; do each "$1" "$l" "$2" "$3"; done
  }
  for _ in 1 2 3; do for s in $aes $shake; do
    for o in $bytes; do beside solo $s $o $others $wolf; done
    for o in encaps load+decaps; do beside solo $s $o $wolf; done
    for o in import load seed+decaps; do beside solo $s $o; done
    [ "${s%-*}" != 976 ] || for o in $bytes; do beside kb $s $o $others $wolf; done
  done; done
  exit
fi
for _ in 1 2 3; do
  all ours
  for l in $others; do all "$l"; done
  option solo options "$aes $shake"
  option solo inner "$aes" $V=inner
  option solo no-inner "$aes" $V=no-inner
  all kernels
  [ ! -e s2n.so ] || all s2n
  if [ "$(uname -m)" = x86_64 ]; then
    option solo baseline "$aes $shake" $D=avx512,vaes
    if grep -qEm1 '^model\s*: (85|106)$' /proc/cpuinfo && has avx512vl; then
      option solo 512 "$aes $shake" $D=zmm-hint
      for p in kb after; do held=decaps option $p 512 "976-AES 976-SHAKE" $D=zmm-hint; done
    fi
    if has avx512_vnni && has vaes; then
      each solo ours-madd "976-AES 976-SHAKE" $held
      all kernels-madd 'vnni|wino|_vl/|rows_.*vl'
      for v in vnni wino vl; do option solo $v 976-AES $V=$v; done
      for v in vnni wino vl inner no-inner; do for p in kb after; do
        held=decaps option $p $v 976-AES $V=$v
      done; done
      all ports
    fi
  else
    option solo baseline "$aes $shake" $D=sha3
    option solo mla "976-AES 976-SHAKE" $V=mla
  fi
  for l in ours $others; do
    each kb "$l" "$aes $shake" $bytes
    each after "$l" "976-AES 976-SHAKE" decaps
  done
done
