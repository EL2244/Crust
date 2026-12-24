# The feature words (c/fastp.h, hexadecimal) under which drive.c runs on this processor: its main calls (cpus), its further calls (more), the other methods (methods)
# and, on AArch64, its main calls with the keys for pointer authentication on (keys). Words from 10000 on have routines, for the cores named in c/curve.c.
has() { grep -qw -m1 $1 /proc/cpuinfo; }
if [ $(uname -m) = aarch64 ]; then cpus=4 more=4      # neon
  ! has dit || { cpus="4 c 10c 1010c 1018c 5010c"; more="4 10c"; }      # with DIT; words; Apple M2, Apple M4, Neoverse V1
  ! has dit || ! has sb || cpus="11c $cpus"
  ! has sve2 || ! has sb || { cpus="$cpus 804 91c 1091c"; more="$more 91c"; }      # sve; Neoverse N3
  ! has sve2 || ! has sb || [ $(cat /proc/sys/abi/sve_default_vector_length) != 16 ] || cpus="$cpus 5091c"      # Neoverse V2
  methods=$more keys=$(echo $cpus | tr ' ' '\n' | grep -xE '4|1018c|.091c|5010c')
else cpus="2 22 10002 10022 10122" more="2 22" methods="2 22"      # mulx, avx2; Skylake, Zen 3, Zen 2
  # ifma as set for Ice Lake, other Intel cores, Sapphire, Granite and Emerald Rapids; ifma128; ifma for Zen 4 and Zen 5; then these cores with routines
  ! has avx512ifma || { cpus="$cpus 3 203 243 603 2203 4203 23 a3 10003 10243 10603 12203 10023 100a3"; more="$more 203 2203 4203 a3"; methods="$methods 243 4203 a3"; }
fi
