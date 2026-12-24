#!/bin/bash
# code (with its constants, without the KEM), static RAM and largest stack frame of device.c for Cortex-M4, in kB (compiled, not run)
export LC_ALL=C
set -e; cd "$(dirname "$0")"; A=$(mktemp -d); trap 'rm -rf "$A"' EXIT; mkdir "$A/inc"; printf '#include <stddef.h>\nvoid*memcpy(void*,const void*,size_t);void*memset(void*,int,size_t);int memcmp(const void*,const void*,size_t);\n' > "$A/inc/string.h"; : > "$A/inc/stdlib.h"
edits() { s=$1; shift; for e; do sed -e "$e" "$s" | cmp -s - "$s" && { printf '%s: no match for %s\n' "$s" "$e" >&2; exit 1; }; set -- "$@" -e "$e"; shift; done; sed "$@" "$s" || exit 1; }   # sed, and each edit must take
edits blake3.h 's/_Pragma("GCC unroll 7")//' > "$A/blake3.h"; cp device.c "$A/dev.c"
kb(){ echo $(size "$A/$1.o" | tail -1) $(cut -f2 "$A/$1.su" | sort -n | tail -1) | awk '{printf "code %.1f, static RAM %.1f, frame %.1f",$1/1e3,($2+$3)/1e3,$NF/1e3}'; }
for c in 1 22; do clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -Os -ffreestanding -fstack-usage -I"$A/inc" -DCMAX=$c -w -c "$A/dev.c" -o "$A/dev$c.o"; echo "test shape, up to $c cells: $(kb dev$c)"; done
# release shape: no switches, one ledger, small helpers not inlined
for k in 1 2; do edits "$A/dev.c" 's/&&!(off>>(k)&1)//' 's/off>>oMEMO&1&&p<e/0/' 's/!(off>>oLX&1)/1/' "s/ledger==1/$k==1/g" "s/ledger==2/$k==2/g" 's/^static const u8\*T(/__attribute__((noinline)) static const u8*T(/' 's/^static int parent/__attribute__((noinline)) static int parent/' 's/^static u64 R(/__attribute__((noinline)) static u64 R(/' 's/^static void N(/__attribute__((noinline)) static void N(/' 's/^static void H(/__attribute__((noinline)) static void H(/' 's/cnt\[[0-3]\][-+=]*[a-z0-9-]*;/;/g' > "$A/rel.c"
clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -Oz -ffreestanding -fstack-usage -I"$A/inc" -DCMAX=1 -w -c "$A/rel.c" -o "$A/rel.o"; echo "release shape, ledger $k: $(kb rel)"; done
