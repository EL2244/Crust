#!/bin/sh
# same.sh OBJECT PROGRAM: fails unless PROGRAM (ELF, linked, with all symbols) holds the code and constants of OBJECT,
# made by gcc -c asm/machine_*.S. It links OBJECT at the addresses that they have in PROGRAM, and compares the bytes.
set -e
case $(readelf -h "$1") in *AArch64*) t=aarch64-linux-gnu- ;; *) t=x86_64-linux-gnu- ;; esac
d=$(mktemp -d); trap 'rm -r "$d"' EXIT
fail() { echo "$program: $*"; exit 1; }
# symbols FILE: address and name, without the prefix that the crate adds
symbols() { ${t}nm "$1" | awk 'NF == 3 { sub(/^rust_[0-9_]*fastp/, "fastp", $3); print $1, $3 }' | sort; }
# at KIND: the address in PROGRAM of the symbol of that kind with which a section of OBJECT begins
at() {
	s=$(${t}nm "$object" | awk -v kind=$1 '$1 ~ /^0+$/ && $2 == kind { print $3 }')
	[ -z "$s" ] || awk -v s="$s" '$2 == s { print "0x" $1; n++ } END { exit n != 1 }' "$d/symbols"
}
object=$1 program=$2
symbols "$program" > "$d/symbols"
text=$(at T) && data=$(at r) && [ -n "$text" ] || fail "the symbols of $object are missing, or there twice" # AArch64 has no constants
echo "SECTIONS { .text $text : { *(.text) } .rodata $data : { *(.rodata) } /DISCARD/ : { *(*) } }" > "$d/ld"
${t}ld -T "$d/ld" -e 0 -o "$d/linked" "$object" || fail "$object does not fit at these addresses"
for s in .text:$text ${data:+.rodata:$data}; do
	${t}objcopy -O binary -j ${s%:*} "$d/linked" "$d/want"
	${t}objcopy -O binary -j ${s%:*} "$program" "$d/have"
	start=0x$(${t}objdump -h "$program" | awk -v s=${s%:*} '$2 == s { print $4 }')
	n=$(wc -c < "$d/want")
	cmp -s -n $n -i 0:$((${s#*:} - start)) "$d/want" "$d/have" || fail "${s%:*} differs from $object"
	echo "$program: $n bytes of ${s%:*} are the same"
done
[ "$(symbols "$d/linked" | grep ' fastp_run_')" = "$(grep ' fastp_run_' "$d/symbols")" ] || fail "functions are at other places than in $object, or there twice"
