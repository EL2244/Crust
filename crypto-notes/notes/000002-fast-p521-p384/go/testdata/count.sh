#!/bin/sh
# Prints the counts of README.md: lines of files, and instructions of each unit (a macro counts as one).
# From the package: sh testdata/count.sh
export LC_ALL=C
wc -l $(ls *.go *.s _asm/*.go _asm/arm64/*.go | grep -v _test.go)
for f in *.s; do
	awk -v f=$f '/^TEXT/ {name[++u] = $2} u && /^\t[A-Z]/ {n[u]++; all++}
		END {for (i = 1; i <= u; i++) {print f, name[i], n[i]; small += n[i] <= 75}; print f ":", all, "instructions,", small, "of", u, "units within 75"}' $f
done
