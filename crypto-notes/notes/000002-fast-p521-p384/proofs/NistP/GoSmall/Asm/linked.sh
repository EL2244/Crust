#!/bin/sh
# linked.sh PACKAGE_DIR GOARCH BINARY [avx2|slow]: compares the units in another link of the package with ifma.S, avx2.S, slow.S or neon.S, function by function.
# The package is imported as fastp or under a path that ends in /fastp; units that the linker dropped are named.
here=$(cd "$(dirname "$0")" && pwd); t=$(mktemp) || exit 1; trap 'rm -f "$t"' EXIT; LINKED=$3 python3 $here/dump.py "$1" $2 $t $4 || exit 1
python3 - $t $here/$([ $2 = arm64 ] && echo neon || echo ${4:-ifma}).S <<'E'
import re, sys
head = r'^(?!\w+_\d\d?:)'      # not a label within a function
parts = lambda f: dict(re.findall(head + r'(Lgo_\w+):\n(.*?)(?=' + head + r'Lgo_\w+:|^FASTP_RODATA|\Z)', open(f).read(), re.M | re.S))
a, b = map(parts, sys.argv[1:])
bad = [k for k in a if a[k] != b.get(k)]
print(len(a), 'functions and constants, different:', bad, 'not linked:', [k for k in b if k not in a])
sys.exit(bool(bad) or not a)
E
