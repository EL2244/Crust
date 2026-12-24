#!/bin/bash
# scan.sh DIR [ROUNDS [JOBS]]: looks for secrets in live processes of ../../../go after their calls (scan_test.go; Linux, ptrace of children), in each field that the processor runs
# (FIELDS names others), with the tag purego, with cgo linked, and, as a control, in each field of a copy that clears neither the stacks, nor a spent scalar, nor, at the end of a call, the registers.
# Cases: parked (100 goroutines make a call and wait); 20,000 calls, a goroutine each, with garbage: quiet (no signals), urg (preemption signals), load (and the profiler's),
# big and quietbig (on grown stacks).  Prints processes by case: with a whole secret, with words only, where, and for the package
# as built by default in which form.  Fails if such a process holds a whole secret, a process of the control none, or one is missing.  BUILT=1 takes the four test programs in DIR as they are.
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "${1:?DIR}"; dir=$(realpath "$1")
[ -n "$BUILT" ] || echo "{\"Replace\":{\"$(go env GOROOT)/src/runtime/scanwhere.go\":\"$here/where.go\"}}" > $dir/overlay.json
[ -n "$BUILT" ] || for v in package purego cgo control; do
    rm -rf "${dir:?}/$v"; cp -r $here/../../../go $dir/$v; cp $here/scan_test.go $dir/$v
    [ $v = cgo ] && printf 'package fastp\n\nimport _ "runtime/cgo"\n' > $dir/$v/cgo_test.go
    [ $v = control ] && { perl -0pi -e 's/\tclearRegisters\(\)\n\twipeStack\(true\)\n// or die' $dir/$v/noerase.go && perl -0pi -e 's/\twipeSignalStack\(\)\n// or die' $dir/$v/pin.go &&
        perl -0pi -e 's/\t\tclear\(k\[:\]\).*\n// or die' $dir/$v/ecdh.go || exit 2; }
    (cd $dir/$v && CGO_ENABLED=$([ $v = cgo ] && echo 1 || echo 0) go test -overlay ../overlay.json -trimpath -vet=off -tags "$([ $v = purego ] && echo purego)" -c -o ../$v.test .) || exit 2
done
has() { grep -q -w $1 /proc/cpuinfo && echo $2; }
set -- ${2:-8} ${3:-2} ${FIELDS:-$(has avx512ifma ifma) $(has avx2 avx2) $(has sve2 sve2) $(has asimd 'neon words')}
ops="sign signnil keygen ephemeral ecdh with"
{ for op in $ops; do for f in ${@:3}; do echo control $f $op parked,load,quiet; done; done
  for r in $(seq $1); do for op in $ops; do
      for v in $(printf 'package:%s ' ${@:3}) purego:go cgo:$3; do echo ${v%:*} ${v#*:} $op parked,load,urg,big,quiet,quietbig; done; done; done; } |
    xargs -P $2 -L 1 bash -c 'GOMAXPROCS=8 SCAN_FIELD=$2 SCAN_OPS=$3 SCAN_SCENS="${4//,/ }" $0/$1.test -test.timeout 3h -test.run "TestResidue$" | sed -n "s/^M/$1/p"' $dir > $dir/raw.txt
python3 - $dir/raw.txt $((36 * ($# - 2) + 72 * $1 * $#)) <<'E'
import collections, platform, re, sys
T = collections.defaultdict(collections.Counter)
for l in open(sys.argv[1]):
    v, field, case, whole, part, error, a, b, where = re.match(r"(\w+) (\w+) \d+ \w+ (\w+) .*memory: whole (\d+) part (\d+) .*registers(.*?): whole (\d+) part (\d+) .*words at map\[(.*)\]", l).groups()
    for t in (T[v, field, case], T[v, field, "all"]):
        t.update(processes=1, whole=whole != "0", words=whole == "0" and part != "0", registers=a + b != "00", unread=bool(error))
        t.update({"in " + re.sub(r"\d+$", "", x.rsplit(":", 2)[0]) for x in where.split()})
        if v == "package": t.update({"in form " + x.split(":")[1] for x in where.split()})
for k, t in sorted(T.items()): print(platform.machine(), *k, *(f"{n} {c}," for n, c in t.items() if c or n[:3] != "in " and n != "unread"))
A = {k[:2]: t for k, t in T.items() if k[2] == "all"}
sys.exit(sum(t["processes"] for t in A.values()) != int(sys.argv[2]) or
         any(t["unread"] or v == "package" and t["whole"] or v == "control" and t["whole"] < t["processes"] for (v, _), t in A.items()))
E
