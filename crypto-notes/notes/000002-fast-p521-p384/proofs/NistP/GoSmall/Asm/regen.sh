#!/bin/sh
# regen.sh dump PACKAGE_DIR: reads all units out of Go's binaries (needs Go and GNU binutils).  regen.sh certs: finds functions and certificates (needs the Lean tools).
cd "$(dirname "$0")"; set -e
case $1 in
dump) python3 dump.py "$2" amd64 ifma.S; python3 dump.py "$2" amd64 avx2.S avx2; python3 dump.py "$2" amd64 slow.S slow; python3 dump.py "$2" arm64 neon.S
  for arch in amd64:ifma amd64:avx2 amd64:slow arm64:neon; do      # the same instructions under pie; under -dynlink (plugins) the assembler takes addresses of variables from the GOT
    GOFLAGS="$GOFLAGS -buildmode=pie" python3 dump.py "$2" ${arch%:*} .other ${arch#*:} > /dev/null; cmp .other ${arch#*:}.S
    GOFLAGS="$GOFLAGS -asmflags=-dynlink" python3 dump.py "$2" ${arch%:*} .other ${arch#*:} > /dev/null; sed 's/^  mov \(Lgo_.*(%rip),%rax\)$/  lea \1/' .other | cmp - ${arch#*:}.S
  done; rm .other; python3 text.py;;
certs) unset LEAN_STACK_SIZE_KB      # the searches start many threads
  for x in cut spans write loops; do python3 planes.py $x; done; sh pairs.sh
  triox neon.S trios.fn | { ! grep false; }; python3 trios.py; triorx neon.S runs.fn | { ! grep false; }; python3 runs.py
  sixx neon.S sixes.fn | { ! grep false; }; python3 sixes.py
  python3 ../../../tools-machine/stage.py lean sixes.stages -o .; rm -f sixes/*.spec
  for s in Trios/*.stages Turns/*.stages; do python3 ../../../tools-machine/stage.py lean $s -o ${s%/*}; done; rm -f Trios/*/*.spec Turns/*/*.spec;;
esac
