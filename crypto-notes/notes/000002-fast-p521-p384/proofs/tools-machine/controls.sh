#!/bin/bash
# controls.sh [WORD..]: runs the controls that seed faults, all or those whose command contains a WORD, one after the other.  After a complete build and its audit (verify.sh).
# Each but the last has an unchanged case that has to be accepted.  The output is kept in .lake/controls; the exit status is 1 if a control fails.
# It copies the output of two controls to results/.
cd "$(dirname "$0")/.."; export PATH=$PWD/.lake/build/bin:$PATH; mkdir -p .lake/controls tools-machine/results; bad=0
${LAKE:-lake} build symx symx64 stagex lanex strictx edgex quietx wordx > .lake/controls/build.log || { tail .lake/controls/build.log; exit 2; }
while read -r arch cmd; do
  [ $# = 0 ] || grep -qF "$(printf '%s\n' "$@")" <<< "$cmd" || continue
  [ $arch = any ] || [ $arch = $(uname -m) ] || { echo "skipped, needs $arch: $cmd"; continue; }
  log=.lake/controls/$(tr -c 'A-Za-z0-9\n' - <<< "$cmd").log
  if bash -c "$cmd" > $log 2>&1 < /dev/null; then echo "as expected: $cmd"; else echo "FAILS ($log): $cmd"; bad=1; continue; fi
  case $cmd in *sysv_faults*) cp $log tools-machine/results/sysv_faults.txt;; *seeded_audit*) cp $log tools-machine/results/seeded_audit.txt;; esac
done <<'E'
any     python3 tools/strict_faults.py
any     python3 tools/sysv_faults.py
any     lake env python3 tools-divstep/search_faults.py
any     lake env python3 tools-machine/stages_controls.py
any     python3 tools-machine/seeded_audit.py .lake/controls/audit
any     lake env python3 NistP/Protocol/Standards/faults.py
any     python3 NistP/Edge/test/shake.py
any     python3 NistP/Edge/test/quiet.py
x86_64  python3 NistP/Edge/test/seeded.py
x86_64  bash NistP/Small/check.sh refused
x86_64  bash NistP/GoSmall/check.sh refused
x86_64  bash NistP/GoSmall/Asm/seeded.sh
any     bash NistP/GoSmall/Words/bits_faults.sh ../../../../go
any     bash NistP/GoSmall/Words/ifma_faults.sh
any     bash NistP/GoSmall/Words/modulus_seeded.sh go
any     python3 NistP/GoSmall/Words/elements_faults.py ../go
x86_64  bash tools-aeneas/controls.sh ../code/small rust
E
exit $bad
