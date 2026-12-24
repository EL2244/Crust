#!/bin/bash
# audit_controls.sh: plants faults in a module of its own, one at a time; tools/Audit.lean has to report each.
cd "$(dirname "$0")/.." || exit 1; f=Witness/Planted.lean; h=base/NistP/Edge/include/stddef.h; n=0; miss=0
trap 'rm -f "$f" Witness/planted.[Sc] .lake/build/lib/lean/Witness/Planted.*; [ ! -e $h.kept ] || mv "$h.kept" "$h"' EXIT
try() { printf 'import TCB.Observer\nimport Proof.Routine.Extract\nimport NistP.Edge.Include\nimport NistP.Read.Text\nimport Gen.Text.Units\nopen Lean Elab Command Isa.Core\nnamespace PQ\n%s\nend PQ\n' "$2" > $f; rm -f .lake/build/lib/lean/Witness/Planted.*; lake build Witness.Planted > /dev/null 2>&1; eval "$3"
  lake env .lake/build/bin/audit Witness.Planted | grep -q "$1" || { echo "MISSED $1: $2"; miss=$((miss + 1)); }; n=$((n + 1)); }
text() { printf '#include "fastp_asm.h"\nFASTP_TEXT f_a\nFASTP_LOCAL f_a\n  %s\n  retq\nFASTP_END f_a\nFASTP_TEXT\n' "$1" > Witness/planted.S; }
lake build audit > /dev/null || exit 1
text 'incq %rax'; try ' 0 findings' 'x86_program p "planted.S" seen_by PQ.observer'
text 'incq %rax'; try 'CHANGED' 'x86_program p "planted.S" seen_by PQ.observer -- again' "text 'decq %rax'"
text 'incq %rax'; try 'PROGRAM' 'x86_program q "planted.S" seen_by PQ.observer
def p : Program := { q with labels := [] }'
unit() { echo "unsigned long fastpq_f(unsigned long a) { return a + $1; }" > Witness/planted.c; }
line="c_program p $(grep -o '"[^"]*"' Gen/Text/avx2.lean | head -n 1) \"planted.c\""; read='run_cmd discard (Isa.readSource "planted.c")'
unit 1; try ' 0 findings' "$line"
unit 1; try 'CHANGED' "$line -- again" 'unit 2'
unit 1; try 'PROGRAM p' "/-
$line
-/
$read
def p : NistP.Edge.Program := ⟨[(\"fastpq_f\", ⟨1, 1, .ret (.get 0)⟩)], []⟩"
unit 1; try 'PROGRAM .* outside' "$read"
unit 1; try ' 0 findings' 'c_text t "planted.c"'
unit 1; try 'TEXT t' "/-
c_text t \"planted.c\"
-/
$read
def t : List String := [\"int\"]"
wrong='c_text t "planted.c"
def _root_.Challenge.reading : Prop := ∀ e ∈ [("narrow:domain", t, Port.wipeText)], e = e'
unit 1; try 'READING .*wipeText is not paired' "$wrong"
unit 1; try 'READING omits .*kemText' "$wrong"
cp $h $h.kept; try 'TEXT <stddef.h>' 'theorem a : 1 = 1 := rfl' "echo >> $h"; mv "$h.kept" "$h"
echo "$n inputs, $miss not judged as expected"; [ $miss = 0 ]
