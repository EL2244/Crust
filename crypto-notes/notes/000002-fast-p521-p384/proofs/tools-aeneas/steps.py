#!/usr/bin/env python3
"""steps.py CODE: prints Fastp/Steps.lean, the table STEPS of chains.rs, which is too long for Aeneas."""
import re, sys
read = lambda f: re.sub(r"//.*", "", open(f"{sys.argv[1]}/rust/src/{f}").read())
codes = re.search(r"numbers!\(Code, 0; (.*?)\)", read("machine.rs"))[1].split()
n, body = re.search(r"static STEPS: \[\(Code, \[u8; 4\]\); (\d+)\] = \[(.*?)\n\];", read("chains.rs"), re.S).groups()
ROW = r"\((\w+), \[(\d+), (\d+), (\d+), (\d+)\]\),"
rows = re.findall(ROW, body)
assert len(rows) == int(n) and not re.sub(ROW, "", body).strip() and all(int(x) < 256 for r in rows for x in r[1:])
words = [sum(x << 8 * i for i, x in enumerate([codes.index(c), *map(int, r)])) for c, *r in rows]
parts = [words[i:i + 100] for i in range(0, len(words), 100)]
print(f"""import Aeneas
/-! The table STEPS of chains.rs (written by tools-aeneas/steps.py): a code and four bytes in each number -/
open Aeneas Aeneas.Std Result

def chains.rows : List (List Nat) := [
{(","+chr(10)).join("  " + str(p) for p in parts)}]
def chains.row (x : Nat) : U64 × Array U8 4#usize :=
  (⟨.ofNat _ (x % 256)⟩, Array.make 4#usize [⟨.ofNat _ (x >>> 8)⟩, ⟨.ofNat _ (x >>> 16)⟩, ⟨.ofNat _ (x >>> 24)⟩, ⟨.ofNat _ (x >>> 32)⟩])
def chains.STEPS : Result (Array (U64 × Array U8 4#usize) {n}#usize) :=
  ok (Array.make {n}#usize (chains.rows.flatten.map chains.row) (by rw [List.length_map]; decide +kernel))""")
