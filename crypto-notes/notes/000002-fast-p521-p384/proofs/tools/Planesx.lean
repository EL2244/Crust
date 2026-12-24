import NistP.GoSmall.Check.Find
import NistP.GoSmall.Check.Pieces
import Isa.Text
import Isa.Word.Text
import Lean.Data.Json
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.GoSmall.Asm

structure Cut where
  name : String
  ins : List (List Nat)
  out : List Nat
  deriving Lean.FromJson
/-- Places are (0, register, lane) or (1 + window, word, 0). -/
structure Part where
  label : String
  (first last : Nat)
  consts : List (Nat × Nat)
  ptrs : List (Nat × Nat × Nat)
  runs : List (Nat × Nat × Nat × Bool)
  (ins outs : List (Nat × Nat × Nat))
  cuts : List Cut
  keep : List Nat
  deriving Lean.FromJson

/-- planesx FILE.S PARTS.json OUT.fn: runs pieces of code, and writes the functions on elements of which they consist.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let [file, parts, out] := args | return 2
  let p := (← Isa.Core.readFiles [file] false).prog
  let parts : List Part ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile parts) >>= Lean.fromJson?)
  let nD := p.data.length
  let place : Nat × Nat × Nat → Place | (0, r, l) => .reg (Loc.v r l) | (b, k, _) => .cell (nD + b) k
  let mut (text, i) := ("", 0)
  for x in parts do
    let e := entryOf p x.label
    let job (steps : Nat) : Job :=
      { entry := e + x.first, regions := ⟨nD, 0, 8, true⟩ :: x.runs.map fun r => ⟨nD + 1 + r.1, 8 * r.2.1, 8 * (r.2.1 + r.2.2.1), r.2.2.2⟩, aligns := [], nArg := x.ins.length, pub := [], uses := [], steps
        pre := regs ([(4, .ptr nD 8), (Loc.mxcsr, .c 0x1fbf)] ++ x.consts.map (fun c => (if c.1 < 16 then c.1 else Loc.k (c.1 - 16), .c (.ofNat 64 c.2))) ++ x.ptrs.map fun c => (c.1, .ptr (nD + 1 + c.2.1) (.ofNat 64 c.2.2))) ++
          x.ins.zipIdx.map fun a => (place a.1, .inp a.2)
        outs := x.outs.map place }
    let some (_, f) := check p (job (stepsTo p (job 0) (.code (e + x.last)))) | IO.println s!"{x.label} {x.first}: no run ({stepsTo p (job 0) (.code (e + x.last))})"; continue
    let mut (t, l) : Trie Fn × List Piece := (.nil, [])
    for c in x.cuts do
      let flat := c.ins.flatten
      let g := (normAt false .nil 0 (f.pick c.out) flat.length ((List.range f.nIn).map fun k => if flat.contains k then [⟨.n (flat.idxOf k), 0, 64⟩] else [])).getD default
      text := text ++ fnText i c.name g
      (t, l, i) := (t.set i g, l ++ [⟨i, c.ins, c.out⟩], i + 1)
    IO.println s!"{x.label} {x.first} {cut t l 0 x.keep f}"
  IO.FS.writeFile out text
  return 0
