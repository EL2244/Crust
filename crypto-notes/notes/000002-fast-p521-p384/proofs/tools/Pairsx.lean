import NistP.GoSmall.Check.Pairs
import Isa.Text
import Isa.Word.Text
open Isa Isa.Sym NistP.Word Isa.Word NistP.GoSmall.Asm NistP.GoSmall.Asm.Pairs

def used (f : Fn) : List Nat := Id.run do
  let mut seen := Array.replicate (f.body.foldl (fun n s => n + s.width) f.nIn) false
  for a in f.outs do if let .n i := a then seen := seen.set! i true
  let mut i := seen.size
  for s in f.body.reverse do
    i := i - s.width
    if seen[i]! then for a in s.atoms do if let .n j := a then seen := seen.set! j true
  pure ((List.range f.nIn).filter (seen[·]!))

/-- The function of the results `outs` on the elements that it needs. -/
def cut (f : Fn) (planes : Nat) (outs : List Nat) (only : Option (List Nat) := none) (o := 0) : List Nat × Fn :=
  let g := (normAt false .nil 0 (f.pick outs) f.nIn (idArgs f.nIn)).getD default
  let es := only.getD ((used g).map (fun i => (i - o) / planes)).eraseDups
  (es, (normAt false .nil 0 (f.pick outs) (planes * es.length) ((List.range f.nIn).map fun i =>
    match (if i < o then none else es.idxOf? ((i - o) / planes)) with | some j => [⟨.n (planes * j + (i - o) % planes), 0, 64⟩] | none => [])).getD default)

/-- pairsx FILE.S 384|521 OUT.fn OUT.txt: the lanes of mul, sum, double and step, and where the pieces are.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let [file, c, out, out2] := args | return 2
  let p := (← Isa.Core.readFiles [file] false).prog
  let planes := if c == "521" then 10 else 8
  let nD := p.data.length
  let mut (fns, names, text) : Array (Option Fn) × Array String × String := (#[], #[], "")
  -- a whole call on four elements: d at 0, a at 8, b at 16
  for (n, label, last) in [("mul", "mul", 1), ("add", "sum", 0), ("sub", "sum", 2 ^ 64 - 1)] do
    let cells (e : Nat) := (List.range planes).map fun k => Place.cell (nD + 1) (1032 * k + e)
    let all := (List.range 24).flatMap cells
    let j (steps : Nat) : Job := {
      entry := entryOf p s!"Lgo_{label}pairs{c}", regions := [⟨nD, 0, 80, true⟩, ⟨nD + 1, 0, 8 * 11352, true⟩], aligns := [], nArg := all.length, pub := [], outs := cells 0, steps, uses := []
      pre := [(.reg 4, .ptr nD 24), (.reg Isa.Core.Loc.mxcsr, .c 0x1fbf), (.reg 5, .c 0), (.cell nD 4, .ptr (nD + 1) 0)] ++ [0, 8, 16, 4, last].zipIdx.map (fun e => (.cell nD (5 + e.2), .c (.ofNat 64 e.1))) ++
        (all ++ [Place.cell nD 3]).zipIdx.map fun e => (e.1, .inp e.2) }
    let f := (ran p j (.inp all.length)).2
    fns := fns.push (cut f planes (List.range planes) (some [8, 16])).2; names := names.push n
  let g := (fns[2]!).getD default      -- sub on the complement of b
  fns := fns.push (normAt false .nil 0 ⟨g.nIn, g.body.map fun | .op .xor a (.c 0xffffffffffffffff) _ => .cat [⟨a, 0, 64⟩] | s => s, g.outs⟩ g.nIn (idArgs g.nIn)); names := names.push "flipped"
  for (u, step) in [("double", false), ("step", true)] do
    let label := s!"Lgo_{u}pairs{c}"
    let x := find p label planes step
    let L := x.loop p planes step
    text := text ++ s!"found {u} {repr x |>.pretty 100000}\n"
    IO.println s!"{u} frame {x.frame p label planes step} fine {L.fine nD} heads {L.headsOk p x.heads} again {L.againOk p 1032 x.again} last {L.lastOk p x.last (sameFn .nil 0 · (behind L.state.length))}"
    for i in [0:x.parts.length] do
      let some (_, f) := check p (L.job nD (L.part i) (x.steps.getD i 0)) | IO.println s!"{u} part {i} is not run"; continue
      let changed := (((normAt false .nil 0 f f.nIn (idArgs f.nIn)).getD default).outs.zipIdx.filter fun e => e.1 != .n (e.2 + 1)).map (·.2 / planes)
      let to := changed.headD 0 / 4 * 4
      let mut lanes := []
      for l in [0:4] do
        let (es, g) := cut f planes ((List.range planes).map (planes * (to + l) + ·)) none 1
        lanes := lanes ++ [(fns.size, es)]
        fns := fns.push g; names := names.push s!"{u}{i}_{l}"
      let H : Half := ⟨to, lanes⟩
      text := text ++ s!"half {u} {i} {to} {lanes}\n"
      IO.println s!"{u} part {i}: to {to} {lanes} {x.part p planes step fns.toList i H}"
  IO.FS.writeFile out (String.join ((fns.zip names).toList.zipIdx.map fun ((f, n), i) => fnText i n (f.getD default)))
  IO.FS.writeFile out2 text
  return 0
