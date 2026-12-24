import tools.TwinFiles
import TwinCircuits.LedgerViews
/-! TwinCheck DIR code|gates|ledger|parts|faults: makes the twins of the circuit files in DIR.
    code, gates: runs testCode or testGates, with the keys as code and as gates. ledger: runs Lo.led, which endLedger asks for besides testGates.
    parts: runs the parts of both tests that read the twin files, id by id. faults: the same parts on altered twins. -/
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open Tools CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.BackendDecider RecursiveGate TwinCircuits TwinCircuits.FileTests RecursiveVerifier
variable [DerivationTables.Shp] (c : CompiledCircuits.Cfg) (x : Fixed)
def test (gates kg : Bool) : Bool := let t := twins c x kg (if gates then [1, 3, 5] else []); let xb := fun i => (x.t i).xb
  if gates then testGates c x.z x.ct t.ct t.a x.key t.key t.y xb x.sv t.x kg else testCode c x.z x.ct t.ct t.a x.key t.key t.y xb t.x.ν kg t.x.J
/-- the names of the parts that fail on the ids l -/
def failing (t : Twins) (kg : Bool) (l : List Nat) : List String := let g := gtT c x.z t.ct t.a t.key t.y (fun i => (x.t i).xb) t.x.ν; let R := g.R; let h := hxH c x.z x.sv t.x; let H := t.x.H
  let P := fun i => if i ∈ H then h.Q i else h.P i
  let f := each [] l fun i => let b := h.b i; let μ := h.μ i; let s := (GenericNodeText.txt (tvT kg) R g.X i).2; let v := (g.a i s).var; let xb := if g.wd i then g.xb i else fun _ => false
    ([("text", g.oneT kg R i), ("alone", g.aloneI kg R i), ("isTwin", isTwin (h.ν i) (P i) (t.y i)), ("free", freeOk (h.ν i) (P i) xb (cap i) s v g.k (g.wd i).toNat), ("inner", innerOk (t.y i) xb (cap i) s v kg (h.J i)), ("whole", wholeOk s)] ++
      if i ∈ H then [("slice", sliceOk μ b (cap i) (h.s i).1 (h.s i).2), ("tagged", g.hisOk i b μ), ("both", isTwin μ (h.P i) (h.Q i) && isTwin (h.ν i) (h.P i) b), ("aux", auxOk2 (μ ∘ h.ν i) (h.P i) (cap i)),
        ("rest", restOk μ b (cap i) (h.n i)), ("child", g.kidOk c h i)] else []).filterMap fun y => if y.2 then none else some s!"{y.1} at {i}"
  (if okR g.key g.k g.S g.kids then [] else ["registry"]) ++ l.flatMap f
open LedgerRules.ChainCircuits in
/-- The table's test reads only the sizes of a memo format. -/
def memo0 : PS W4 := ⟨2, 49, 8, 2, fun _ => [], fun _ => true, fun _ x => ([], x), fun _ _ => .z, fun x _ => x, fun _ => 0, fun _ _ => true⟩
open LedgerRules.ChainCircuits in
/-- one rule set over the twins; a view is the twin with the words of its own header's digest put back -/
def rules (kg : Bool) : CompiledCircuits.Cfg.Lo := let t := twins c x kg [1, 3, 5]
  let r := each [] ids fun i => let f := x.z.d.f i; (f.1.pub.take 4).map fun q => match f.1.ops[q]! with | .out j p => 256 * f.2.blk p + 184 + j | _ => 0
  let b := each .empty (ids.filter (!DerivationTables.wide ·)) fun i => let l := (r i).map fun a => (t.x.ν i a, a); move (fun a => (l.lookup a).getD a) (t.y i)
  ⟨c, ⟨t.key.a.toBitVec, t.key.b.toBitVec, t.key.c.toBitVec, t.key.d.toBitVec⟩, ⟨.recSig, 16, false, false, [(vsDf memo0, true)]⟩, 4095, 8, 1024, ps1 memo0, {}, RootCheck.rgy t.key x.z.k (DerivationTables.reg t.y) 65 11,
    x.key, x.z, x.sv, t.y, b, fun i j => (r i).getD j 0, fun i j => t.x.ν i ((r i).getD j 0), x.ct, t.ct, t.a, fun i => (x.t i).xb, t.x⟩
def say (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
def run (mode : String) (l : List Nat) : IO Unit := do
  if mode = "code" ∨ mode = "gates" then
    let r := [false, true].map fun kg => (kg, Task.spawn (prio := .dedicated) fun _ => test c x (mode = "gates") kg)
    for (kg, t) in r do say s!"{if mode = "gates" then "testGates" else "testCode"}, keys as gates {kg}: {t.get}"
  else if mode = "ledger" then
    for kg in [false, true] do
      let v := rules c x kg; let r := v.led; say s!"Lo.led, keys as gates {kg}: {r}"
      if !r then say s!"row {v.rowOk}, views fail at {ids.filter fun i => !DerivationTables.oneT c v.w v.r i}, service {relS c v.w v.sv}, seen {seeOk v.w v.r v.y v.u v.g.F}, stays {Gt.stays v.h}, top {v.g.top v.sh 65}"
  else if mode = "parts" then
    for H in [[], [1, 3, 5]] do for kg in [false, true] do
      let t := twins c x kg H; say s!"inner calls as gates at {H}, keys as gates {kg}: words moved {ids.map fun i => (i, t.moved i)}, failing {failing c x t kg (if l = [] then ids else l)}"
  else
    let first := fun (M : Std.HashMap Nat Nat) (k : Nat) => (M.toList.mergeSort fun a b => a.1 ≤ b.1).getD k (0, 0)
    let at' := fun i (f : Std.HashMap Nat Nat → Std.HashMap Nat Nat) j M => if j = i then f M else M
    for (name, H, i, f) in [
      ("none", [], 65, id), ("none", [1, 3, 5], 5, id),
      ("a proof call's output word stays", [], 65, fun M => M.erase (first M 40).1),
      ("two outputs on one extra word", [], 65, fun M => M.insert (first M 40).1 (first M 41).2),
      ("an output moved onto a word that a row reads", [], 7, fun M => M.insert (first M 40).1 (256 + 193)),
      ("an inner chaining value moved", [], 65, fun M => let b := ((List.range' 1 400).find? fun b => !M.contains (256 * b + 184)).getD 0; M.insert (256 * b + 184) (256 * 1983 + 207)),
      ("an inner call's output word stays", [1, 3, 5], 5, fun M => M.erase (first M 40).1),
      ("a whole inner call stays", [1, 3, 5], 3, fun M => let b := (first M 400).1 / 256; M.filter fun c _ => c / 256 ≠ b),
      ("a ledger hash moved as if it were an inner call", [1, 3, 5], 5, fun M => let b := (first M 0).1 / 256 - 1; (List.range 4).foldl (fun M j => M.insert (256 * b + 184 + j) (256 * 3903 + 204 + j)) M)] do
      say s!"{name}, id {i}, inner calls as gates at {H}: failing {failing c x (twins c x true H (at' i f)) true [i]}"
def main (args : List String) : IO Unit := do
  let (c, S) ← setting args.head!; let x ← loadFixed (c := c) args.head!; run (c := c) x args[1]! ((args.drop 2).map String.toNat!)
