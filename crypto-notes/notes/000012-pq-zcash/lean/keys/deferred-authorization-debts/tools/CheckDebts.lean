import tools.DebtParts
import LedgerRules.SpanWideChildren
/-! CheckDebts DIR debts|alone: runs, on the circuit files c.ID, the checks that `Checked` (CheckedNodes) and `tieW_rows` (RowTiesKeyInjectivity) take as hypotheses.
    DIR/lines lists the circuits. The files a.ID and t.ID are advice, which the checks do not trust. -/
namespace Tools
open CompiledCircuits CompiledCircuits.FrameRows LedgerRules.ChainCircuits LedgerRules.RecursiveRows TowerField List
structure Line where
  (id rank head cap : Nat)
  trap : Bool
  kids : List (Nat × List Nat)
def line : Rd Line := do pure ⟨← word, ← word, ← word, ← word, (← word) = 1, (← many do pure (← word, (← many word).toList)).toList⟩
abbrev Ad := Prog × Lay
/-- the first copied block, and the parts by name -/
def advice : Rd (Nat × List (String × Ad)) := do
  let f ← word; let _ ← word
  pure (f, (← many do let s := String.ofList ((← many word).toList.map Char.ofNat); let p ← prog; pure (s, p, ← lay)).toList)
/-- a repeated part in copy j -/
def copy (first j : Nat) (a : Ad) : Ad := let c := fun x => if x / 256 < first then x else x + 256 * j; let f := fun (v : Kv) => v.map fun e => (c e.1, e.2)
  ({ a.1 with port := a.1.port.map fun x => (x.1, c x.2) }, ⟨fun i => f (a.2.var i), fun r => a.2.blk r + j, fun r k => f (a.2.f r k)⟩)
def wide (i : Nat) : Bool := 16 ≤ i ∧ i ≤ 18
/-- the blocks of a wide file that give a second output half; such a file is read as a narrow one (WideChildrenModel.ren) -/
def upper : Rd (Nat → Bool) := do
  let _ ← many word; let _ ← many word; let _ ← many word; let s := Std.HashSet.ofArray (← many word); pure s.contains
/-- The frame's advice, from the calls, adders, variables and ports that set-up noted. A call that hashes a header is found by a word that it holds, a parent call follows its right child, and the trapdoor's call is the last. -/
def frame (xb : Nat → Bool) (s : Stm) : Rd Ad := do
  let rn := fun x => if xb (x / 256) then (if 180 ≤ x % 256 ∧ x % 256 < 184 then x + 60 else if 190 ≤ x % 256 ∧ x % 256 < 194 then x - 10 else x) else x
  let _ ← many word; let calls ← many word; let adders ← many word; let _ ← many word
  let vars := Std.HashMap.ofList (← many do pure (← word, (((← form).map fun e => (rn e.1, e.2)).mergeSort fun a b => a.1 ≤ b.1))).toList; let p := toProg s ((← many word).toList.map rn)
  let pos := Std.HashMap.ofList calls.toList.zipIdx; let mut blk : Array Nat := .replicate p.ops.size 0; let mut n := 0
  for h : r in [0:p.ops.size] do match p.ops[r] with
    | .app .alu _ => blk := blk.set! r adders[n]!; n := n + 1
    | .app (.call _ f hi) a =>
      if hi then blk := blk.set! r calls.back!
      else if f = 28 then
        if let .out _ q := p.ops[a.getD 9 0]! then blk := blk.set! r calls[pos.getD blk[q]! 0 + 1]!
      else for i in [5:13] do
        if let .app (.var v) _ := p.ops[a.getD i 0]! then
          if let [(c, _)] := vars.getD v [] then
            if c % 256 = 163 + i then blk := blk.set! r (c / 256)
    | _ => pure ()
  pure (p, ⟨(vars.getD · []), (blk.getD · 0), fun _ _ => []⟩)
/-- 1 for the link leaf, 2 for a row leaf, 0 for a step -/
def kind (i : Nat) : Nat := if i = 14 then 1 else if rows i ≠ 0 then 2 else 0
def pc (a : Ad) : List Nat := a.1.port.map (·.2)
def one (z : Sizes) (debts : Bool) (dir : String) (l : Line) : IO (List (String × Bool)) := do
  let i := l.id; let b ← IO.FS.readBinFile s!"{dir}/c.{i}"; let xb ← if wide i then readWith upper s!"{dir}/t.{i}" else pure fun _ => false
  let T := if wide i then (tableC b).map (LedgerRules.BackendDecider.WideChildrenModel.ren xb) else tableC b; let fd := (index T).find; let cv := cfg.cv
  let (first, ads) ← readWith advice s!"{dir}/a.{i}"; let a := fun s => (ads.lookup s).getD (⟨#[], [], [], []⟩, ⟨fun _ => [], fun _ => 0, fun _ _ => []⟩)
  let ck := fun (s : Stm) (x : Ad) => CompiledCircuits.check T l.cap s fd x.1 x.2
  if i = 14 then return [("lkS", ck (lkS 14 kA (cv 1054)) (a "frame") && std cv 1054), ("tieZ", ck (tie z false) (a "tie") && (pc (a "tie")).take 8 == pc (a "frame"))]
  if rows i ≠ 0 then
    let q := (pc (a "list")).drop 4
    return [("plS", ck (plS (.ofNat 64 i) kA) (a "frame")), ("raR", (raR (rows i)).checkT cv T fd l.cap (pc (a "frame") ++ q) (a "list")),
      ("tieZ", (range (rows i)).all fun n => let x := a s!"tie{n}"; ck (tie z true) x && (pc x).take 8 == (q.drop (8 * n)).take 8)]
  let k := fun n => BitVec.ofNat 64 n
  let g : FrameRows.Cfg := ⟨l.head, l.kids.map (·.2.map k), l.trap, i = 65 ∨ i = 10 ∨ i = 23, k i, k l.rank, k l.rank, kA, kT, trap cfg.nt cfg.chid 0, trap cfg.nt cfg.chid 4⟩
  let ns := l.kids.map (·.1); let mixed := i = 12 ∨ i = 13 ∨ i = 22; let s := if wide i then stmW g ns else if mixed then stmM g ns else stmK g ns
  let f ← readWith (frame xb s) s!"{dir}/t.{i}"; let F := pc f; let p := a "app"; let H := F.take 8 ++ (F.drop 14).take 4
  let q := (range (os i).length).flatMap fun n => (pc (a s!"row{n}")).take 4
  let want := fun j => if j = 1 ∧ i = 12 then 1 else if j = 1 ∧ mixed ∨ i = 23 then 2 else 0
  let n := ns.length; let part := fun j => if j = 0 then a "join" else if j ≤ n then copy first (j - 1) (a "kid") else if j = n + 1 then a "end" else copy first (j - n - 2) (a "slots")
  let c4 := fun j o => let y := (pc (part j)).drop o; (⟨y.getD 0 0, y.getD 1 0, y.getD 2 0, y.getD 3 0⟩ : Leaf.D Nat)
  let app := if i = 5 then let y := a "file"; [("cut", (cfg.cut.R.moved free false).checkC cv b l.cap (pc y) y.1 y.2 && (pc y).take 4 == F.take 4)]
    else if i = 6 then [("mgR", (mgR cfg.P).checkC cv b l.cap H p.1 p.2)] else if i = 7 then [("mvR", (mvR cfg.P 896).checkC cv b l.cap (F.take 8) p.1 p.2)]
    else if i = 65 ∨ i = 18 ∨ i = 19 then [("same root", F.take 4 == (F.drop 4).take 4)]
    else if wide i then [("wideC", wideC cfg.P cv T fd l.cap n (if i = 17 then n else 0) 128 17 F (c4 1 8) (c4 0 0) (c4 · 0) (fun j => c4 (n + 2 + j) 0) (fun j => c4 (n + 2 + j) 4) part)]
    else if i = 8 then [("gR", nulR.checkD cv b l.cap [] p.1 p.2 && pc p == F.take 8 ++ q)]
    else if (ids debts).contains i then [("relation", (appR z debts i).checkC cv b l.cap (if mixed then H else F.take 8 ++ q) p.1 p.2)] else []
  let sig := (range (os i).length).map fun n => let x := a s!"row{n}"; ("signature", rowR.checkCL cv [cfg.G] b l.cap free false x.1 x.2 [a s!"sig{n}"])
  pure ((if wide i then "stmW" else if mixed then "stmM" else "stmK", ck s f && 16 < l.head) :: ("Slots", l.kids.zipIdx.all fun x => x.1.2.all (kind · = want x.2)) :: app ++ sig)
end Tools
open Tools in
def main (a : List String) : IO UInt32 := do
  let dir := a.head!; let z ← readWith sizes s!"{dir}/sizes"; let l ← readWith (many line) s!"{dir}/lines"
  let l := if a.length > 2 then l.filter fun x => (a.drop 2).contains (toString x.id) else l
  let r ← (← l.mapM fun x => IO.asTask (one z (a[1]! = "debts") dir x)).mapM fun t => IO.ofExcept t.get
  for (x, y) in l.zip r do IO.println s!"id {x.id}: {y}"
  let ok := r.all (·.all (·.2)); IO.println s!"all pass: {ok}"
  pure (if ok then 0 else 1)
