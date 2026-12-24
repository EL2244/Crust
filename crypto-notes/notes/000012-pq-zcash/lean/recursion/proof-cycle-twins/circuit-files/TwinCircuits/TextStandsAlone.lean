import TwinCircuits.TwinAgainstFixed
/-! The text stands alone: rows that the check of the text does not read touch its words only at the constant, the roots and a leaf's accumulator; no output of another call is among its words. A filter against idle twins, not a proof of completeness. -/
namespace TwinCircuits.FileTests
open CompiledCircuits TowerField RecursiveVerifier.NodeText GenericNodeText LedgerRules.BackendDecider List
variable (b : ByteArray) (xb : ℕ → Bool) (cap : ℕ) (s : S) (pub port : List Tm) (pc : List ℕ) (a : AdC) (E : List ℕ)
/-- places in tab0 of the rows that chkC reads; the blocks of its call ops, by part -/
def read : Array (Array ℕ × List ℕ) := let n := nc b; let x := index (tab0 b xb); let t := rows s; let Z := deal n a.cls t.z; let C := deal n (fun c => a.cls (c.2.a.getLastD .nil)) t.c; let Q := deal n (a.cls ·.1) (port.zip pc)
  par (fun y => let q := Q.getD y []; let p := a.prog (stmS ⟨0, Z.getD y [], C.getD y [], #[]⟩ pub (q.map (·.1))) (q.map (·.2))
    ((p.1.run (a.lay p.2) cap (fun (A : Array ℕ) q => (x[toRow q]?).elim A A.push) #[]).s, p.1.ops.toList.zipIdx.filterMap fun | (.app o _, r) => if isC o || (o matches .tri _) then some (p.2 r) else none | _ => none)) (.range n)
/-- a column in copy 0 -/
def c0 (c : ℕ) : ℕ := let t := wd b 5 - wd b 1; if c / 256 < t then c else c - 256 * ((c / 256 - t) % nc b)
/-- E = the shared words -/
def aloneOk : Bool := let T := tab0 b xb; let x := index T; let y := read b xb cap s pub port pc a; let R := y.foldl (fun R u => u.1.foldl (·.set! · 1) R) (ByteArray.mk (.replicate T.size 0))
  let rd := fun r => R.get! (x.find r) = 1; let V := (168 :: E).foldl (fun V c => V.set! (c0 b c) 0) (mark cap ((T.toList.filter rd).flatMap fun r => (cols r).map (c0 b)))
  let G := mark cap (s.c.map fun x => match x.2.a.getLastD .nil with | .app (.cst c) _ => col a.var (FrameRows.v c.toNat) / 256 | _ => 0)
  (y.all (fun u => u.2.all (G.get! · = 1) && cnt (u.2.foldl (·.set! · 1) ⟨.replicate cap 0⟩) = u.2.length) && (let e := E.map (c0 b); (mvs xb s a.var).all (c0 b ·.2 ∉ e))) && T.all (fun r => rd r || (cols r).all fun c => V.get! (c0 b c) = 0) && Nat.all V.size (fun c _ => V.get! c = 0 ∨ c % 256 < 184 ∨ 187 < c % 256 ∨ G.get! (c / 256) = 1) &&
    let U := mark cap ((mvs xb s a.var).map (·.2)); T.all fun r => rd r || (cols r).all (U.get! · = 0)
end TwinCircuits.FileTests
namespace RecursiveGate.Gt
open RecursiveVerifier RecursiveVerifier.NodeText TwinCircuits TwinCircuits.FileTests
variable (g : Gt) (kg : Bool)
def aloneI (R : Rg) (i : ℕ) : Bool := let y := GenericNodeText.txt (tvT kg) R g.X i; let a := g.a i y.2; let F := g.F i
  aloneOk (R.C i) (if g.wd i then g.xb i else fun _ => false) (g.cap i) y.2 (y.1.1.l ++ [CompiledCircuits.FrameRows.v 0, CompiledCircuits.FrameRows.v 1, CompiledCircuits.cs 0]) (GenericNodeText.ports y.1.2) F a
    (F.take 4 ++ (List.range y.1.2.length).flatMap (fun j => (F.drop (4 + 10 * j)).take 4) ++ if y.1.2.isEmpty then ((GenericNodeText.hdr (GenericNodeText.dim R i) 0).drop 10).map (col a.var) else [])
def alone : Bool := let t := (g.S.toList.map (·.e)).eraseDups.map fun a => (a, shOf a); let R := Rg.of g.key g.k g.S g.kids (memo t shOf); R.ids.all (g.aloneI kg R)
end RecursiveGate.Gt
