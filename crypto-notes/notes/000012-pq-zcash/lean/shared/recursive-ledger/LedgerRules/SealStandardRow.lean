import LedgerRules.SealPerBlock
import LedgerRules.WideSigner
/-! One check serves every row with the same circuit dials and branch; the seal's standard row (branch 2). -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {c b : Cfg} {d : AdC} {y : ByteArray} (e : c.circ = b.circ) (r : c.branch = b.branch) (o : c.ok = true)
include e r o
theorem cellsX_same (k : b.cellsX y d = true) : c.cellsX y d = true := by
  obtain ⟨-, -, e3, e4, e5⟩ := same_parts e
  have e1 : c.cut.RQ = b.cut.RQ ∧ sRS c.P c.r c.d = sRS b.P b.r b.d := by
    cases c; cases b; simp only [circ, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; exact ⟨rfl, rfl⟩
  have u := (okQ (kidWide (partX k).1).1).1
  simp only [circ, List.cons.injEq, and_true] at e
  simp only [cellsX, headQ, checkCWide, checkPWide, checkS, H, child] at k ⊢
  rw [o, e1.1, e1.2, e3, e4, e5, r, e.1, e.2.2.1, e.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rwa [u] at k
attribute [local irreducible] opn Im.okX Im.disjSeal marginsX cellsX in
theorem relY_same {τ ρ : Type} {f ct pin} {aL : ℕ → AdL τ ρ} (k : b.relY d y f ct aL pin = true) : c.relY d y f ct aL pin = true := by
  simp only [relY, relX, imageX, Bool.and_eq_true] at k ⊢; exact ⟨k.1, k.2.1, cellsX_same e r o k.2.2.1, k.2.2.2⟩
omit e r o
def stdSeal : Cfg := { stdFourW with branch := 2 }
theorem stdSeal_ok : stdSeal.ok = true ∧ stdSeal.P = { Par.stdFour with branch := 2 } := ⟨by decide, rfl⟩
-- the parameter line par of the spread form
#guard (read "net=1,C=4,lgE=12,L=512,lag=512,dI=25,room=65536,dH=32,maxN=4095,pid=0,branch=2,one=1,age=0,dv=3,two=0,K=16384,dQuad=13,m=8,ts=1,r=2,d=4,sc=3").map (fun c => (c.circ, c.branch)) = some (stdSeal.circ, 2)
#print axioms relY_same
#print axioms stdSeal_ok
end CompiledCircuits.Cfg
