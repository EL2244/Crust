import LedgerRules.TowerEndToEnd
import LedgerRules.BranchRow
import LedgerRules.DesignLaws
/-! The test of an image reads only the dials in Cfg.circ, the branch, and ok: one check serves every row with those dials. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits TowerProofs.SliceQuantum TowerProofs.ByteImages
variable {c b : Cfg} (e : c.circ = b.circ)
include e
theorem same_parts : c.cut.R = b.cut.R ∧ c.R .s = b.R .s ∧ c.chid = b.chid ∧ c.cv = b.cv ∧ c.G = b.G := by
  have p : ∀ {x y : Cfg}, x.net = y.net → x.ts = y.ts → x.sc = y.sc → x.P.chid = y.P.chid → x.chid = y.chid ∧ x.cv = y.cv ∧ x.G = y.G := fun a t s z => by
    unfold cv G Su Sb chid nt; rw [a, t, s, z]; exact ⟨rfl, rfl, rfl⟩
  cases c; cases b; simp only [circ, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨rfl, rfl, p rfl rfl rfl rfl⟩
theorem imageBase_same {σ τ ρ : Type} {m d μ g} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin} (r : c.branch = b.branch) (o : c.ok = true)
    (k : b.imageBase m d μ g a f aL row pin = true) : c.imageBase m d μ g a f aL row pin = true := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := same_parts e
  have u : b.ok = true := okTop (Bool.and_eq_true_iff.1 k).2
  simp only [circ, List.cons.injEq, and_true] at e
  simp only [imageBase, baseTop, headTop, checkC, checkP, check, H, child] at k ⊢
  rw [o, e1, e2, e3, e4, e5, r, e.1, e.2.2.1, e.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rwa [u] at k
omit e
/-- a row of dials -/
def stdFour : Cfg := ⟨1, 4, 12, 0, 511, 25, 65536, 32, 4095, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 16384, 13, 8, 1, 2, 4, 2⟩
theorem stdFour_P : stdFour.P = Par.stdFour ∧ stdFour.Hs = hQuad Par.stdFour false true 13 8 16384 ∧ stdFour.Au = quorum 2 4 ∧ stdFour.G = ChainSigSet.stm stdFour.Su ∧ stdFour.ok = true := ⟨rfl, rfl, rfl, rfl, by decide⟩
-- a configuration string with the same circuit dials and branch
#guard (read "C=4,dQuad=13,m=8,ts=1,K=16384,r=2,d=4,sc=2,two=0,lag=512").map (fun c => (c.circ, c.branch)) = some (stdFour.circ, stdFour.branch)
#print axioms imageBase_same
#print axioms stdFour_P
end CompiledCircuits.Cfg
