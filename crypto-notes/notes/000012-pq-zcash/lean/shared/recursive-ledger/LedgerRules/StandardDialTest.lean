import LedgerRules.MergingBytesToEvents
import LedgerRules.DesignLaws
/-! The test on the build's dial line (lag 512) carries over to Par.stdFour (of L, lag, own, win the test reads only the bounds of ok on L and lag, which both lines meet). -/
open LedgerRules.ChainCircuits TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.MergeTowerImage
namespace CompiledCircuits.Cfg
def buildLine : Cfg := ⟨1, 4, 12, 512, 512, 25, 65536, 32, 4095, 0, 1, 1, 0, 0, 1, 0, 0, 3, 0, 16384, 13, 8, 1, 2, 4, 2⟩
def l4 : Cfg := ⟨1, 4, 12, 0, 511, 25, 65536, 32, 4095, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 16384, 13, 8, 1, 2, 4, 2⟩
theorem l4P : l4.P = Par.stdFour ∧ buildLine.P.own ≠ Par.stdFour.own := ⟨rfl, by decide⟩
theorem partsStd : l4.cut.R = buildLine.cut.R ∧ l4.R .s = buildLine.R .s ∧ l4.chid = buildLine.chid ∧ l4.cv = buildLine.cv ∧ l4.G = buildLine.G := by
  have p : ∀ {x y : Cfg}, x.net = y.net → x.ts = y.ts → x.sc = y.sc → x.P.chid = y.P.chid → x.chid = y.chid ∧ x.cv = y.cv ∧ x.G = y.G := fun a t s z => by
    unfold cv G Su Sb chid nt; rw [a, t, s, z]; exact ⟨rfl, rfl, rfl⟩
  have q : ∀ (c : Cfg) a b d e, ({c with L := a, own := b, win := d, lag := e} : Cfg).cut.R = c.cut.R ∧ ({c with L := a, own := b, win := d, lag := e} : Cfg).R .s = c.R .s := fun c _ _ _ _ => by cases c; exact ⟨rfl, rfl⟩
  exact ⟨(q buildLine 0 0 2 511).1, (q buildLine 0 0 2 511).2, p rfl rfl rfl rfl⟩
theorem imageU_l4 {σ τ ρ : Type} {m} {b : Ad σ} {f} {aL : ℕ → AdL τ ρ} {pin p p' L L' gh g gs x x' hm} (k : buildLine.imageU m b f aL pin p p' L L' gh g gs x x' hm = true) : l4.imageU m b f aL pin p p' L L' gh g gs x x' hm = true := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := partsStd
  have u : buildLine.ok = true := by decide
  have o : l4.ok = true := by decide
  simp only [imageU, tagsM, checkC, checkP, check, H, child] at k ⊢
  rw [u] at k; rw [o, e1, e2, e3, e5]; simp only [e4]; exact k
#print axioms imageU_l4
end CompiledCircuits.Cfg
