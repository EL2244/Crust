import LedgerRules.GradedChildExtractor
/-! The events of imageGraded_know follow from those of the tower, so every bound on DownI, DownU, DownKU, AllK (FinGradedN, FinGradedP, FinM, FinMargins, FinQEnd, child_know) is a bound on its steps. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
/-- Φ = the floor, C = the child's step -/
def Downs {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (c : Cfg) (I : Inst) (Ln : Lane W4) (i : (famA τ ρ adv).ι) (Φ : List (Blk W4 × List (Mt W4)) → List (Bool × Asg) → Prop) (C : Lg → Prop) : Prop := cids (opn i.1) = true ∧ (∀ D, DownI i D → StepG I c.P c.Hs Ln i D) ∧
  (∀ D, (opn i.1).DownU _ D → StepHN I c.P c.Hs Ln i D) ∧ (∀ D, DownKU i D → StepKN I c.P c.Hs Ln i Φ D) ∧ (∀ D, AllK c.chid D → C D) ∧ HiddenChild.okAll (HiddenChild.chid c.chid) = true ∧ OmPolyForm.omOk (HiddenChild.SP c.chid) = true
attribute [local irreducible] opn Im.gs Im.tLanes pinF okBase StepG StepHN StepKN DownI DownKU Im.DownU cids setB tie mG check checkP baseTop sec EndTop leafOf HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk HiddenChild.checkAsk StepCK LastK in
theorem imageGraded_down {σ τ ρ : Type} {c : Cfg} {m d μ g} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin} (Ln) (o : c.imageGraded m d μ g a f aL row pin = true) (n : c.ts = 1) (h : c.ok = true) {adv} (i : (famA τ ρ adv).ι) (z : i.1 = m) :
    c.Downs (σ := σ) (c.instQ n c.chid QuadByteHash.p12) Ln i (LastK m d μ Ln n h) (StepCK m d μ Ln n h) := by
  subst z; obtain ⟨w, p⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 p; have x := (partsCheck p).2; have F := fitInst n h c.chid QuadByteHash.p12; have e := tagLift_it F v
  have k := u; unfold checkC at k; simp only [Bool.and_eq_true] at k
  exact ⟨(Bool.and_eq_true_iff.1 w).1, fun _ => stepGSlice e.1 e.2, fun _ => stepHN, fun _ => downKN Ln F v x (lastK Ln x) rfl, fun _ => stepCK Ln v u, k.1.2, (CompiledPolyTest.omOk_eq _).symm.trans k.2⟩
#print axioms imageGraded_down
end CompiledCircuits.Cfg
