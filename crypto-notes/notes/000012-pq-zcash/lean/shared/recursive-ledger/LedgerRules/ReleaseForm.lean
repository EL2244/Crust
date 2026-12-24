import LedgerRules.GradedTowerSteps
import TowerBytes.GappedCapClass
/-! The release form: margins 4, 8, 8 and the child's 2^-160 are part of the premise; four steps in closed numbers, each at all calls. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
open TowerProofs.SliceQuantum.Lf (κ0)
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (c : Cfg) (I : Inst) (Ln : Lane W4) (i : (famA τ ρ adv).ι) (Φ : List (Blk W4 × List (Mt W4)) → List (Bool × Asg) → Prop) (C : Lg → Prop)
/-- classical: ideal hash G, ideal cipher, ideal permutation (the last steps of the caps shown with their seeds), ideal cipher; quantum: random functions on the slices; then the chain -/
def Four : Prop := let t := (famA τ ρ adv).t i; let G := (¬ StepG I c.P c.Hs Ln i ·); let H := (¬ StepHN I c.P c.Hs Ln i ·); let K := (¬ StepKN I c.P c.Hs Ln i Φ ·)
  (∀ Q : ℕ, TowerProofs.GSeal.ideal.Rare G ∅ Q (cG 4 Q) ∧ (TowerProofs.BlakeCipher.ideal t.π (hJ (hkA i))).Rare H ∅ Q (cH 8 Q) ∧ (TowerProofs.FamilyFormats.wS κ0 Lf.h0 (Ends (opn i.1))).Rare K ∅ Q (cW (1 / 2) Q) ∧ TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ C ·) ∅ Q (cC 160 Q)) ∧
  (∀ T, QGB T G (1 / 2 ^ 132) ∧ t.QHB T H (1 / 2 ^ 136) ∧ Lf.QK1 T K (1 / 2 ^ 136) ∧ QC T (¬ C ·) (1 / 2 ^ 160)) ∧ ChainN I c.P c.Hs Ln i Φ
variable {c I Ln i Φ C}
attribute [local irreducible] opn Im.gs Im.tLanes pinF StepG StepHN StepKN ChainN DownI DownKU Im.DownU cids margins gapped HiddenChild.okAll OmPolyForm.omOk HiddenChild.checkAsk QGB QHB Lf.QK1 QC in
theorem Downs.four (d : c.Downs I Ln i Φ C) (s : (margins (opn i.1) && gapped (opn i.1)) = true) : c.Four I Ln i Φ C :=
  have ⟨s, a⟩ := Bool.and_eq_true_iff.1 s; have ⟨u, g, h, k, e, x, y⟩ := d
  ⟨fun Q => have ⟨p, q, _, r⟩ := (FinMargins i u s).1 Q; ⟨p.imp fun D => mt (g D), q.imp fun D => mt (h D), (r a).imp fun D => mt (k D),
      capC (fun _ l => TowerProofs.Ideal.rare _ (fun D => mt (e D)) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) x y l A b)) Q⟩,
    fun T => have ⟨p, q, r⟩ := (FinMargins i u s).2 T; ⟨p.imp fun D => mt (g D), q.imp fun D => mt (h D), r.imp fun D => mt (k D), (HiddenChild.know_q (pk := c.chid) x y T).imp fun D => mt (e D)⟩, chainN⟩
variable (c Ln) (m : ByteArray) (d : AdTop) (μ : HiddenVerifierText.Map) (g : Prog × Lay) (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (pin : TowerProofs.Rows.D)
/-- The release test for graded images -/
def relGraded : Bool := (margins (opn m) && gapped (opn m)) && c.imageGraded m d μ g a f aL row pin
variable {c m d μ g a f aL row pin}
attribute [local irreducible] margins gapped imageGraded Four Downs StepsX okGraded LastK StepCK in
theorem relGraded_end (o : c.relGraded m d μ g a f aL row pin = true) : ∃ (n : c.ts = 1) (h : c.ok = true), TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧
    c.Four (c.instQ n c.chid QuadByteHash.p12) Ln i (LastK m d μ Ln n h) (StepCK m d μ Ln n h) :=
  have ⟨s, o⟩ := Bool.and_eq_true_iff.1 o; have ⟨n, h, ⟨p, i, e, _⟩, _⟩ := imageGraded_know Ln o; ⟨n, h, p.1, i, e, (imageGraded_down Ln o n h i e).four (e ▸ s)⟩
#print axioms relGraded_end
end CompiledCircuits.Cfg
