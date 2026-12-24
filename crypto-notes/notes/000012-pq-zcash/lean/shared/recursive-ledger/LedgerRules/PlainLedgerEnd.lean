import LedgerRules.MaskedSeal
import LedgerRules.GradedTowerEnd
/-! The end of the design with the ledger: three steps, each at its own error, classical and quantum, no cap on the calls; the logs of Keccak-f and BLAKE3 are asked on their slices only. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
/-- C fails rarely: BLAKE3's cipher ideal on the child's slice, or its cells a random function under T quantum calls -/
def RareQ (C : Lg → Prop) : Prop := (∀ Q : ℕ, TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ C ·) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ eC) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∀ T : ℕ, QC T (¬ C ·) (1 / 2 ^ eC)
variable {τ ρ : Type} (c : Cfg) (d : AdC) (y : ByteArray) (f : ℕ → AdF) (ct : Crt) (aL : ℕ → AdL τ ρ) (pin : Rows.D) (Ln : Lane W4) (Dc : Dcd)
/-- The test of the image y; c and the pin are its parameters, all else is advice -/
def imageQ : Bool := c.cellsQ y d && (FTwoLanes.opn y).okX f ct aL pin
variable (τ ρ) in
/-- the digest is the pin; each step is rare with its one primitive ideal, at the margins mX (seals), mK (leaves) of the image and the child's eC; the same events against T quantum calls; the chain of the steps -/
def EndsQ : Prop := ∃ (n : c.ts = 1) (h : c.ok = true), GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB y = pin ∧ ∃ i : (famX τ ρ fun _ => (f, ct)).ι, i.1 = y ∧
  let I := c.instQ n c.chid QuadByteHash.p12; let t := (famX τ ρ fun _ => (f, ct)).t i; let Φ := LastQ (sec y 7) (sec y 18) d.L d.L' d.g d.gs n h Ln Dc; let G := StepGQ I c.P c.Hs Ln i; let K := StepKQ I c.P c.Hs Ln i Φ
  ((∀ Q, GSeal.ideal.Rare (¬ G ·) ∅ Q (Q * (1 / 2 ^ (128 + (FTwoLanes.opn y).mX)) + Q ^ 2 / 2 ^ 257)) ∧ ∀ T, QGB T (¬ G ·) (1 / 2 ^ (128 + (FTwoLanes.opn y).mX))) ∧
  ((∀ D0 Q, ∀ ω ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) → (FamilyFormats.ideal t.κ2 t.hK).Rare (¬ K ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK (FTwoLanes.opn y))) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
    ∀ T, t.QKB T (¬ K ·) (1 / 2 ^ (128 + mK (FTwoLanes.opn y)))) ∧ RareQ (StepCQ (sec y 7) (sec y 18) d.L d.L' d.g d.gs n h Ln Dc) ∧ ChainQ I c.P c.Hs Ln i Φ
variable {c d y f ct aL pin Dc} (o : c.imageQ d y f ct aL pin = true)
attribute [local irreducible] FTwoLanes.opn Im.gsX Im.tX Im.gdX Im.okX Im.mX mK StepGQ StepKQ ChainQ Down1 LeafDown LastQ StepCQ DownCChild check checkCWide sec QGB QKB QC
include o
omit Ln in
theorem laneV : c.checkCWide (sec y 6) (sec y 7) d.p d.L d.g d.a d.μ d.e = true := by simp only [imageQ, cellsQ, sec_eq, Bool.and_eq_true] at o; exact o.1.2
theorem endsQ (w : ∀ n : c.ts = 1, RareQ (DownCChild (sec y 7) d.L d.g n Dc)) : EndsQ τ ρ c d y f ct pin Ln Dc := by
  obtain ⟨k, o⟩ := Bool.and_eq_true_iff.1 o
  obtain ⟨u, i, rfl⟩ := (FTwoLanes.FinSeal τ ρ fun _ => (f, ct)).1 _ _ _ o; have z := (okX_all o).2.1.2.2
  obtain ⟨n, h, a, b, g, e⟩ := joinQ Ln Dc i k; have v := FinGSeal (τ := τ) (ρ := ρ) (adv := fun _ => (f, ct)) (FTwoLanes.opn i.1).mX
  exact ⟨n, h, u, i, rfl, ⟨fun Q => rare_mono (fun _ => mt fun k => a _ (k i le_rfl)) (v.1 Q), fun T => (v.2 T).imp fun _ => mt fun k => a _ (k i le_rfl)⟩,
    ⟨fun _ _ _ r s => Ideal.cap BlakeCipher.rho1 (by positivity) fun l => rare_mono (fun _ => mt fun k => b _ (leafDown k)) (stepKU (hkX i) tSeal_k.1 z mK_seal r s l), fun _ => (stepKUB (hkX i) tSeal_k.1 z mK_seal).imp fun _ => mt fun k => b _ (leafDown k)⟩,
    ⟨fun Q => rare_mono (fun _ => mt (g _)) ((w n).1 Q), fun T => ((w n).2 T).imp fun _ => mt (g _)⟩, e⟩
/-- End, the child's table from the list near its first tree -/
theorem imageQ_end : EndsQ τ ρ c d y f ct pin Ln (c.dcC d.g) := have k := laneV o; have ⟨_, a, b, _, _, u⟩ := kidWide k
  endsQ Ln o fun n => ⟨capC fun _ l => Ideal.rare _ (fun _ => id) fun A e => (Ideal.PrC_empty ..).trans_le (stepKidQ n k l A e), fun T => (HiddenChild.child_q a b u T).imp fun _ => mt (downCFile n k)⟩
#print axioms imageQ_end
end CompiledCircuits.Cfg
