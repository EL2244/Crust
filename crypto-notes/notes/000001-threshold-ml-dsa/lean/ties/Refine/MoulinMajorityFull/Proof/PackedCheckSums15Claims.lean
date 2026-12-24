import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.PackedCheckSums2
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
import Refine.MoulinMajorityFull.Proof.QuorumLoops
import MoulinMajority.Proof.Packed.SizeForms
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset
variable {G : Setup} {t : MoulinMajority.Task G}

theorem firstClaim_eq (hk : 0 < t.slots) {V : View} {v : Dealt} {l : List SlotRelation} {keeps : Bool}
    (h : Reads V t v l keeps) (hB : mixBase t + polysPerVector t ≤ l.length) (ρ σ : Kp) (pt : ℕ) :
    firstClaim t (Run.of t.slots (polysPerUnit t) ρ σ V) ρ σ pt = packedPart t (MoulinMajority.read v) pt ρ σ l := by
  obtain ⟨-, -, hx, hy, -⟩ := first_run hk h hB ρ σ pt
  have e : packedPart t (MoulinMajority.read v) pt ρ σ l =
      ⟨(packedPart t (MoulinMajority.read v) pt ρ σ l).x, (packedPart t (MoulinMajority.read v) pt ρ σ l).y, 0⟩ := rfl
  rw [e]
  unfold firstClaim
  congr 1
  · funext p; exact hx p
  · funext p
    rw [← hy p]
    congr 1
    unfold tailAt
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega) | (congr 1; omega)

theorem secondClaim_eq (hk : 0 < t.slots) {V : View} {v : Dealt} {l : List SlotRelation} {l' : List OpenedRelation}
    (h : Reads V t v l true) (hB : mixBase t + polysPerVector t ≤ l.length) (ρ σ : Kp) {W : (ℕ → Kp) × (ℕ → Fp) × Kp}
    (hW : W.1 = (combined (MoulinMajority.read v) ρ l').x ∧ (∀ e, algebraMap Fp Kp (W.2.1 e) = (combined (MoulinMajority.read v) ρ l').y e) ∧
      W.2.2 = (combined (MoulinMajority.read v) ρ l').z) :
    secondClaim (Run.of t.slots (polysPerUnit t) ρ σ V) ρ W = plainPart t (MoulinMajority.read v) ρ σ l l' := by
  obtain ⟨-, hcl, -, -, hz⟩ := first_run hk h hB ρ σ 0
  obtain ⟨w1, w2, w3⟩ := hW
  have e : plainPart t (MoulinMajority.read v) ρ σ l l' =
      ⟨(plainPart t (MoulinMajority.read v) ρ σ l l').x, (plainPart t (MoulinMajority.read v) ρ σ l l').y, (plainPart t (MoulinMajority.read v) ρ σ l l').z⟩ := rfl
  rw [e]
  unfold secondClaim
  congr 1
  · funext n; simp only [plainPart, hcl, w1]
  · funext p; simp only [plainPart, w2]
  · simp only [plainPart, hcl, w3, hz rfl]; ring
end Refine.MoulinMajorityFull.Packed
