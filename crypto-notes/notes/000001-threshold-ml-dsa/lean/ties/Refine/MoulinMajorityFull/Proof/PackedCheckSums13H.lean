import Refine.MoulinMajorityFull.Proof.PackedCheckFirst
import Refine.MoulinMajorityFull.Proof.PackedCheckSmall
import Refine.MoulinMajorityFull.Proof.PackedCheckSums
import Refine.MoulinMajorityFull.Proof.PackedCheckTailProducts
import MoulinMajority.Model.PackedSteps
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Moulin.Proof MoulinMajority

theorem H_congr (R : Fold) {c c' : _} (hx : ∀ n, c.x n = c'.x n) (hy : ∀ n, c.y n = c'.y n) (r : Kp) :
    R.H c r = R.H c' r := by
  have ex : c.x = c'.x := funext hx
  have ey : c.y = c'.y := funext hy
  simp only [Fold.H, Fold.ext, ex, ey]

theorem tailedH_first {G : Setup} {t : MoulinMajority.Task G} (hk : 0 < t.slots) {V : View} {v : Dealt} {l : List SlotRelation} {keeps : Bool}
    (h : Reads V t v l keeps) (hB : mixBase t + polysPerVector t ≤ l.length) (D : Check.Dim) (hD : D.second = (plan t).second)
    (r σ : Kp) (x e : ℕ) :
    tailedH D ((Run.of t.slots (polysPerUnit t) r σ V).x' (polysPerUnit t)) (Run.of t.slots (polysPerUnit t) r σ V).y'
        ((Run.of t.slots (polysPerUnit t) r σ V).y.length + 1) (polysPerUnit t) (fun j => mixWeight t r σ j x) e =
      (plan t).second.masked (packedPart t (MoulinMajority.read v) x r σ l) 0 e := by
  obtain ⟨-, -, hx, hy, -⟩ := first_run hk h hB r σ x
  unfold tailedH Fold.masked
  rw [hD]
  rw [if_neg (show ¬ (e < (plan t).second.first) from Nat.not_lt.2 (Nat.zero_le e)), Pi.zero_apply, sub_zero]
  refine H_congr _ (fun n => hx n) (fun p => ?_) _
  rw [← hy p]
  simp only [tailAt]
  congr 1
  by_cases hp : (Run.of t.slots (polysPerUnit t) r σ V).y.length + 1 ≤ p ∧ p < (Run.of t.slots (polysPerUnit t) r σ V).y.length + 1 + polysPerUnit t
  · rw [if_pos hp, if_pos (by omega)]
    congr 1
  · rw [if_neg hp, if_neg (by omega)]

theorem keptH_second {G : Setup} {t : MoulinMajority.Task G} (D : Check.Dim) (hD : D.second = (plan t).second)
    {W : (ℕ → Kp) × (ℕ → Fp) × Kp} {v : Dealt} {ρ σ : Kp} {l : List SlotRelation} {l' : List OpenedRelation}
    (hW1 : W.1 = (combined (MoulinMajority.read v) ρ l').x) (hW2 : ∀ e, algebraMap Fp Kp (W.2.1 e) = (combined (MoulinMajority.read v) ρ l').y e)
    (m : ℕ → Kp) (e : ℕ) :
    keptH D W (ρ ^ l.length) e - m e = (plan t).second.masked (plainPart t (MoulinMajority.read v) ρ σ l l') m e := by
  unfold keptH Fold.masked
  rw [hD, if_neg (show ¬ (e < (plan t).second.first) from Nat.not_lt.2 (Nat.zero_le e))]
  congr 1
  refine H_congr _ (fun n => ?_) (fun p => ?_) _
  · simp only [plainPart, hW1]
  · simp only [plainPart, hW2]

theorem field2_code_eq {G : Setup} {t : MoulinMajority.Task G} (hk : 0 < t.slots) {V : View} {v : Dealt} {l : List SlotRelation}
    {l' : List OpenedRelation} {keeps : Bool} (h : Reads V t v l keeps) (hB : mixBase t + polysPerVector t ≤ l.length) (D : Check.Dim)
    (hD : D.second = (plan t).second) (y : Course) (hyl : y.l = l) (hyl' : y.l' = l') (i : Party G)
    (hkeep : keeps = decide (i ∈ t.signers)) (hsub : ∀ j ∈ t.dealers, j ∈ t.signers)
    {W : (ℕ → Kp) × (ℕ → Fp) × Kp}
    (hW : i ∈ t.signers → W.1 = (combined (MoulinMajority.read v) y.r₀.1 l').x ∧
      ∀ e, algebraMap Fp Kp (W.2.1 e) = (combined (MoulinMajority.read v) y.r₀.1 l').y e)
    {M : ℕ → Fp} (hM : i ∈ t.signers → ∀ e < 2 * D.k1 - 2, quad4 (fun j => M (32 + j)) e = mask2 t v e) (e : ℕ) :
    mu t i y.σ * tailedH D ((Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V).x' (polysPerUnit t)) (Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V).y'
        ((Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V).y.length + 1) (polysPerUnit t) (fun j => mixWeight t y.r₀.1 y.σ j (G.point i)) e +
      (if keeps ∧ e < 2 * D.k1 - 2 then (weightIn t.dealers.toFinset i).1 •
        (keptH D W (y.r₀.1 ^ (Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V).claims) e - quad4 (fun j => M (32 + j)) e) else 0) =
      field2 t y v i e ∨ 2 * D.k1 - 2 ≤ e := by
  by_cases he : e < 2 * D.k1 - 2
  · left
    obtain ⟨-, hcl, -, -, -⟩ := first_run hk h hB y.r₀.1 y.σ (G.point i)
    rw [tailedH_first hk h hB D hD]
    unfold field2 c₁ c₁'
    rw [hyl, hyl']
    congr 1
    by_cases hki : i ∈ t.signers
    · have hkt : keeps = true := by rw [hkeep]; simp [hki]
      rw [if_pos ⟨hkt, he⟩, hcl]
      obtain ⟨hW1, hW2⟩ := hW hki
      rw [keptH_second D hD hW1 hW2 _ e]
      congr 1
      have := hM hki
      simp only [Fold.masked]
      rw [this e he]
    · have hkt : keeps = false := by rw [hkeep]; simp [hki]
      rw [if_neg (by simp [hkt])]
      have hnd : i ∉ t.dealers.toFinset := fun hd => hki (hsub i (List.mem_toFinset.1 hd))
      simp [weightIn, hnd]
  · right; omega
end Refine.MoulinMajorityFull.Packed
