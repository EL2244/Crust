import Refine.MoulinMajorityFull.Proof.CheckSecond
import Refine.MoulinMajorityFull.Proof.PackedCheckSmall
import Refine.MoulinMajorityFull.Proof.PackedCheckSums15Claims
import Refine.MoulinMajorityFull.Proof.PackedProgCheckBase
import MoulinMajority.Model.PackedSteps
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset
variable {G : Setup} {t : MoulinMajority.Task G}

def ownW (t : MoulinMajority.Task G) (v : Dealt) (j : ℕ) : Fp := keptAt t v (2816 + 256 * t.attempts + j)
def pairW (t : MoulinMajority.Task G) (v : Dealt) (j : ℕ) : Fp := plainAt t v (start t 11 + j)

theorem ownW_eq (v : Dealt) {j : ℕ} (hj : j < ownCount t) : ownW t v j = v true (Packed.top t true + j) := by
  unfold ownW keptAt ownCount at *
  have e : (count t true).1 - rest t true = 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 := by
    simp [count]; omega
  simp only [e]
  rw [if_pos (by omega)]
  simp only [Packed.top, if_true]
  congr 1; omega

theorem pairW_eq (v : Dealt) {j : ℕ} (hj : j < 24) : pairW t v j = v false (Packed.top t false + j) := by
  unfold pairW plainAt
  have e : (count t false).1 - rest t false = start t 11 + 24 := by
    simp only [count, Bool.false_eq_true, if_false]; omega
  simp only [e]
  rw [if_pos (by omega)]
  simp only [Packed.top, Bool.false_eq_true, if_false]
  congr 1; simp only [count, Bool.false_eq_true, if_false]; omega

theorem quad4_ownW (v : Dealt) {n m : ℕ} (h : n + 8 * m + 8 ≤ ownCount t) :
    quad4 (fun j => ownW t v (n + j)) m = ch t v true (n + 8 * m) := by
  unfold quad4 ch
  congr 1; funext c
  show ownW t v (n + (8 * m + c)) = _
  rw [ownW_eq v (by have := c.isLt; omega)]
  congr 1; omega

theorem quad4_pairW (v : Dealt) {m : ℕ} (h : m < 3) : quad4 (pairW t v) m = ch t v false (8 * m) := by
  unfold quad4 ch
  congr 1; funext c
  rw [pairW_eq v (by have := c.isLt; omega), Nat.add_assoc]

theorem fourthAt_eq (P : Plan) (c : InnerProduct) (e : ℕ) :
    Check.fourthAt P c e = P.fourth.masked c 0 e := by
  simp [Check.fourthAt, Fold.masked, Plan.fourth]

theorem folded_congr (R : Fold) (c : InnerProduct) {ρ ρ' : ℕ → Kp}
    (h : ∀ m < 2 * R.len - 1, ρ m = ρ' m) (τ) (r : Kp) : R.folded c ρ τ r = R.folded c ρ' τ r := by
  unfold Fold.folded
  congr 1
  unfold Check.through
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.1 hn
  congr 1
  unfold Fold.opened
  simp only []
  split_ifs with h1 h2
  · rw [h n (by omega)]
  · congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [h m (by have := Finset.mem_Ico.1 hm; omega)]
  · rw [h (n - 1) (by omega)]

theorem quad4_ownW0 (v : Dealt) {m : ℕ} (h : 8 * m + 8 ≤ ownCount t) : quad4 (ownW t v) m = ch t v true (8 * m) := by
  have := quad4_ownW (t := t) v (n := 0) (m := m) (by omega)
  simpa using this

theorem c₃_code (hk : 0 < t.slots) {V : View} {v : Dealt} {l : List SlotRelation} {keeps : Bool} (h : Reads V t v l keeps)
    (hB : mixBase t + polysPerVector t ≤ l.length) {y : Course} (hyl : y.l = l) (pt : ℕ) :
    ((plan t).second.folded (firstClaim t (Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V) y.r₀.1 y.σ pt) 0 0 y.r₁).cons
      (quad4 (pairW t v) 0) (quad4 (pairW t v) 1) = c₃ t y v pt := by
  rw [firstClaim_eq hk h hB, quad4_pairW v (by omega), quad4_pairW v (by omega)]
  unfold c₃ c₁
  rw [hyl]

theorem c₃'_code (hk : 0 < t.slots) {V : View} {v : Dealt} {l : List SlotRelation} {l' : List OpenedRelation} (h : Reads V t v l true)
    (hB : mixBase t + polysPerVector t ≤ l.length) {y : Course} (hyl : y.l = l) (hyl' : y.l' = l')
    {W : (ℕ → Kp) × (ℕ → Fp) × Kp}
    (hW : W.1 = (combined (MoulinMajority.read v) y.r₀.1 l').x ∧ (∀ e, algebraMap Fp Kp (W.2.1 e) = (combined (MoulinMajority.read v) y.r₀.1 l').y e) ∧
      W.2.2 = (combined (MoulinMajority.read v) y.r₀.1 l').z) :
    ((plan t).second.folded (secondClaim (Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V) y.r₀.1 W)
      (fun m => quad4 (fun j => ownW t v (32 + j)) m) y.τ₂ y.r₁).cons
      (quad4 (ownW t v) (2 * (plan t).k1 + 2)) (quad4 (ownW t v) (2 * (plan t).k1 + 3)) = c₃' t y v := by
  rw [secondClaim_eq hk h hB y.r₀.1 y.σ hW]
  have ho : ownCount t = 32 + 16 * (plan t).k1 + 16 * (plan t).k2 := rfl
  rw [quad4_ownW0 v (by omega), quad4_ownW0 v (by omega)]
  unfold c₃' c₁'
  rw [hyl, hyl']
  congr 1
  · refine folded_congr _ _ (fun m hm => ?_) _ _
    unfold mask2
    rw [quad4_ownW v (by simp only [Plan.second] at hm; omega)]
  · congr 1; ring
  · congr 1; ring

theorem field4_code {v : Dealt} {y : Course} {i : Party G} {keeps : Bool} {c₃c c₃c' : InnerProduct}
    (hc3 : c₃c = c₃ t y v (G.point i)) (hc3' : keeps = true → c₃c' = c₃' t y v)
    (hwk : keeps = false → (weightIn t.dealers.toFinset i).1 = 0) {e : ℕ} (he : e < 2 * (plan t).k2) :
    mu t i y.σ * Check.fourthAt (plan t) c₃c e +
      (if keeps = true ∧ e < 2 * (plan t).k2 then (weightIn t.dealers.toFinset i).1 •
        (Check.fourthAt (plan t) c₃c' e - quad4 (fun j => ownW t v (16 * (plan t).k1 + 32 + j)) e) else 0) =
      field4 t y v i e := by
  unfold field4
  rw [fourthAt_eq, hc3]
  congr 1
  cases keeps
  · rw [if_neg (by simp), hwk rfl, zero_smul]
  · rw [if_pos ⟨rfl, he⟩, fourthAt_eq, hc3' rfl, quad4_ownW v (by unfold ownCount; omega)]
    congr 1
    unfold Fold.masked mask4
    simp
end Refine.MoulinMajorityFull.Packed
