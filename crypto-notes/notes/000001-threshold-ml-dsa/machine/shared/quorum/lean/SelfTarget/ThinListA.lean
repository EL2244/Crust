import SelfTarget.ThinTail
import SelfTarget.ThinTable
/-! Ratios of neighbouring chances of the binomial law, and a test that certifies thresholds. -/
namespace Threshold.Target
open Skel Skel.Dist
namespace Ls
def massOf (d : Dist Bool) (n k : Nat) : Rat := ((iid d n).map (·.count true)).Pr (· == k)
theorem mass_zero (d : Dist Bool) (k : Nat) : massOf d 0 k = ind (0 == k) := by
  simp only [massOf, iid, Pr, E_map, E_pure, List.count_nil]
variable {d : Dist Bool} {p : Rat} (h : ∀ f : Bool → Rat, d.E f = p * f true + (1 - p) * f false)
include h
theorem mass_succ (n k : Nat) : massOf d (n + 1) (k + 1) = p * massOf d n k + (1 - p) * massOf d n (k + 1) := by
  simp only [massOf, iid, Pr, E_map, E_bind]
  rw [h]
  simp
theorem mass_none (n : Nat) : massOf d (n + 1) 0 = (1 - p) * massOf d n 0 := by
  simp only [massOf, iid, Pr, E_map, E_bind]
  rw [h]
  simp [E_zero]
theorem mass_ratio (n k : Nat) : ((k : Rat) + 1) * (1 - p) * massOf d n (k + 1) = ((n : Rat) - k) * p * massOf d n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [mass_zero]
  | succ n ih =>
    have a := ih k
    cases k with
    | zero => rw [mass_succ h, mass_none h, Rat.natCast_add]; simp only [Rat.natCast_ofNat] at *; grind
    | succ k =>
      have b := ih k
      rw [mass_succ h, mass_succ h n k, Rat.natCast_add n]
      rw [Rat.natCast_add k] at *
      simp only [Rat.natCast_ofNat] at *
      grind
end Ls
theorem binomial_ratio {L a : Nat} (hL : 0 < L) (ha : a ≤ L) (k : Nat) :
    ((k : Rat) + 1) * (1 - a * (L : Rat)⁻¹) * (binomial L a).Pr (· == k + 1) = ((L : Rat) - k) * (a * (L : Rat)⁻¹) * (binomial L a).Pr (· == k) := by
  refine Ls.mass_ratio (fun f => ?_) L k
  have c0 := Tl.coin hL ha 0
  have c1 := Tl.coin hL ha 1
  rw [E_congr _ (g := fun b => (if b = true then 1 + 0 else 1) * (2 * f false - f true) + (if b = true then 1 + 1 else 1) * (f true - f false))
    fun b => by cases b <;> simp <;> grind, E_add, E_mul_right, E_mul_right, c0, c1]
  grind
theorem Ls.band_sum (d : Dist Nat) (lo n : Nat) :
    lsum (List.range n) (fun i => d.Pr (· == lo + i)) = d.Pr fun x => decide (lo ≤ x ∧ x < lo + n) := by
  induction n with
  | zero =>
    unfold Pr
    rw [E_congr _ (g := fun _ => 0) fun x => congrArg ind (decide_eq_false (show ¬ (lo ≤ x ∧ x < lo + 0) by omega)), E_zero]; rfl
  | succ n ih =>
    rw [List.range_succ, lsum_append, ih, show lsum [n] (fun i => d.Pr (· == lo + i)) = d.Pr (· == lo + n) by simp [lsum]]
    unfold Pr
    rw [← E_add]
    refine E_congr _ fun x => ?_
    dsimp only
    by_cases e : x = lo + n
    · rw [decide_eq_true (show lo ≤ x ∧ x < lo + (n + 1) by omega), decide_eq_false (show ¬ (lo ≤ x ∧ x < lo + n) by omega),
        beq_iff_eq.2 e, ind_false, Rat.zero_add]
    · rw [beq_eq_false_iff_ne.2 e, ind_false, Rat.add_zero]
      exact congrArg ind (decide_eq_decide.2 (by omega))
/-- Bounds on the scaled chances from both sides certify thresholds. -/
theorem steps_of_check {d : Dist Nat} {τ : Nat → Nat} {lo n P : Nat} {w : Rat} (w0 : 0 < w) (dn up : Nat → Rat)
    (hdn : ∀ i < n, dn i ≤ w * d.Pr (· == lo + i)) (hup : ∀ i < n, w * d.Pr (· == lo + i) ≤ up i)
    (zero : τ 0 = 0) (mono : ∀ i, τ i ≤ τ (i + 1)) (top : τ n ≤ 2 ^ P)
    (chk : ∀ i < n, 2 ^ P * up i ≤ ((τ (i + 1) : Rat) - τ i + 2) * lsum (List.range n) dn) : Steps d τ lo n P where
  zero := zero
  mono := mono
  top := top
  step i hi := by
    have s : lsum (List.range n) dn ≤ w := by
      refine Rat.le_trans (lsum_le fun j hj => hdn j (List.mem_range.1 hj)) ?_
      rw [lsum_mul_left, Ls.band_sum]
      have := Rat.mul_le_mul_of_nonneg_left (E_test_le_one d (test_ind fun x => decide (lo ≤ x ∧ x < lo + n))) (Rat.le_of_lt w0)
      rwa [Rat.mul_one] at this
    have m : (τ i : Rat) ≤ τ (i + 1) := Rat.natCast_le_natCast.2 (mono i)
    have a := Rat.mul_le_mul_of_nonneg_left (hup i hi) (Rat.pow_nonneg (n := P) (show (0 : Rat) ≤ 2 by decide))
    have b := Rat.mul_le_mul_of_nonneg_left s (show (0 : Rat) ≤ (τ (i + 1) : Rat) - τ i + 2 by grind)
    have c : (2 ^ P * d.Pr (· == lo + i)) * w ≤ ((τ (i + 1) : Rat) - τ i + 2) * w := by have := chk i hi; grind
    have e := Rat.mul_le_mul_of_nonneg_right c (inv_nonneg' (Rat.le_of_lt w0))
    rw [Rat.mul_assoc, Rat.mul_assoc (_ + 2), Rat.mul_inv_cancel _ (Rat.ne_of_gt w0), Rat.mul_one, Rat.mul_one] at e
    grind
end Threshold.Target
