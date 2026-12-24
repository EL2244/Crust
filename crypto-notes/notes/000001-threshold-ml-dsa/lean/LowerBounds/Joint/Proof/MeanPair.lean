import LowerBounds.Joint.Statement.MeanPair
import LowerBounds.Joint.Proof.Calls

/-! # Charging each call to its later end in a random order -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Equiv
variable {T : ℕ}

theorem count_places {i j : Fin T} (hij : i ≠ j) (p : Fin T) :
    (T * (T - 1) : ℝ) * ∑ σ : Perm (Fin T), (if max (σ i) (σ j) = p then 1 else 0) = 2 * p * Fintype.card (Perm (Fin T)) := by
  let c : Fin T → Fin T → ℝ := fun a b => ∑ σ : Perm (Fin T), if σ i = a ∧ σ j = b then 1 else 0
  have same : ∀ a b, a ≠ b → c a b = c i j := fun a b hab => by
    let τ : Perm (Fin T) := swap (swap i a j) b * swap i a
    have t1 : τ i = a := by
      simp only [τ, Perm.mul_apply, swap_apply_left]
      exact swap_apply_of_ne_of_ne (fun e => hij ((swap i a).injective ((swap_apply_left i a).trans e))) hab
    have t2 : τ j = b := by simp only [τ, Perm.mul_apply, swap_apply_left]
    simp only [c]
    rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
    exact sum_congr rfl fun σ _ => if_congr (by
      simp only [coe_mulLeft, Perm.mul_apply, ← t1, ← t2, τ.injective.eq_iff]) rfl rfl
  have diag : ∀ a, c a a = 0 := fun a => sum_eq_zero fun σ _ => if_neg fun e => hij (σ.injective (e.1.trans e.2.symm))
  have split : ∀ g : Fin T → Fin T → Prop, ∀ [∀ a b, Decidable (g a b)], ∑ σ : Perm (Fin T), (if g (σ i) (σ j) then 1 else 0 : ℝ) =
      c i j * ∑ a, ∑ b, if g a b ∧ a ≠ b then 1 else 0 := fun g _ => by
    rw [show ∑ σ : Perm (Fin T), (if g (σ i) (σ j) then 1 else 0 : ℝ) = ∑ a, ∑ b, if g a b then c a b else 0 by
      simp only [c]
      symm
      rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => show (if g a b then ∑ σ : Perm (Fin T),
        (if σ i = a ∧ σ j = b then (1 : ℝ) else 0) else 0) = ∑ σ : Perm (Fin T), if σ i = a ∧ σ j = b ∧ g a b then 1 else 0 by
          split_ifs with h <;> simp [h], sum_congr rfl fun a _ => sum_comm, sum_comm]
      exact sum_congr rfl fun σ _ => by simp [ite_and]]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases e : a = b
    · simp [e, diag]
    · by_cases h : g a b <;> simp [e, h, same a b e]
  have tot := split fun _ _ => True
  have n1 : ∑ a : Fin T, ∑ b : Fin T, (if True ∧ a ≠ b then 1 else 0 : ℝ) = T * (T - 1) := by
    rw [sum_congr rfl fun a _ => show ∑ b : Fin T, (if True ∧ a ≠ b then 1 else 0 : ℝ) = T - 1 by
      simp only [true_and, ite_not, ne_eq]
      rw [sum_congr rfl fun b _ => show (if a = b then 0 else 1 : ℝ) = 1 - if a = b then 1 else 0 by split_ifs <;> simp]
      simp]
    simp; ring
  have n2 : ∑ a : Fin T, ∑ b : Fin T, (if max a b = p ∧ a ≠ b then 1 else 0 : ℝ) = 2 * p := by
    rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => show (if max a b = p ∧ a ≠ b then 1 else 0 : ℝ) =
      (if a = p then (if b < p then 1 else 0) else 0) + if b = p then (if a < p then 1 else 0) else 0 by
        rcases le_total a b with h | h
        · rw [max_eq_right h]; split_ifs <;> first | (simp; done) | (exfalso; omega)
        · rw [max_eq_left h]; split_ifs <;> first | (simp; done) | (exfalso; omega)]
    simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, sum_boole]
    rw [show univ.filter (· < p) = Iio p by ext; simp, Fin.card_Iio]; ring
  rw [n1] at tot
  rw [split fun a b => max a b = p, n2]
  simp only [if_true, sum_const, card_univ, nsmul_eq_mul, mul_one] at tot
  rw [tot]; ring

theorem charged_order {X : Fin T → Type} {M A B : Type} (p : Fin T) : ∀ P : List (Step (Fin T) X M A B),
    (T * (T - 1) : ℝ) * ∑ σ : Perm (Fin T), (((charged univ (fun _ a b => decide (σ b < σ a)) (σ.symm p) P).1 : ℝ) +
      (charged univ (fun _ a b => decide (σ b < σ a)) (σ.symm p) P).2) = 2 * p * Fintype.card (Perm (Fin T)) * allCalls P
  | [] => by simp [charged, allCalls]
  | .send .. :: P => charged_order p P
  | .call i j _ _ :: P => by
    have ih := charged_order p P
    by_cases hij : i = j
    · simpa [charged, allCalls, hij] using ih
    rw [allCalls, if_pos hij, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← ih, ← count_places hij p, ← mul_add,
      ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun σ _ => ?_)
    have ne : σ i ≠ σ j := σ.injective.ne hij
    simp only [charged, ne_eq, hij, not_false_eq_true, mem_univ, and_self, if_true, decide_eq_true_eq, Prod.fst_add,
      Prod.snd_add, Nat.cast_add, eq_symm_apply]
    by_cases c : σ j < σ i
    · rw [if_pos c, max_eq_left c.le]; split_ifs <;> simp <;> ring
    · rw [if_neg c, max_eq_right (not_lt.1 c)]; split_ifs <;> simp <;> ring

theorem claimMeanPair : ClaimMeanPair := by
  intro T X _ K _ M A B _ _ _ π L n q W Y H ν hT hn hL hY hq hH hν
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have T2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have c0 : (0 : ℝ) < Fintype.card (Perm (Fin T)) := by exact_mod_cast Fintype.card_pos
  let net : Perm (Fin T) → Fin T → ℝ := fun σ p => π.net L L univ (fun _ _ a b => decide (σ b < σ a)) Y (σ.symm p)
  have mean : ∀ p : Fin T, Fintype.card (Perm (Fin T)) * (H - p * ν * Real.logb 2 L) ≤ ∑ σ, net σ p := fun p => by
    have e : ∑ σ : Perm (Fin T), ∑ κ, π.key κ *
        ((charged univ (fun _ a b => decide (σ b < σ a)) (σ.symm p) (π.steps κ)).1 * Real.logb 2 L +
        (charged univ (fun _ a b => decide (σ b < σ a)) (σ.symm p) (π.steps κ)).2 * Real.logb 2 L) =
        Fintype.card (Perm (Fin T)) * (p * ν * Real.logb 2 L) := by
      refine mul_left_cancel₀ (show (T * (T - 1) : ℝ) ≠ 0 by nlinarith) ?_
      simp only [← add_mul]
      rw [sum_comm, mul_sum, sum_congr rfl fun κ _ => show _ = 2 * p * Fintype.card (Perm (Fin T)) * Real.logb 2 L *
        (π.key κ * allCalls (π.steps κ)) by
          rw [← mul_sum, ← sum_mul]; linear_combination π.key κ * Real.logb 2 L * charged_order p (π.steps κ),
        ← mul_sum, hν]
      ring
    simp only [net, Protocol.net, sum_sub_distrib, e, mul_sub]
    have := sum_le_sum (s := univ) fun (σ : Perm (Fin T)) _ => hH (σ.symm p)
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    linarith
  have jensen : ∀ (s : ℝ), 0 < s → ∀ p : Fin T, Fintype.card (Perm (Fin T)) * (2 : ℝ) ^ (s * (H - p * ν * Real.logb 2 L) / n) ≤
      ∑ σ, (2 : ℝ) ^ (s * net σ p / n) := fun s s0 p => by
    set x₀ := s * (H - p * ν * Real.logb 2 L) / n
    have l2 := Real.log_pos one_lt_two
    have := sum_le_sum (s := univ) fun (σ : Perm (Fin T)) _ => show (2 : ℝ) ^ x₀ * (1 + Real.log 2 * (s * net σ p / n - x₀)) ≤
        2 ^ (s * net σ p / n) by
      rw [show s * net σ p / n = x₀ + (s * net σ p / n - x₀) by ring, Real.rpow_add two_pos, add_sub_cancel_left,
        Real.rpow_def_of_pos two_pos (_ - _)]
      exact mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le (Real.add_one_le_exp _)) (by positivity)
    refine le_trans ?_ this
    rw [← mul_sum, mul_comm, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_div, ← mul_sum, sum_const, sum_const,
      card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg l2.le (sub_nonneg.2 ?_))) (by positivity)
    rw [← mul_div_assoc, mul_left_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mean p) s0.le) n0.le
  constructor
  · refine le_of_mul_le_mul_left ?_ c0
    have := sum_le_sum (s := univ) fun p _ => jensen 1 one_pos p
    simp only [one_mul] at this
    rw [mul_sum]
    refine this.trans ?_
    rw [sum_comm, ← nsmul_eq_mul, ← card_univ]
    refine sum_le_card_nsmul _ _ _ fun σ _ => ?_
    simpa using (Equiv.sum_comp σ.symm _).trans_le (claimCallsBox π L L n q W Y univ _ hn hL hY hq)
  · refine le_of_mul_le_mul_left ?_ c0
    rw [← sum_div, ← mul_div_assoc, mul_sum]
    refine (div_le_div_of_nonneg_right (sum_le_sum fun p _ => jensen 2 two_pos p) (by positivity)).trans ?_
    rw [sum_comm, sum_div, ← nsmul_eq_mul, ← card_univ]
    refine sum_le_card_nsmul _ _ _ fun σ _ => ?_
    rw [sum_div]
    simpa using (Equiv.sum_comp σ.symm _).trans_le (claimCalls π L L n q W Y univ _ hn hL hY hq)

end LowerBounds.Joint
