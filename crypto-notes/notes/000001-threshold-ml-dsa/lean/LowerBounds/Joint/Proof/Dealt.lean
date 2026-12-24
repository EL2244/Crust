import LowerBounds.Joint.Statement.Dealt
import LowerBounds.Joint.Proof.Calls

/-! # The chain rule, and dealt nonces -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Real (logb logb_mul)

open Classical in
/-- If `g` and `k` together fix `u`, then `H(f | g) ≤ H(k | g) + H(f | u)`. -/
theorem condEnt_chain {Ω T K U V : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (g : Ω → T) (k : Ω → K) (u : Ω → U)
    (f : Ω → V) (hu : ∀ ω ω', g ω = g ω' → k ω = k ω' → u ω = u ω') :
    condEnt w g f ≤ condEnt w g k + condEnt w u f := by
  let m : (Ω → Prop) → ℝ := fun E => ∑ ω ∈ univ.filter E, w ω
  have m0 : ∀ E, 0 ≤ m E := fun E => sum_nonneg fun ω _ => hw ω
  have mp : ∀ (E : Ω → Prop) ω, E ω → 0 < w ω → 0 < m E := fun E ω e h =>
    h.trans_le (single_le_sum (fun ω _ => hw ω) (mem_filter.2 ⟨mem_univ ω, e⟩))
  let c : Ω → V → ℝ := fun ω v => m (fun ω' => u ω' = u ω ∧ f ω' = v) / m fun ω' => u ω' = u ω
  have c0 : ∀ ω v, 0 ≤ c ω v := fun ω v => div_nonneg (m0 _) (m0 _)
  have c1 : ∀ ω (S : Finset V), ∑ v ∈ S, c ω v ≤ 1 := fun ω S => by
    rw [← sum_div]
    refine div_le_one_of_le₀ ?_ (m0 _)
    simp only [m, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun ν _ => ?_
    by_cases e : u ν = u ω
    · simp only [e, true_and, if_true, sum_ite_eq]; split_ifs; exacts [le_rfl, hw ν]
    · simp [e]
  have low : ∀ ω, m (fun ν => g ν = g ω ∧ k ν = k ω) / m (fun ν => g ν = g ω) * c ω (f ω) ≤
      (∑ ν ∈ univ.filter fun ν => g ν = g ω, w ν * c ν (f ω)) / m fun ν => g ν = g ω := fun ω => by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (m0 _)
    simp only [m, sum_filter, sum_mul]
    refine sum_le_sum fun ν _ => ?_
    by_cases e : g ν = g ω
    · by_cases e' : k ν = k ω
      · simp only [e, e', and_self, if_true, c, hu ν ω e e', le_refl]
      · simp only [e, e', and_false, if_false, if_true, zero_mul]; exact mul_nonneg (hw ν) (c0 _ _)
    · simp [e]
  have pos : ∀ ω, 0 < w ω → 0 < m (fun ν => g ν = g ω ∧ k ν = k ω) / m (fun ν => g ν = g ω) ∧ 0 < c ω (f ω) := fun ω h =>
    ⟨div_pos (mp _ ω ⟨rfl, rfl⟩ h) (mp _ ω rfl h), div_pos (mp _ ω ⟨rfl, rfl⟩ h) (mp _ ω rfl h)⟩
  refine (condEnt_le' hw g f (fun t v => (∑ ν ∈ univ.filter fun ν => g ν = t, w ν * c ν v) / m fun ν => g ν = t)
    (fun t v => div_nonneg (sum_nonneg fun ν _ => mul_nonneg (hw ν) (c0 _ _)) (m0 _)) (fun t S => ?_)
    fun ω h => (mul_pos (pos ω h).1 (pos ω h).2).trans_le (low ω)).trans ?_
  · rw [← sum_div]
    refine div_le_one_of_le₀ ?_ (m0 _)
    rw [sum_comm]
    exact sum_le_sum fun ν _ => by rw [← mul_sum]; exact mul_le_of_le_one_right (hw ν) (c1 ν S)
  · unfold condEnt
    rw [← neg_add, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_le_sum fun ω _ => ?_
    rcases (hw ω).eq_or_lt with h | h
    · simp [← h]
    have := Real.logb_le_logb_of_le (b := 2) one_lt_two (mul_pos (pos ω h).1 (pos ω h).2) (low ω)
    rw [logb_mul (pos ω h).1.ne' (pos ω h).2.ne'] at this
    rw [← mul_add, ← mul_neg]
    refine mul_le_mul_of_nonneg_left (neg_le_neg (le_trans (le_of_eq ?_) this)) h.le
    simp only [m, c]; congr

theorem claimDealt : ClaimDealt := by
  intro ι _ _ X _ K _ M T _ π n q W Y g hn hY hq hg
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : Hides π.f 1 1 := ⟨one_pos, one_pos, fun _ _ => (card_le_univ _).trans (by simp), by simp⟩
  have le : ∀ h, condEnt π.wt (g h) Y - condEnt π.wt (g h) Prod.fst ≤ π.net 1 1 univ (fun _ _ _ _ => true) Y h := fun h => by
    have := condEnt_chain (Protocol.wt_nonneg (π := π)) (g h) Prod.fst (π.others h) Y (hg h)
    simp only [Protocol.net, Nat.cast_one, Real.logb_one, mul_zero, add_zero, sum_const_zero, sub_zero]; linarith
  refine ⟨le_trans (sum_le_sum fun h _ => ?_) (claimCallsBox π 1 1 n q W Y univ (fun _ _ _ _ => true) hn hL hY hq),
    le_trans (sum_le_sum fun h _ => ?_) (claimCalls π 1 1 n q W Y univ (fun _ _ _ _ => true) hn hL hY hq)⟩
  · exact Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right (le h) n0.le)
  · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
      (div_le_div_of_nonneg_right (by linarith [le h]) n0.le)) (by positivity)

end LowerBounds.Joint
