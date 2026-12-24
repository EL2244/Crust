import Extraction
open Finset BigOperators Classical
namespace TapeTheorems.CompiledLine.MainStatementsModel
open Car Sys Space Main
variable {S : Sys} (M : Main S) {Q T : ℕ} {κ : ℝ}
theorem simplest_time (ok : S.OK) {sz Nb cb ℓ k1 k2 r t F ε} (s : Simplest S sz Nb cb ℓ k1 k2 r t F ε)
    (h : Hyp M Q T κ (cb * Q)) (v : ℕ) (hv : ∀ id, S.leaf id → S.v id ≤ v) :
    M.TN ≤ Q * (cb * (12 * Nb * ((k1 + 1) * (k2 + 1)))) ∧
    M.space.MeanU (fun ω tp => ∑ a ∈ M.Need ω.1, M.fillTime ω tp a) ≤
      .ofReal (Q * (cb * (12 * Nb * ((k1 + 1) * (k2 + 1)) * (F * v) + v))) := by
  have th := main_theorem_form M ok (weights_of_sizes (by positivity) sz s.α s.wn s.rule) h
  have F0 := s.F0
  have a4 : ∀ id hd c, (S.rp id hd c).n ≤ 12 * Nb * ((k1 + 1) * (k2 + 1)) := fun id hd c =>
    (simple_reader (s.rp id hd c).1 s.N6).2.2.trans (by
    have : ((S.rp id hd c).k1 + 2 : ℝ) ≤ k1 + 1 := by exact_mod_cast Nat.succ_le_succ (s.rp id hd c).2.1
    have : ((S.rp id hd c).k2 + 2 : ℝ) ≤ k2 + 1 := by exact_mod_cast Nat.succ_le_succ (s.rp id hd c).2.2
    gcongr)
  have big : (1 : ℝ) ≤ 12 * Nb * ((k1 + 1) * (k2 + 1)) := by
    have : (6 : ℝ) ≤ Nb := by exact_mod_cast s.N6
    have : (1 : ℝ) ≤ (k1 + 1) * (k2 + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) k1, Nat.cast_nonneg (α := ℝ) k2, mul_nonneg (Nat.cast_nonneg (α := ℝ) k1) (Nat.cast_nonneg (α := ℝ) k2)]
    nlinarith
  have vs : ∀ id hd c, S.vs id hd c ≤ F * v := fun id hd c => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (s.F_le id hd c) (Nat.cast_nonneg v))
    rw [Sys.vs, Sys.F, ← List.sum_map_mul_right]
    refine List.sum_le_sum fun i _ => ?_
    by_cases l : S.leaf i
    · have : (S.v i : ℝ) ≤ v := by exact_mod_cast hv i l
      simp [ind, l, ok.one_slot i l, this]
    · simp [ind, l]; positivity
  have mx : ∀ (Λ : Wt S) (B : ℝ), 0 ≤ B → (∀ id hd c i, 0 ≤ Λ id hd c i ∧ Λ id hd c i ≤ B) → S.Max Λ (cb * B) := fun Λ B B0 hB =>
    ⟨by positivity, fun id hd _ i _ => (mul_le_of_le_one_left (sum_nonneg fun c _ => (hB _ _ _ _).1)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ((sum_le_card_nsmul _ _ _ fun c _ => (hB _ _ _ _).2).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (s.types id).1) B0)))⟩
  refine ⟨th.2.1 _ (mx _ _ (by positivity) fun id hd c i => ⟨(ΛNL0 _ _ _ _).1, ?_⟩),
    th.2.2 _ (mx _ _ (by positivity) fun id hd c i => ⟨(ΛNL0 _ _ _ _).2, ?_⟩)⟩
  · unfold Sys.ΛN ind; split_ifs
    · simpa using a4 id hd c
    · simp; positivity
  · have n0 := (S.rp id hd c).n0
    have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have Fv := mul_nonneg F0 v0
    unfold Sys.ΛL ind
    by_cases l : S.leaf id
    · have : (S.v id : ℝ) ≤ v := by exact_mod_cast hv id l
      have : (0 : ℝ) ≤ S.v id := Nat.cast_nonneg _
      simp only [l, not_true, false_and, if_false, zero_mul, add_zero]
      split_ifs <;> nlinarith
    · have := mul_le_mul_of_nonneg_left (vs id hd c) n0
      have := mul_le_mul_of_nonneg_right (a4 id hd c) Fv
      simp only [l, false_and, if_false, zero_mul, zero_add]
      split_ifs <;> nlinarith
/-- The time of the simplest case, in draws (multiply by T), when v ≤ ℓ. -/
theorem simplest_time_closed (ok : S.OK) {sz Nb cb ℓ k1 k2 r t F ε} (s : Simplest S sz Nb cb ℓ k1 k2 r t F ε)
    (h : Hyp M Q T κ (cb * Q)) (l1 : 1 ≤ ℓ) (hv : ∀ id, S.leaf id → S.v id ≤ ℓ) : ∃ b : ℝ,
    M.space.MeanU (fun ω tp => ∑ a ∈ M.Need ω.1, M.fillTime ω tp a) ≤ .ofReal b ∧
    1 + M.TN + b ≤ 12 * cb * Nb * (k1 + 1) * (k2 + 1) * (F + 2) * ℓ * Q := by
  obtain ⟨a, b⟩ := simplest_time M ok s h ℓ hv
  refine ⟨_, b, ?_⟩
  have x1 : (1 : ℝ) ≤ cb * Q := by
    exact_mod_cast Nat.pos_of_ne_zero fun e : cb * Q = 0 => h.Z0.ne' (by rw [← Nat.cast_mul, e]; simp)
  have a6 : (6 : ℝ) ≤ Nb * ((k1 + 1) * (k2 + 1)) := by
    exact_mod_cast s.N6.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have l : (1 : ℝ) ≤ ℓ := by exact_mod_cast l1
  have p1 := one_le_mul_of_one_le_of_one_le x1 l
  have p2 := mul_le_mul_of_nonneg_left a6 (zero_le_one.trans p1)
  have p3 := mul_le_mul_of_nonneg_left l (mul_nonneg (zero_le_one.trans x1) (le_trans (by norm_num) a6))
  linarith
#print axioms simplest_time_closed
#print axioms simplest_time
end TapeTheorems.CompiledLine.MainStatementsModel
