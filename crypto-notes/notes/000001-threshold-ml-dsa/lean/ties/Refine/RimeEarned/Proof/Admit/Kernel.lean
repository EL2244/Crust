import Refine.RimeEarned.Proof.Admit.Gains
/-! # The kernel -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Adm
open Chol
open Whiteout (cosine cosines)
/-- The kernel at the distance j. -/
def kr (γ : ℕ → ℕ) (j : ℕ) : ℤ := 32 * ∑ t ∈ range 128, γ t * cosine (j * (2 * t + 1) % 512)
theorem cos_sum_le (γ : ℕ → ℕ) (j k : ℕ) : |∑ t ∈ range k, γ t * cosine (j * (2 * t + 1) % 512)| ≤ 2 ^ 24 * (∑ t ∈ range k, γ t : ℕ) := by
  push_cast
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (cosine_small (Nat.mod_lt _ (by norm_num))) (by positivity)
theorem kr_le {γ} (h : ∑ t ∈ range 128, γ t < 2 ^ 31) (j : ℕ) : |kr γ j| ≤ 2 ^ 60 := by
  have := cos_sum_le γ j 128
  rw [kr, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 32)]
  omega
theorem kr_zero (γ) : 0 ≤ kr γ 0 := by
  have : cosine 0 = 2 ^ 24 := by rw [cosines 0 (by norm_num)]; decide
  refine mul_nonneg (by norm_num) (sum_nonneg fun t _ => ?_)
  rw [Nat.zero_mul, Nat.zero_mod, this]
  positivity
theorem kr_half (γ) : kr γ 128 = 0 := by
  have a : cosine 128 = 0 := by rw [cosines 128 (by norm_num)]; decide
  have b : cosine 384 = 0 := by rw [cosines 384 (by norm_num)]; decide
  rw [kr, sum_eq_zero, mul_zero]
  intro t _
  rcases (by omega : 128 * (2 * t + 1) % 512 = 128 ∨ 128 * (2 * t + 1) % 512 = 384) with e | e <;> simp [e, a, b]
theorem kr_mirror (γ) {j} (hj : j ≤ 256) : kr γ (256 - j) = -kr γ j := by
  rw [kr, kr, ← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  have u : j * (2 * t + 1) ≤ 256 * (2 * t + 1) := Nat.mul_le_mul_right _ hj
  have m : j * (2 * t + 1) % 512 < 512 := Nat.mod_lt _ (by norm_num)
  rw [← mul_neg, ← cosine_neg m, ← cosine_half (Nat.mod_lt _ (by norm_num)), Nat.sub_mul]
  congr 2
  omega
theorem kernel_inner_spec (a row : Array I32 128#usize) (γ : ℕ → ℕ) (j : ℕ) (ha : ∀ t < 128, (a.val[t]!).val = γ t)
    (hr : ∀ t < 128, (row.val[t]!).val = cosine (j * (2 * t + 1) % 512)) (h : ∑ t ∈ range 128, γ t < 2 ^ 31) :
    admit.kernel_loop0_loop0 ⟨0#usize, 128#usize⟩ a row 0#i64 ⦃ s => 32 * s.val = kr γ j ⦄ := by
  unfold admit.kernel_loop0_loop0
  refine index_loop _ (fun k s => s.val = ∑ t ∈ range k, γ t * cosine (j * (2 * t + 1) % 512)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi en hs
    have hi : i.val < 128 := hi
    simp only [admit.kernel_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨u, hu⟩
    refine spec_bind (wide_i32 _) fun u' hu' => ?_
    step as ⟨v, hv⟩
    refine spec_bind (wide_i32 _) fun v' hv' => ?_
    have eu : u'.val = γ i := by rw [hu', ← ha _ hi, hu]; simp_lists
    have ev : v'.val = cosine (j * (2 * i.val + 1) % 512) := by rw [hv', ← hr _ hi, hv]; simp_lists
    have m : |u'.val * v'.val| < 2 ^ 63 := by
      have : |u'.val| ≤ 2 ^ 31 := by rw [hu']; rw [abs_le]; scalar_tac
      have : |v'.val| ≤ 2 ^ 31 := by rw [hv']; rw [abs_le]; scalar_tac
      rw [abs_mul]; nlinarith [abs_nonneg u'.val, abs_nonneg v'.val]
    have t := cos_sum_le γ j (i.val + 1)
    have t' := sum_le_sum_of_subset (f := γ) (range_mono (show i.val + 1 ≤ 128 from hi))
    rw [sum_range_succ] at t
    simp only [lift, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [wadd64, wmul64 _ _ m, hs, eu, ev, sum_range_succ]
    rw [wmul64 _ _ m, hs, eu, ev]; omega
  · intro it it' s en hs
    simp only [admit.kernel_loop0_loop0.body, en, bind_tc_ok]
    exact ⟨_, rfl, by rw [hs]; rfl⟩
theorem kernel_spec {T} (hT : spectrum.Tables.new = ok T) (a : Array I32 128#usize) (γ : ℕ → ℕ) (ha : ∀ t < 128, (a.val[t]!).val = γ t)
    (h : ∑ t ∈ range 128, γ t < 2 ^ 31) : admit.kernel T a ⦃ r => ∀ j < 256, (r.val[j]!).val = kr γ j ⦄ := by
  obtain ⟨lk, hk⟩ := kernel_table hT
  unfold admit.kernel admit.kernel_loop0 admit.kernel_loop1
  rw [roots_eq]
  refine spec_bind (fill_loop _ (fun j (v : I64) => v.val = kr γ j) _ _ _ (by simp) (by simp) ?_ ?_) fun k1 h1 => ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 128 := hi
    simp only [admit.kernel_loop0.body, e, bind_tc_ok, roots_eq]
    step as ⟨row, hrow⟩
    refine spec_bind (kernel_inner_spec a row γ i.val ha (fun t ht => by rw [← hk _ hi t ht, hrow]; simp_lists) h) fun s hs => ?_
    have := abs_le.1 (kr_le h i.val)
    step as ⟨w, hw⟩
    step as ⟨b, hb⟩
    exact ⟨w, by rw [hw, ← hs], by rw [hb]⟩
  · intro it it' y e
    simp [admit.kernel_loop0.body, e]
  · refine index_loop _ (fun k (r : Array I64 256#usize) => 1 ≤ k ∧ ∀ j < 256, j ≤ 128 ∨ 256 - k < j → (r.val[j]!).val = kr γ j) _ _ _ _
      (by simp) ?_ ?_ ?_
    · refine ⟨by simp, fun j hj c => ?_⟩
      rcases Nat.lt_or_ge j 128 with d | d
      · exact h1.1 j (by simp) d
      · have : j = 128 := by simp at c; omega
        subst this
        rw [h1.2 128 (.inr (by simp)), kr_half, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate,
          if_pos (by simp)]
        rfl
    · rintro i it it' y hi e ⟨h0, hy⟩
      have hi : i.val < 128 := hi
      simp only [admit.kernel_loop1.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      have eu : u.val = kr γ i.val := by rw [← hy _ (by omega) (.inl hi.le), hu]; simp_lists
      have := abs_le.1 (kr_le h i.val)
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨b, hb⟩
      refine ⟨_, rfl, by omega, fun j hj c => ?_⟩
      rw [hb]
      by_cases d : j = i1.val
      · subst d; rw [show kr γ i1.val = i2.val by rw [e1, e2, eu]; exact kr_mirror γ (by omega)]; simp_lists
      · rw [← hy j hj (by omega)]; simp_lists
    · rintro it it' y e ⟨-, hy⟩
      simp only [admit.kernel_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, fun j hj => hy j hj (by simp; omega)⟩
end Adm
end Refine.RimeEarned
