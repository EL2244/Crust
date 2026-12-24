import Rime.Proof.Lemmas.Sampler.CloseCore

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

theorem sum_fiber {Ω : Type*} [Fintype Ω] (f : Ω → ℤ) [∀ y, DecidablePred fun ω => f ω = y] :
    ∑ y ∈ Finset.univ.image f, ((Finset.univ.filter fun ω => f ω = y).card) = Fintype.card Ω := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image f]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr

theorem fiber_zero {Ω : Type*} [Fintype Ω] (f : Ω → ℤ) (y : ℤ) [DecidablePred fun ω => f ω = y]
    (hy : y ∉ Finset.univ.image f) : (Finset.univ.filter fun ω => f ω = y).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ h
  exact hy (Finset.mem_image.2 ⟨ω, Finset.mem_univ _, h⟩)

theorem PV_fin (B : Blk) : ∃ W : Finset ℤ, (∀ y ∉ W, PV B y = 0) ∧ ∑ y ∈ W, PV B y = 1 := by
  refine ⟨Finset.univ.image fun ω : Fin 256 × Bool × Fin (2 ^ 96) × (Fin B.m.sum → Bool) =>
    val1 B ω.1 ω.2.1 ω.2.2.1 (extB ω.2.2.2), fun y hy => ?_, ?_⟩
  · unfold PV valCount
    rw [fiber_zero _ y hy, Nat.cast_zero, zero_div]
  · unfold PV valCount
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_fiber, div_eq_one_iff_eq (by positivity)]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
    push_cast
    rw [pow_add]
    norm_num
    ring

theorem DV_pos {num den : ℕ}
    (hs : Summable fun z : ℤ => Real.exp (-(z : ℝ) ^ 2 / (2 * ((num : ℝ) / den)))) (y : ℤ) : 0 < DV num den y := by
  unfold DV
  exact div_pos (Real.exp_pos _) (hs.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _))

theorem sa_order (N N' : ℕ) (hN : N' ≤ N) (P D : ℤ → ℝ) (W : Finset ℤ) (hD : ∀ y, 0 < D y) (hP0 : ∀ y, 0 ≤ P y)
    (hPW : ∀ y ∉ W, P y = 0) (hPs : ∑ y ∈ W, P y = 1) (eps : ℝ)
    (h : Sa ((N + 2 : ℕ) : ℝ) P D ≤ ENNReal.ofReal (Real.exp ((((N + 2 : ℕ) : ℝ) - 1) * eps))) :
    Sa ((N' + 2 : ℕ) : ℝ) P D ≤ ENNReal.ofReal (Real.exp ((((N' + 2 : ℕ) : ℝ) - 1) * eps)) := by
  rw [Close.sa_eq_sum N W P D hD hP0 hPW, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h
  rw [Close.sa_eq_sum N' W P D hD hP0 hPW]
  apply ENNReal.ofReal_le_ofReal
  have e : ∀ (K : ℕ) (y : ℤ), D y * (P y / D y) ^ (K + 2) = P y * (P y / D y) ^ (K + 1) := by
    intro K y
    have := (hD y).ne'
    rw [pow_succ (P y / D y) (K + 1)]; field_simp
  simp only [e] at h ⊢
  set p : ℝ := ((N : ℝ) + 1) / ((N' : ℝ) + 1) with hp
  have hN1 : (0 : ℝ) < (N' : ℝ) + 1 := by positivity
  have hp1 : 1 ≤ p := by
    rw [hp, le_div_iff₀ hN1]
    have : (N' : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hr : ∀ y, 0 ≤ P y / D y := fun y => div_nonneg (hP0 y) (hD y).le
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow W P (fun y => (P y / D y) ^ (N' + 1))
    (fun y _ => hP0 y) hPs (fun y _ => pow_nonneg (hr y) _) hp1
  have e2 : ∀ y, ((P y / D y) ^ (N' + 1)) ^ p = (P y / D y) ^ (N + 1) := by
    intro y
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hr y), ← Real.rpow_natCast]
    congr 1
    rw [hp]; push_cast; field_simp
  simp only [e2] at hJ
  have h3 : Real.exp ((((N + 2 : ℕ) : ℝ) - 1) * eps) = Real.exp ((((N' + 2 : ℕ) : ℝ) - 1) * eps) ^ p := by
    rw [← Real.exp_mul]
    congr 1
    rw [hp]; push_cast; field_simp; ring
  rw [h3] at h
  exact (Real.rpow_le_rpow_iff (Finset.sum_nonneg fun y _ => mul_nonneg (hP0 y) (pow_nonneg (hr y) _))
    (Real.exp_pos _).le (by linarith)).1 (hJ.trans h)

theorem sampClose_order {num den a a' : ℕ} {eps del : ℝ} (hD : ∀ y, 0 < DV num den y) (h2 : 2 ≤ a')
    (ha : a' ≤ a) (h : SampClose num den a eps del) : SampClose num den a' eps del := by
  obtain ⟨W, hW, hs⟩ := PV_fin (blk num den)
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (h2.trans ha)
  exact ⟨sa_order N N' (by omega) _ _ W hD (fun y => div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) hW hs eps h.1, h.2⟩

end Rime.Lemmas.Sampler.S
