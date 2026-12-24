import MoulinCores.Proof.KeyValues
import MoulinCores.Proof.Sampled.Rows
import Moulin.Proof.Games.Eng.Join

/-! # Controls on chains and on the masks of key generation -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.Gauss Finset Classical Moulin.Sampler Shared.Games.Engine
open scoped ENNReal

theorem table_size {z : ℤ} (hz : z ∈ (draw 13.2 155 16).support) : |z| ≤ 155 := by
  rw [PMF.mem_support_iff, draw_apply] at hz
  obtain ⟨x, rfl⟩ : ∃ x, signed 13.2 155 16 x = z := by
    by_contra h
    exact hz (by simp [not_exists.1 h])
  have := size_le (s := 13.2) (K := 155) (n := 16) (x / 2)
  unfold signed
  split_ifs
  · rw [abs_neg, Nat.abs_cast]; exact_mod_cast this
  · rw [Nat.abs_cast]; exact_mod_cast this

/-- The chain with the weights 1 and 400 reaches 311 classes modulo 400. -/
theorem short_support {z : ℤ} (hz : z ∈ (wide (1, 400)).support) : ∃ x ∈ Icc (-155 : ℤ) 155, ∃ k : ℤ, x + 400 * k = z := by
  have e : wide (1, 400) = value (draw 13.2 155 16) ([1] ++ [400]) := rfl
  rw [e, value_snoc, value_one] at hz
  simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
  obtain ⟨v, hv, x, -, rfl⟩ := hz
  exact ⟨v, mem_Icc.2 (abs_le.1 (table_size hv)), x, by norm_num⟩

theorem class_le {s : ℝ} (hs : 1200 ≤ s) (x : ℤ) :
    mean (gauss s 0) (fun z => ind (∃ k : ℤ, x + 400 * k = z)) ≤ .ofReal (1.001 / 400) := by
  have inj : Function.Injective fun k : ℤ => x + 400 * k := fun a b h => by simp only at h; omega
  have e : mean (gauss s 0) (fun z => ind (∃ k : ℤ, x + 400 * k = z)) = ∑' k : ℤ, gauss s 0 (x + 400 * k) := by
    rw [mean, ← inj.tsum_eq (f := fun z => gauss s 0 z * ind (∃ k : ℤ, x + 400 * k = z)) fun z hz => by
      by_contra h
      exact hz (by simp only [ind_neg (show ¬ ∃ k : ℤ, x + 400 * k = z from h), mul_zero])]
    exact tsum_congr fun k => by rw [ind_pos ⟨k, rfl⟩, mul_one]
  have top : ∑' k : ℤ, gauss s 0 (x + 400 * k) ≠ ⊤ := e ▸ mean_ind_ne_top _ _
  have h := class_near (s := s) (by linarith) 0 (m := 400) (by norm_num) x
  simp only [Nat.cast_ofNat] at h
  have d1 := (delta_antitone (a := 3) (s := s / 400) (by norm_num) (by rw [le_div_iff₀ (by norm_num)]; linarith)).trans delta_three
  have d2 := (delta_antitone (a := 3) (s := s) (by norm_num) (by linarith)).trans delta_three
  have small : (1 / 2 ^ 255 : ℝ) ≤ 1 / 10000 := by norm_num
  have h' : (Gauss.delta (s / 400) + Gauss.delta s) / (1 - Gauss.delta s) ≤ 0.001 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [e, ← ENNReal.ofReal_toReal top]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by norm_num)]
  linarith [(abs_le.1 (h.trans h')).2]

/-- **Control.** A chain whose last weight is too large is not within the factor 1.2 of the discrete Gaussian of its nominal width. -/
theorem long_step_fails : ¬ RatioLe (.ofReal 1.2) (wide (1, 400)) (gauss (width (1, 400)) 0) := by
  intro h
  have hs : 1200 ≤ width (1, 400) := by
    have : ChainRows.squares 1 400 = 160001 := by decide +kernel
    rw [ChainRows.width_eq, this]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have one : 1 ≤ mean (wide (1, 400)) fun z => ind (∃ x ∈ Icc (-155 : ℤ) 155, ∃ k : ℤ, x + 400 * k = z) :=
    le_mean _ fun z hz => (ind_pos (short_support hz)).ge
  have two := (mean_ind_exists_le (Icc (-155 : ℤ) 155) (gauss (width (1, 400)) 0) fun x z => ∃ k : ℤ, x + 400 * k = z).trans
    (sum_le_card_nsmul _ _ _ fun x _ => class_le hs x)
  have := one.trans ((h.mean_le _).trans (mul_le_mul_right two _))
  rw [show #(Icc (-155 : ℤ) 155) = 311 by simp, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_le_ofReal] at this
  norm_num at this

/-- **Control.** With pieces of 27 bits the sum can wrap among 25 holders with 12 corrupt. -/
theorem wide_pieces_wrap : ¬ ∀ (n : ℕ) (r : Fin n → ℕ) (s : ℤ), n ≤ Nat.choose 25 12 → (∀ U, r U < 2 ^ 27) → |s| ≤ 4 →
    unwrapped (s + ∑ U, r U) - ∑ U, r U = s := by
  intro h
  have c : Nat.choose 25 12 = 5200300 := by decide +kernel
  have e := h 5200300 (fun _ => 2 ^ 27 - 1) 0 c.ge (fun _ => by norm_num) (by norm_num)
  unfold unwrapped at e
  generalize hv : ZMod.val _ = v at e
  have lt : v < prime := hv ▸ ZMod.val_lt _
  have p : prime = 362484545617921 := by norm_num
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e
  omega

/-- **Control.** A mask on `[0, 2^48)` shows a value at a ratio of masses above 1.28. -/
theorem short_mask_fails (Y : Fp) : ¬ RatioLe (.ofReal 1.28) (KeyValues.masked (2 ^ 48) Y) (unif Fp) := by
  intro h
  have := h (Y + ((0 : Fin (2 ^ 48)).val : ℕ))
  rw [KeyValues.masked_apply (by norm_num), KeyValues.unif_Fp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this

end MoulinCores.Witness
