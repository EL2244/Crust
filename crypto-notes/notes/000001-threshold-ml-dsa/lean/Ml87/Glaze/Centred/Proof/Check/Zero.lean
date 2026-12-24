import Ml87.Glaze.Centred.Proof.Check.Bounds
-- A copy of `Glaze.Centred.Proof.Check.Zero` at the constants of ML-DSA-87.
/-! # The check passes the rest zero, and refuses long rests -/
noncomputable section
namespace Glaze.Game.Centred
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row
open Finset hiding image
variable {ρ : Row}

theorem checkShort : CheckShort := by
  intro ρ hρ x e
  rw [check_eq] at e
  split_ifs at e with c
  swap; · exact absurd e (by simp)
  have short (j k) : |polyOf x j k| < 2 ^ 21 := not_le.1 fun l => (long_room (inside hρ) l).not_ge c.1.1
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  · simpa [polyOf] using short (j.castLE (by norm_num)) k
  · simpa [polyOf] using short (j.natAdd 7) k

theorem waves_cancel {t : Fin 128} (h0 : t ≠ 0) : |∑ z, cosine t z| ≤ 2 ^ 12 := by
  have sum (θ : ℝ) (n : ℕ) : 2 * Real.sin θ * ∑ z ∈ range n, Real.cos (θ * (2 * z + 1)) = Real.sin (θ * (2 * n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ, show θ * (2 * (n + 1)) = θ * (2 * n + 1) + θ by ring,
        show θ * (2 * n) = θ * (2 * n + 1) - θ by ring, Real.sin_add, Real.sin_sub]
      ring
  have t0 : (0 : ℝ) < t.val := by exact_mod_cast Fin.pos_iff_ne_zero.2 h0
  have t1 : (t.val : ℝ) < 128 := by exact_mod_cast t.2
  have s := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * t.val / 256) (by positivity) (by nlinarith [Real.pi_pos])
  have z := sum (Real.pi * t.val / 256) 128
  rw [show Real.pi * t.val / 256 * (2 * (128 : ℕ)) = t.val * Real.pi by push_cast; ring, Real.sin_nat_mul_pi] at z
  have z := (mul_eq_zero.1 z).resolve_left (by positivity)
  have : |((∑ z, cosine t z : ℤ) : ℝ) - 2 ^ 48 * ∑ z ∈ range 128, Real.cos (Real.pi * t.val / 256 * (2 * z + 1))| ≤ 128 * 19 := by
    rw [Int.cast_sum, ← Fin.sum_univ_eq_sum_range (fun z => Real.cos (Real.pi * t.val / 256 * (2 * z + 1))), mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 19 fun z _ => ?_).trans (by simp))
    rw [div_mul_eq_mul_div]; exact cos_err t z
  rw [z, mul_zero, sub_zero] at this
  exact_mod_cast this.trans (by norm_num : (128 * 19 : ℝ) ≤ 2 ^ 12)
theorem wave_zero (z) : cosine 0 z = 2 ^ 48 := by
  rw [show cosine 0 z = (Spec.cossin (2 ^ 39 * (0 * (2 * z.val + 1) % 512))).1 from rfl, Nat.zero_mul]; decide +kernel

theorem zero_passes (h : In ρ) : (ρ.keyCheck 0).isSome := by
  have g0 : ρ.gamma 0 = 0 := funext fun t => by simp [gamma, show ∀ j, polyOf 0 j = 0 from fun j => funext fun k => by simp [polyOf], polyMul]
  obtain ⟨hb, hh, -, s0, s1⟩ := h.numbers
  have tg (z) : target ρ 0 z = ρ.fixedScale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 := by
    rw [target, show atRoot 0 z = 0 by simp [atRoot], Int.zero_ediv, zero_mul,
      show Int.sqrt (max ((0 + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64) = 2 ^ 54 by decide +kernel]
  have c0 : 0 ≤ ρ.fixedScale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 ∧ ρ.fixedScale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 ≤ 2 ^ 43 := by omega
  generalize ρ.fixedScale / 2 ^ 20 * 2 ^ 54 / 2 ^ 76 = c at tg c0
  have ct {t} (z : t ≠ 0) : clipped ρ 0 t = 0 := by
    have a := waves_cancel z
    have b : |c * ∑ z, cosine t z| ≤ 2 ^ 43 * 2 ^ 12 := by rw [abs_mul, abs_of_nonneg c0.1]; gcongr; exact c0.2
    simp only [clipped, tg, ← mul_sum, if_neg z]
    rw [abs_le] at b
    omega
  have cz : clipped ρ 0 0 = (128 * (c * 2 ^ 48) + 2 ^ 86) / 2 ^ 87 := by simp [clipped, tg, wave_zero]
  have ar (z) : atRoot (clipped ρ 0) z = 2 ^ 48 * clipped ρ 0 0 := by
    rw [atRoot, sum_eq_zero fun t ht => by rw [ct (mem_filter.1 ht).2, zero_mul], mul_zero, add_zero]
  have k0 : 0 ≤ ρ.kappa 0 0 ∧ ρ.kappa 0 0 ≤ 2051 := by
    simp only [kappa_eq, if_true, ar, tg, inf'_const, cz]; omega
  have kg : selfAdjoint (ρ.kappa 0) = Pi.single 0 (ρ.kappa 0 0) := funext fun i => by
    have z {t} (z : t ≠ 0) : ρ.kappa 0 t = 0 := by rw [kappa_eq, if_neg z, ct z]
    by_cases e : i = 0
    · subst e; rfl
    · have e' : i.val ≠ 0 := fun e' => e (Fin.ext e')
      rw [Pi.single_eq_of_ne e, selfAdjoint]
      split_ifs
      exacts [z fun h => e' (congrArg Fin.val h), rfl, neg_eq_zero.2 (z fun h => by have : 256 - i.val = 0 := congrArg Fin.val h; omega)]
  rw [check_eq, g0, kg, if_pos]
  · rfl
  generalize ρ.kappa 0 0 = k at k0
  have kk : k ^ 2 ≤ 2051 ^ 2 := pow_le_pow_left₀ k0.1 k0.2 2
  have bb : (2 ^ 14) ^ 2 ≤ ρ.b ^ 2 := pow_le_pow_left₀ (by norm_num) hb 2
  have one (v : ℤ) : ∑ t : Fin 256, (Pi.single 0 v : Fin 256 → ℤ) t ^ 2 = v ^ 2 := by simp [Pi.single_apply]
  have two : polyMul (Pi.single 0 k) (Pi.single 0 k) = (Pi.single 0 (k ^ 2) : Fin 256 → ℤ) := funext fun t => by
    simp [polyMul, Pi.single_apply, sq]
  refine ⟨by simp only [K4, room]; norm_num; omega, by rw [abs_le]; omega, ?_⟩
  rw [K3, two, one, one, sub_self, mul_zero]
  exact ⟨by omega, sq_nonneg _⟩

theorem checkDecides : CheckDecides := fun ρ h => ⟨zero_passes (inside h), Option.not_isSome_iff_eq_none.1 fun e =>
  absurd ((checkShort ρ h _ e).1 0) (by norm_num)⟩

end Glaze.Game.Centred
