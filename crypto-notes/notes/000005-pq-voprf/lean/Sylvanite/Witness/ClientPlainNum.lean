import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Witness.ClientPlainTail
import Sylvanite.Proof.Math.Privacy.Final
/-! In P192T the secrets of an attempt are typical except with probability 1/256. -/
open ENNReal
namespace Sylvanite.Witness
open Params Privacy Live Sample Suites

theorem typically_of {P : Params} {C : Sylvanite.Consts P} {pc : Privacy.Consts} (hM : Matches C pc)
    (N : Proofs P C.hashes) {a b l : ℕ} (hb : 0 < b) (hl : ∑ k, |Neg.coeff P.t k| = l)
    (n1 : 16 * 4 ^ pc.κ ≤ 2143 * pc.Wβ) (n2 : 1 ≤ pc.Ww)
    (n3 : (P.G * (P.m * P.N) : ℕ) * (4 * expUp (-(a ^ 2 / (2 * (342 * pc.Ww))))) +
      (P.G * ((P.e + 1) * P.m * P.N) : ℕ) * (4 * expUp (-((b - 1 / 2) ^ 2 / (2 * (3411 / 10 * pc.Wβ / 4 ^ pc.κ)))))
      ≤ (1 / 260 : ℚ)) (n4 : encUnits C ≤ 2 ^ 100) : Typically (C.suite N) a (l * b) (1 / 256) := by
  have hW := hM.widths
  obtain ⟨q1, q2, q3, -, -⟩ := hW.pos
  have k0 : (0 : ℝ) < 4 ^ pc.κ := by positivity
  have w0 : (0 : ℝ) ≤ pc.Wβ := by positivity
  have hπ := Real.pi_gt_d6
  replace n1 : (16 : ℝ) * 4 ^ pc.κ ≤ 2143 * pc.Wβ := by exact_mod_cast n1
  replace n2 : (1 : ℝ) ≤ pc.Ww := by exact_mod_cast n2
  have := typically (S := C.suite N) (Sylvanite.Consts.samplers N hM.blind) (P.ctr_support _)
    (le_of_sq_le_sq (le_of_mul_le_mul_left (by linarith [hW.β]) k0) q1.le)
    (le_of_sq_le_sq (by linarith [hW.w]) q3.le) (vβ := 3411 / 10 * pc.Wβ / 4 ^ pc.κ) (vw := 342 * pc.Ww)
    (by push_cast
        rw [div_le_div_iff₀ (by positivity) k0]
        nlinarith [hW.β_le])
    (by push_cast
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hW.w_le]) (a := a) hb hl
  refine fun h xs => (this h xs).trans ?_
  have cw : Fintype.card (Idx P (Fin P.m)) = P.G * (P.m * P.N) := by simp
  have cβ : Fintype.card (Idx P P.Col) = P.G * ((P.e + 1) * P.m * P.N) := by simp
  erw [cw, cβ]
  rw [add_add_add_comm]
  have pos : ∀ x : ℚ, x ≤ 0 → (0 : ℝ) ≤ (4 * expUp x : ℚ) := fun x hx => by
    have := (Real.exp_pos _).le.trans (exp_le_expUp hx); push_cast; positivity
  refine (add_le_add (b := ENNReal.ofReal (1 / 260)) (d := ENNReal.ofReal (1 / 2 ^ 16)) ?_ ?_).trans ?_
  · rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (pos _ (neg_nonpos.2 (by positivity))))
      (mul_nonneg (Nat.cast_nonneg _) (pos _ (neg_nonpos.2 (by positivity))))]
    exact ENNReal.ofReal_le_ofReal (by have := (Rat.cast_le (K := ℝ)).2 n3; push_cast at this ⊢; exact this)
  · rw [← ENNReal.add_div, ← Nat.cast_mul, ← Nat.cast_add, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.div_le_iff (by simp) (by simp)]
    calc _ ≤ ((2 ^ 100 : ℕ) : ℝ≥0∞) := Nat.cast_le.2 (le_trans (by rw [encUnits]; omega) n4)
      _ = _ := by
        rw [show (2 : ℝ≥0∞) ^ 116 = 2 ^ 16 * 2 ^ 100 by norm_num, ← mul_assoc, ENNReal.ofReal_one,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.div_mul_cancel (by simp) (by simp)]
        norm_num
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    refine (ENNReal.ofReal_le_ofReal (show _ ≤ (1 / 256 : ℝ) by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

set_option maxRecDepth 8000 in
theorem P192T_typically : Typically suite_P192T num(typW_P192T) (num(t256L1) * num(typB_P192T)) (1 / 256) :=
  typically_of matches_P192T _ (by decide) P192T_t_l1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end Sylvanite.Witness
