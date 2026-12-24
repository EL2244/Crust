import Moulin.Proof.Renyi.AdStepGen
import Moulin.Proof.Renyi.AdStepNumH

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Moulin.Proof.Renyi.Ad.StepP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
  {Y : Layout ι J}

lemma margin {a b : ℝ} (h0 : b ≤ a + 1 / 2000) : 989 / 1000 * Real.exp b ≤ 99 / 100 * Real.exp a := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 2000) (by norm_num [abs_le])
  have h1 : Real.exp (1 / 2000) ≤ 10006 / 10000 := by
    have := (abs_le.1 h).2
    norm_num at this ⊢; linarith
  have h2 : Real.exp b ≤ Real.exp a * (10006 / 10000) := by
    refine (Real.exp_le_exp.2 h0).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  nlinarith [Real.exp_pos a]

theorem stepMoulinTracked' {ρ bb Smax cap ρ0 : ℝ} {A : Acts Y V} (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = 160 / 161)
    (hbb : 0 < bb) (hb : 30 * bb ^ 2 * (161 / 160) ≤ 297 / 2500)
    (h9 : 8999995 / 1000000 * bb ≤ Smax) (hcap : 167996 / 10000 * bb ≤ cap) (hρ0 : 0 ≤ ρ0)
    (hρ0' : ρ0 ≤ 1 / 2 ^ 40) (hG : Gate ρ bb Smax cap (369 / 500) (989 / 1000) ρ0 A) :
    StepOK ρ Smax cap (369 / 500) ρ0 A cH := by
  have hC : NumH.C bb := ⟨hbb, hb⟩
  have hρ1 : ρ < 1 := by nlinarith
  obtain ⟨g1, g2, -, -, g5⟩ := NumH.geo hC
  have hle := hC.le
  have g3 : (16716 / 1000 : ℝ) ^ 2 * (161 / 160) ≤ (167996 / 10000 - bb / 2) ^ 2 := by
    have h3 : (1676823 / 100000 : ℝ) ≤ 167996 / 10000 - bb / 2 := by linarith
    have h4 := pow_le_pow_left₀ (by norm_num) h3 2
    nlinarith
  have hGx : ∀ x : ℝ, 0 < x → x ≤ 369 / 500 → x * Real.exp (8999995 / 1000000 * bb) ≤ 989 / 1000 →
      NumH.G x bb := fun x h0 h1 h2 => by
    refine ⟨h0, h1, ?_⟩
    have m := margin (a := 8999995 / 1000000 * bb) (b := 9 * bb) (by linarith)
    have p := Real.exp_pos (9 * bb)
    have p' := Real.exp_pos (8999995 / 1000000 * bb)
    nlinarith [mul_le_mul_of_nonneg_left m h0.le]
  have c1 : 369 / 500 * Epsi (8972 / 1000) (6293 / 100000) + 2 * ρ0 * (989 / 1000) *
      Real.exp (-(9 / 2 * (8999995 / 1000000)) + (9 / 2) ^ 2 / 2) ≤ 33 / 50 / 2 ^ 69 := by
    have m := margin (a := -(9 / 2 * 9) + (9 / 2) ^ 2 / 2)
      (b := -(9 / 2 * (8999995 / 1000000)) + (9 / 2) ^ 2 / 2) (by norm_num)
    have := NumH.m1c_num ρ0 hρ0 hρ0'
    nlinarith [mul_le_mul_of_nonneg_left m (by linarith : 0 ≤ 2 * ρ0)]
  have c2 : (1 + 1 / 2 ^ 30) * ((369 / 500) ^ 2 * EpsiSq (8972 / 1000) (6293 / 100000)) +
      (1 + 1 / (1 / 2 ^ 30)) * (2 * ρ0 * (989 / 1000) * Real.exp (-(9 / 2 * (8999995 / 1000000)) +
        (9 / 2) ^ 2 / 2 + (9 / 2) ^ 2 * (161 / 160) / 2)) ^ 2 ≤ (1 / 2 ^ 37) ^ 2 := by
    have m := margin (a := -(9 / 2 * 9) + (9 / 2) ^ 2 / 2 + (9 / 2) ^ 2 * (161 / 160) / 2)
      (b := -(9 / 2 * (8999995 / 1000000)) + (9 / 2) ^ 2 / 2 + (9 / 2) ^ 2 * (161 / 160) / 2)
      (by norm_num)
    have m2 : 2 * ρ0 * (989 / 1000) * Real.exp (-(9 / 2 * (8999995 / 1000000)) +
        (9 / 2) ^ 2 / 2 + (9 / 2) ^ 2 * (161 / 160) / 2) ≤ 2 * ρ0 * (99 / 100) *
        Real.exp (-(9 / 2 * 9) + (9 / 2) ^ 2 / 2 + (9 / 2) ^ 2 * (161 / 160) / 2) := by
      rw [mul_assoc (2 * ρ0), mul_assoc (2 * ρ0)]
      exact mul_le_mul_of_nonneg_left m (by linarith)
    have m3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) m2 2)
      (by norm_num : (0 : ℝ) ≤ 1 + 2 ^ 30)
    have := NumH.m2c_num ρ0 hρ0 hρ0'
    rw [one_div_one_div]
    linarith
  have hk : ∀ E : ℝ, 0 ≤ E → (989 / 1000 : ℝ) ^ 2 / (1 - 989 / 1000) * E ≤
      (99 / 100) ^ 2 / (1 - 99 / 100) * E := fun E hE =>
    mul_le_mul_of_nonneg_right (by norm_num) hE
  have r1 : (7536 / 10000 : ℝ) / (1 - 7536 / 10000) + (8692 / 10000) ^ (40 + 1) / (1 - 8692 / 10000) +
      (989 / 1000) ^ 2 / (1 - 989 / 1000) * Real.exp (-(5 * (5 / 2)) + (5 / 2) ^ 2 / 2) ≤ 16 / 5 :=
    le_trans (add_le_add le_rfl (hk _ (Real.exp_pos _).le)) NumH.m1r_num
  have r2 : (77 / 100 : ℝ) / (1 - 77 / 100) + (8692 / 10000) ^ (40 + 1) / (1 - 8692 / 10000) +
      (989 / 1000) ^ 2 / (1 - 989 / 1000) *
        Real.exp (-(5 * (5 / 2)) + (5 / 2) ^ 2 * (1 + 161 / 160) / 2) ≤ 4 :=
    le_trans (add_le_add le_rfl (hk _ (Real.exp_pos _).le)) NumH.m2r_num
  exact stepOK_gen (κ := 8999995 / 1000000) (Aρ := 161 / 160) (τ0 := 8972 / 1000)
    (s1 := 6293 / 100000) (z0 := 16716 / 1000) (ccap := 167996 / 10000) (kc := 9 / 2) (k1 := 5)
    (kK := 5 / 2) (Γ := 922 / 10000) (q := 7536 / 10000) (q2 := 77 / 100) (r := 8692 / 10000)
    (e1 := 1 / 2 ^ 20) (e2 := 1 / 2 ^ 30) (N := 40) cH hρ hρ1 (by rw [hρ2]; norm_num) hbb
    (by norm_num) hG h9 hcap (by norm_num) (by norm_num) hρ0
    (fun x h0 h1 h2 => NumH.gam_b hC (hGx x h0 h1 h2))
    (fun x h0 h1 h2 => by
      have := NumH.q_b hC (hGx x h0 h1 h2)
      convert this using 4; norm_num)
    (fun x h0 h1 h2 => by
      have := NumH.q2_b hC (hGx x h0 h1 h2)
      convert this using 4; norm_num)
    (fun x h0 h1 h2 => NumH.r_b hC (hGx x h0 h1 h2))
    (by simpa [cH, mul_comm] using g1) (by norm_num [cH]) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [mul_comm] using g2) (by norm_num) (by simpa [cH] using NumH.gam_num)
    (by simpa [cH] using NumH.psi1_num) (by norm_num [cH]) (by simpa [cH] using NumH.mu1_num)
    (by simpa [cH] using NumH.om_num) (by norm_num [cH]) (by norm_num) g5 c1 c2
    (by norm_num [cH]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) r1 r2 (by norm_num) g3 (by linarith)
    (by simpa [cH] using NumH.m1t_num) (by simpa [cH] using NumH.m2t_num) (by norm_num [cH])

end Moulin.Proof.Renyi.Ad.StepP
