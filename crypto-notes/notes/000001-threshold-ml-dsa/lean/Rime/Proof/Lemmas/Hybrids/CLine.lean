import Rime.Proof.Lemmas.Hybrids.CCap
import Rime.Proof.Lemmas.Hybrids.CLMain

open Finset Matrix

set_option maxRecDepth 8000

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball)

lemma line_sum_abs_rmul (x y : Fin 256 → ℝ) : ∑ m, |rmul x y m| ≤ (∑ i, |x i|) * ∑ j, |y j| := by
  have h1 : ∀ m, |rmul x y m| ≤ ∑ j, |x (m - j)| * |y j| := by
    intro m
    unfold rmul
    simp only [Matrix.mulVec, dotProduct, nega]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    split_ifs <;> simp [abs_mul]
  calc ∑ m, |rmul x y m| ≤ ∑ m, ∑ j, |x (m - j)| * |y j| := Finset.sum_le_sum fun m _ => h1 m
    _ = ∑ j, (∑ m, |x (m - j)|) * |y j| := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ j, (∑ i, |x i|) * |y j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight j) _ _ fun _ => rfl
    _ = _ := by rw [Finset.mul_sum]

lemma line_sum_abs_conj (x : Fin 256 → ℝ) : ∑ j, |conj x j| = ∑ j, |x j| := by
  have : ∀ j, |conj x j| = |x (-j)| := by
    intro j; unfold conj; split_ifs with h
    · subst h; simp
    · simp [abs_neg]
  simp only [this]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl

lemma line_sum_abs_ball {c : Fin 256 → ℤ} (hc : c ∈ ball 49) : ∑ i, |cR c i| = 49 := by
  have h := sum_sq_ball hc
  have e : ∀ i, |cR c i| = cR c i ^ 2 := by
    intro i
    have := (SampleInBall.mem_ball.1 hc).1 i
    unfold cR; rcases this with h | h | h <;> simp [h]
  simp only [e]; exact h

lemma line_Q_sub (a b x : Fin 256 → ℝ) : Q a x - Q b x = ∑ m, rmul x (conj x) m * (a m - b m) := by
  rw [corr_all, corr_all, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

set_option maxHeartbeats 1000000 in
theorem passes_line_of (hL : LogMgfSound) : PassesLine := by
  intro p g frac h8 hinv hcut hlam hp
  set unit : Array ℤ := Array.ofFn (n := 128) fun j => shr (g.getD j 0 * p.invNominal) (frac - 8)
  set U : ℕ → ℤ := fun j => unit.getD j 0 with hU
  set u : ℕ → ℝ := fun j => (g.getD j 0 : ℝ) * p.invNominal / 2 ^ (frac + 32) with hu
  have hUj : ∀ j < 128, U j = shr (g.getD j 0 * p.invNominal) (frac - 8) := by
    intro j hj; simp only [hU, unit]; rw [capGetD_ofFn _ hj]
  have hpow : (2 : ℝ) ^ (frac + 32) = 2 ^ (frac - 8) * 2 ^ 40 := by
    rw [← pow_add]; congr 1; omega
  have hclose : ∀ j < 128, (U j : ℝ) ≤ u j * 2 ^ 40 ∧ u j * 2 ^ 40 < U j + 1 := by
    intro j hj
    have := floor_shr (g.getD j 0 * p.invNominal) (frac - 8)
    rw [← hUj j hj] at this
    have e : u j * 2 ^ 40 = ((g.getD j 0 * p.invNominal : ℤ) : ℝ) / 2 ^ (frac - 8) := by
      simp only [hu, hpow]; push_cast; field_simp
    rw [e]; exact this
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hp
  obtain ⟨⟨⟨l, hl, hfl, hle⟩, -⟩, -⟩ := hp
  refine ⟨l, hl, ?_⟩
  set mean := shr (49 * U 0) 10 + 1 with hmeanDef
  set A : Array ℤ := Array.ofFn (n := 128) fun j => shr (l.1 * unit.getD j 0) 10 with hA
  set b := (logMgf p.cut A).1 with hb
  have hrec := hL p.cut A b hcut (by rw [hb]; exact Prod.ext rfl (by simpa using hfl))
  obtain ⟨hl0, hl1⟩ := hlam l hl
  have hl0' : (0 : ℝ) ≤ l.1 := by exact_mod_cast hl0
  have hl1' : (l.1 : ℝ) ≤ 64 := by exact_mod_cast hl1
  have hAj : ∀ j < 128, ((A.getD j 0 : ℤ) : ℝ) ≤ l.1 * U j / 2 ^ 10 ∧ (l.1 * U j : ℝ) / 2 ^ 10 < A.getD j 0 + 1 := by
    intro j hj
    have e : A.getD j 0 = shr (l.1 * U j) 10 := by simp only [hA]; rw [capGetD_ofFn _ hj]
    rw [e]
    have := floor_shr (l.1 * U j) 10
    push_cast at this; exact this
  clear_value A unit
  have hD : ∀ m : Fin 256, m ≠ 0 → |l.1 * unitR p g frac m - toR (2 ^ 30) A m| ≤ 17 / 16 / 2 ^ 30 := by
    intro m hm
    have key : ∀ j, 1 ≤ j → j ≤ 127 → |l.1 * u j - (A.getD j 0 : ℝ) / 2 ^ 30| ≤ 17 / 16 / 2 ^ 30 := by
      intro j h1 h2
      obtain ⟨a1, a2⟩ := hAj j (by omega)
      obtain ⟨c1, c2⟩ := hclose j (by omega)
      have hp30 : (0 : ℝ) < 2 ^ 30 := by positivity
      have lo : (A.getD j 0 : ℝ) / 2 ^ 30 ≤ l.1 * u j := by
        rw [div_le_iff₀ hp30]
        have t : (l.1 : ℝ) * U j ≤ l.1 * (u j * 2 ^ 40) := mul_le_mul_of_nonneg_left c1 hl0'
        rw [le_div_iff₀ (by positivity)] at a1
        nlinarith
      have hi : (l.1 : ℝ) * u j ≤ (A.getD j 0 : ℝ) / 2 ^ 30 + 17 / 16 / 2 ^ 30 := by
        have t : (l.1 : ℝ) * (u j * 2 ^ 40) ≤ l.1 * (U j + 1) := mul_le_mul_of_nonneg_left c2.le hl0'
        rw [div_lt_iff₀ (by positivity)] at a2
        have t2 : (l.1 : ℝ) * (u j * 2 ^ 40) < ((A.getD j 0 : ℝ) + 1) * 2 ^ 10 + 64 := by nlinarith
        rw [← add_div, le_div_iff₀ hp30]
        nlinarith
      rw [abs_le]; constructor <;> linarith
    have hm0 : m.1 ≠ 0 := fun h => hm (Fin.ext h)
    by_cases h1 : m.1 ≤ 127
    · have h1' : 1 ≤ m.1 := by omega
      have eu : unitR p g frac m = u m.1 := by simp only [unitR, hm0, h1, if_false, if_true, hu]
      have eA : toR (2 ^ 30) A m = (A.getD m.1 0 : ℝ) / 2 ^ 30 := by
        simp only [toR, show (1 ≤ m.1 ∧ m.1 ≤ 127) from ⟨h1', h1⟩, and_self, if_true]
      rw [eu, eA]; exact key m.1 h1' h1
    · by_cases h2 : 129 ≤ m.1
      · have eu : unitR p g frac m = -u (256 - m.1) := by simp only [unitR, hm0, h1, h2, if_false, if_true, hu]
        have eA : toR (2 ^ 30) A m = -(A.getD (256 - m.1) 0 : ℝ) / 2 ^ 30 := by
          simp only [toR, show ¬(1 ≤ m.1 ∧ m.1 ≤ 127) by omega, h2, if_false, if_true]
        rw [eu, eA]
        have := key (256 - m.1) (by omega) (by omega)
        rw [show (l.1 : ℝ) * -u (256 - m.1) - -(A.getD (256 - m.1) 0 : ℝ) / 2 ^ 30 =
          -(l.1 * u (256 - m.1) - (A.getD (256 - m.1) 0 : ℝ) / 2 ^ 30) by ring, abs_neg]
        exact this
      · have eu : unitR p g frac m = 0 := by simp only [unitR, hm0, h1, h2, if_false]
        have eA : toR (2 ^ 30) A m = 0 := by
          simp only [toR, show ¬(1 ≤ m.1 ∧ m.1 ≤ 127) by omega, h2, if_false]
        rw [eu, eA]; norm_num
  have hpt : ∀ c ∈ ball 49, (l.1 : ℝ) * Q (unitR p g frac) (cR c) ≤
      Q (toR (2 ^ 30) A) (cR c) + l.1 * (mean / 2 ^ 30 + 49 / 2 ^ 40) + 2401 * (17 / 16 / 2 ^ 30) := by
    intro c hc
    have hQl : (l.1 : ℝ) * Q (unitR p g frac) (cR c) = Q (fun m => l.1 * unitR p g frac m) (cR c) := by
      rw [corr_all, corr_all, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [hQl]
    have e := line_Q_sub (fun m => l.1 * unitR p g frac m) (toR (2 ^ 30) A) (cR c)
    have hsplit : ∑ m, rmul (cR c) (conj (cR c)) m * ((l.1 : ℝ) * unitR p g frac m - toR (2 ^ 30) A m) =
        rmul (cR c) (conj (cR c)) 0 * (l.1 * unitR p g frac 0 - toR (2 ^ 30) A 0) +
        ∑ m ∈ univ.erase 0, rmul (cR c) (conj (cR c)) m * (l.1 * unitR p g frac m - toR (2 ^ 30) A m) :=
      (Finset.add_sum_erase _ _ (mem_univ 0)).symm
    have h0 : rmul (cR c) (conj (cR c)) 0 = 49 := by rw [rho0, sum_sq_ball hc]; norm_num
    have ht0 : toR (2 ^ 30) A 0 = 0 := by simp [toR]
    have hu0 : unitR p g frac 0 = u 0 := by simp [unitR, hu]
    have hmean : 49 * u 0 ≤ mean / 2 ^ 30 + 49 / 2 ^ 40 := by
      have h0 := (hclose 0 (by norm_num)).2
      have := floor_shr (49 * U 0) 10
      have hm : ((mean : ℤ) : ℝ) = (shr (49 * U 0) 10 : ℝ) + 1 := by rw [hmeanDef]; push_cast; ring
      push_cast at this
      have h1 : 49 * (U 0 : ℝ) / 2 ^ 10 < mean := by rw [hm]; exact this.2
      have h40 : (2 : ℝ) ^ 40 = 2 ^ 10 * 2 ^ 30 := by norm_num
      rw [h40] at h0 ⊢
      rw [div_lt_iff₀ (by positivity)] at h1
      rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    have hrest : ∑ m ∈ univ.erase 0, rmul (cR c) (conj (cR c)) m * ((l.1 : ℝ) * unitR p g frac m - toR (2 ^ 30) A m)
        ≤ 2401 * (17 / 16 / 2 ^ 30) := by
      have hs : ∑ m ∈ univ.erase 0, |rmul (cR c) (conj (cR c)) m| ≤ 2401 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
        refine (line_sum_abs_rmul _ _).trans ?_
        rw [line_sum_abs_conj, line_sum_abs_ball hc]; norm_num
      calc _ ≤ ∑ m ∈ univ.erase 0, |rmul (cR c) (conj (cR c)) m| * (17 / 16 / 2 ^ 30) := by
            refine Finset.sum_le_sum fun m hm => ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hD m (mem_erase.1 hm).1) (abs_nonneg _)
        _ = (∑ m ∈ univ.erase 0, |rmul (cR c) (conj (cR c)) m|) * (17 / 16 / 2 ^ 30) := by
            rw [Finset.sum_mul]
        _ ≤ _ := by gcongr
    have hdiff : Q (fun m => l.1 * unitR p g frac m) (cR c) - Q (toR (2 ^ 30) A) (cR c) =
        49 * (l.1 * u 0) + ∑ m ∈ univ.erase 0, rmul (cR c) (conj (cR c)) m *
          ((l.1 : ℝ) * unitR p g frac m - toR (2 ^ 30) A m) := by
      rw [e, hsplit, h0, ht0, hu0]; ring
    have t := mul_le_mul_of_nonneg_left hmean hl0'
    have t2 : 49 * ((l.1 : ℝ) * u 0) ≤ l.1 * (mean / 2 ^ 30 + 49 / 2 ^ 40) := by linarith [t]
    have t3 := add_le_add t2 hrest
    rw [sub_eq_iff_eq_add'] at hdiff
    rw [hdiff]
    linarith [t3]
  have hmono : avgB 49 (fun c => Real.exp (l.1 * Q (unitR p g frac) (cR c))) ≤
      avgB 49 (fun c => Real.exp (l.1 * (mean / 2 ^ 30 + 49 / 2 ^ 40) + 2401 * (17 / 16 / 2 ^ 30)) *
        Real.exp (Q (toR (2 ^ 30) A) (cR c))) := by
    refine avgB_mono fun c hc => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hpt c hc])
  rw [avgB_const_mul] at hmono
  refine hmono.trans ?_
  calc Real.exp (l.1 * (mean / 2 ^ 30 + 49 / 2 ^ 40) + 2401 * (17 / 16 / 2 ^ 30)) *
        avgB 49 (fun c => Real.exp (Q (toR (2 ^ 30) A) (cR c)))
      ≤ Real.exp (l.1 * (mean / 2 ^ 30 + 49 / 2 ^ 40) + 2401 * (17 / 16 / 2 ^ 30)) *
        Real.exp ((b + 38024) / 2 ^ 30) := by gcongr
    _ = Real.exp (l.1 * (mean / 2 ^ 30 + 49 / 2 ^ 40) + 2401 * (17 / 16 / 2 ^ 30) + (b + 38024) / 2 ^ 30) := by
        rw [← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have hle' : (l.2 : ℝ) + l.1 * mean + b ≤ 0 := by exact_mod_cast hle
        have h49 : (l.1 : ℝ) * (49 / 2 ^ 40) ≤ 64 * (49 / 2 ^ 40) := by nlinarith
        have e1 : (l.1 : ℝ) * (mean / 2 ^ 30 + 49 / 2 ^ 40) = (l.1 * mean) / 2 ^ 30 + l.1 * (49 / 2 ^ 40) := by ring
        rw [e1]
        have e2 : ((b : ℝ) + 38024) / 2 ^ 30 = b / 2 ^ 30 + 38024 / 2 ^ 30 := by ring
        rw [e2]
        have e3 : (l.2 : ℝ) / 2 ^ 30 + (l.1 * mean) / 2 ^ 30 + b / 2 ^ 30 ≤ 0 := by
          have := div_le_div_of_nonneg_right hle' (show (0 : ℝ) ≤ 2 ^ 30 by positivity)
          rw [zero_div] at this; linarith [show ((l.2 : ℝ) + l.1 * mean + b) / 2 ^ 30 =
            (l.2 : ℝ) / 2 ^ 30 + (l.1 * mean) / 2 ^ 30 + b / 2 ^ 30 by ring]
        norm_num at h49 ⊢
        linarith

theorem passes_line : PassesLine := passes_line_of logMgf_sound

end Rime.Lemmas.Hybrids.C
