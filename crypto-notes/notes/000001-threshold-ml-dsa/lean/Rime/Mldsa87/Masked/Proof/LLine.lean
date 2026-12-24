import Rime.Mldsa87.Masked.Proof.LMgf
import Rime.Proof.Lemmas.Gaussian.RsdEnThm2
open Finset Matrix
namespace Rime.Mldsa87.MaskedForm.Line
open Rime.Lemmas.Hybrids.C Rime.Lemmas.Energy
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball mem_ball)
set_option maxRecDepth 8000

def start (lam inv : ℤ) (g : Array ℤ) : Array ℤ := Array.ofFn (n := 128) fun j => shr (lam * UZ inv g j) 10
variable {lam inv : ℤ} {g : Array ℤ}
theorem unit_close (inv : ℤ) (g : Array ℤ) (j : ℕ) : (UZ inv g j : ℝ) ≤ (g.getD j 0 : ℝ) * inv / 2 ^ 88 * 2 ^ 40 ∧
    (g.getD j 0 : ℝ) * inv / 2 ^ 88 * 2 ^ 40 < UZ inv g j + 1 := by
  have := floor_shr (g.getD j 0 * inv) 48
  have e : (g.getD j 0 : ℝ) * inv / 2 ^ 88 * 2 ^ 40 = ((g.getD j 0 * inv : ℤ) : ℝ) / 2 ^ 48 := by push_cast; field_simp
  rw [e]; exact this
theorem close_real {l u A U : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 64) (a : A ≤ l * U / 2 ^ 10 ∧ l * U / 2 ^ 10 < A + 1)
    (c : U ≤ u * 2 ^ 40 ∧ u * 2 ^ 40 < U + 1) : |l * u - A / 2 ^ 30| ≤ 17 / 16 / 2 ^ 30 := by
  have t1 := mul_le_mul_of_nonneg_left c.1 l0
  have t2 := mul_le_mul_of_nonneg_left c.2.le l0
  rw [← mul_assoc] at t1 t2; rw [mul_add, mul_one] at t2
  obtain ⟨a1, a2⟩ := a
  generalize l * u = y at *
  generalize l * U = z at *
  rw [abs_le]; constructor <;> linarith
theorem start_close (l0 : 0 ≤ lam) (l1 : lam ≤ 64) {j : ℕ} (hj : j < 128) :
    |lam * ((g.getD j 0 : ℝ) * inv / 2 ^ 88) - ((start lam inv g).getD j 0 : ℝ) / 2 ^ 30| ≤ 17 / 16 / 2 ^ 30 := by
  have e : (start lam inv g).getD j 0 = shr (lam * UZ inv g j) 10 := by rw [start, capGetD_ofFn _ hj]
  have a := floor_shr (lam * UZ inv g j) 10
  rw [Int.cast_mul] at a
  rw [e]
  exact close_real (by exact_mod_cast l0) (by exact_mod_cast l1) a (unit_close inv g j)
theorem ring_close (l0 : 0 ≤ lam) (l1 : lam ≤ 64) (m : Fin 256) (hm : m ≠ 0) :
    |lam * uR inv g m - toR (2 ^ 30) (start lam inv g) m| ≤ 17 / 16 / 2 ^ 30 := by
  have hm0 : m.1 ≠ 0 := fun h => hm (Fin.ext h)
  by_cases h1 : m.1 ≤ 127
  · simp only [uR, toR, hm0, h1, show 1 ≤ m.1 by omega, and_self, if_false, if_true]
    exact start_close l0 l1 (by omega)
  · by_cases h2 : 129 ≤ m.1
    · simp only [uR, toR, hm0, h1, h2, and_false, if_false, if_true]
      have := start_close (inv := inv) (g := g) l0 l1 (j := 256 - m.1) (by omega)
      rw [← abs_neg]
      exact (congrArg abs (by ring)).trans_le this
    · simp only [uR, toR, hm0, h1, h2, and_false, if_false]
      norm_num
theorem mean_ge (W : ℕ) (inv : ℤ) (g : Array ℤ) : W * uR inv g 0 ≤ meanZ W inv g / 2 ^ 30 + W / 2 ^ 40 := by
  have h0 := (unit_close inv g 0).2
  have h1 := (floor_shr (W * UZ inv g 0) 10).2
  have hm : ((meanZ W inv g : ℤ) : ℝ) = (shr (W * UZ inv g 0) 10 : ℝ) + 1 := by simp [meanZ]
  have hu : uR inv g 0 = (g.getD 0 0 : ℝ) * inv / 2 ^ 88 := by simp [uR]
  push_cast at h1
  rw [← hm, div_lt_iff₀ (by positivity)] at h1
  rw [hu]
  generalize (g.getD 0 0 : ℝ) * inv / 2 ^ 88 = u at *
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h0.le hW
  rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith
theorem point_le {W : ℕ} (hW : W ≤ 64) (l0 : 0 ≤ lam) (l1 : lam ≤ 64) {c : Fin 256 → ℤ} (hc : c ∈ ball W) :
    lam * Q (uR inv g) (cR c) ≤ Q (toR (2 ^ 30) (start lam inv g)) (cR c) + lam * meanZ W inv g / 2 ^ 30 + 4356 / 2 ^ 30 := by
  have l0' : (0 : ℝ) ≤ lam := by exact_mod_cast l0
  have l1' : (lam : ℝ) ≤ 64 := by exact_mod_cast l1
  have hW' : (W : ℝ) ≤ 64 := by exact_mod_cast hW
  have hQl : (lam : ℝ) * Q (uR inv g) (cR c) = Q (fun m => lam * uR inv g m) (cR c) := by
    rw [corr_all, corr_all, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  have e := line_Q_sub (fun m => lam * uR inv g m) (toR (2 ^ 30) (start lam inv g)) (cR c)
  rw [← Finset.add_sum_erase _ _ (mem_univ 0), rho0, sum_sq_ball hc, toR_zero, sub_zero] at e
  have hs : ∑ m ∈ univ.erase 0, |rmul (cR c) (conj (cR c)) m| ≤ 4096 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
    refine (sum_abs_rho _).trans ?_
    rw [sum_abs_cR hc]; nlinarith [Nat.cast_nonneg (α := ℝ) W]
  have hrest : ∑ m ∈ univ.erase 0, rmul (cR c) (conj (cR c)) m *
      ((lam : ℝ) * uR inv g m - toR (2 ^ 30) (start lam inv g) m) ≤ 4096 * (17 / 16 / 2 ^ 30) := by
    refine le_trans (Finset.sum_le_sum fun m hm => (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (ring_close l0 l1 m (mem_erase.1 hm).1) (abs_nonneg _)))) ?_
    rw [← Finset.sum_mul]; gcongr
  have t := mul_le_mul_of_nonneg_left (mean_ge W inv g) l0'
  have t2 : (lam : ℝ) * (W / 2 ^ 40) ≤ 64 * (64 / 2 ^ 40) := by gcongr
  rw [hQl]
  have u : (W : ℝ) * (lam * uR inv g 0) = lam * (W * uR inv g 0) := by ring
  have v : (lam : ℝ) * (meanZ W inv g / 2 ^ 30 + W / 2 ^ 40) = lam * meanZ W inv g / 2 ^ 30 + lam * (W / 2 ^ 40) := by ring
  rw [u] at e; rw [v] at t
  norm_num at t2 hrest ⊢
  norm_num at t e
  linarith
theorem line (P : KP) (n0 : 0 < P.nom) (n1 : P.nom ≤ 2 ^ 60) (l0 : 0 < P.lam) (l1 : P.lam ≤ 64)
    (row : 0 < P.off + P.S.CAP * P.lam * ONE) (cap : P.S.CAP ≤ 8) (e0 : P.S.E0 = ((P.S.WC : ℤ) - 1) ^ 2 * P.S.WC)
    (w2 : 2 ≤ P.S.WC) (w64 : P.S.WC ≤ 64) (e1 : P.S.E0 ≤ 2 ^ 18) (a1 : 0 ≤ P.a1) (a2 : 0 ≤ P.a2) (cut : ∀ i, 0 ≤ P.cut i)
    {N1 N2} (h : keyCheck P N1 N2) : avgB P.S.WC (fun c => Real.exp (P.lam * (Qint P N1 N2 c / P.nom))) ≤
      Real.exp (1 / 2 ^ 13 - P.off / 2 ^ 30) := by
  have top := lemB2 P n0 n1 l0 row cap e0 w2 w64 e1 a1 a2 cut N1 N2 h
  have gap := fun c => X_gap P N1 N2 c n0 n1 a1 a2
  obtain ⟨-, hf, hle, -⟩ := h
  generalize 2 ^ 88 / P.nom = inv at gap hf hle
  generalize gW P N1 N2 = g at gap hf hle
  have snd := logMgf_sound (a := start P.lam inv g) (by omega) w64 cut hf
  have l0' : (0 : ℝ) ≤ P.lam := by exact_mod_cast l0.le
  have l1' : (P.lam : ℝ) ≤ 64 := by exact_mod_cast l1
  have cap' : (P.S.CAP : ℝ) ≤ 8 := by exact_mod_cast cap
  have hle' : (P.off : ℝ) + P.lam * meanZ P.S.WC inv g + (logMgfW P.S.WC P.cut (start P.lam inv g)).1 ≤ 0 := by
    exact_mod_cast hle
  have pt : ∀ c ∈ ball P.S.WC, Real.exp (P.lam * (Qint P N1 N2 c / P.nom)) ≤
      Real.exp (P.lam * meanZ P.S.WC inv g / 2 ^ 30 + 8964 / 2 ^ 30) *
      Real.exp (Q (toR (2 ^ 30) (start P.lam inv g)) (cR c)) := fun c hc => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have r := gap c
    have t := top c hc
    have p := point_le (inv := inv) (g := g) w64 l0.le l1 hc
    generalize Q (uR inv g) (cR c) = X at r p
    generalize (Qint P N1 N2 c : ℝ) / P.nom = Y at r t ⊢
    have near : Y ≤ X + 9 / 2 ^ 27 := by
      rcases le_total X 9 with k | k <;> linarith
    have u := mul_le_mul_of_nonneg_left near l0'
    rw [mul_add] at u
    linarith
  refine (avgB_mono pt).trans ?_
  rw [avgB_const_mul]
  refine (mul_le_mul_of_nonneg_left snd (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith
end Rime.Mldsa87.MaskedForm.Line
