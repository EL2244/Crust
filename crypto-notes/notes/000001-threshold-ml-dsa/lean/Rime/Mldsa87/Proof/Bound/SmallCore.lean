import Rime.Mldsa87.Proof.KeyGeneration.WitSpec
import Rime.Mldsa87.Stamped.Statement.Num
import Rime.Proof.Bound.SmallGain
noncomputable section
set_option exponentiation.threshold 4000
namespace Rime.Mldsa87.Bound
open Real Finset Shared.Games Common
open Rime.Bound (sqrt_le root_le exp_le rpow_near)
theorem row_facts : ∀ e, Num.Listed e → e.row.K ≤ 40 ∧ e.row.m ≤ 64 ∧ e.row.n ≤ 5 ∧ e.row.wb = 8 ∧ e.row.eb = 12 ∧ e.flip ≤ 6000 ∧
    e.draws ≤ 3000 ∧ 2 ≤ e.high ∧ Keygen.signerWork e.row ≤ 2 ^ 12 ∧ Share.work e.row ≤ 2 ^ 12 ∧
    ∀ y ∈ e.loss, 10 * y.2 + 53400 ≤ 7500 * e.high := Num.Listed.of (by decide +kernel) fun _ _ h => h
theorem exp_75 : exp 7.5 ≤ 1809 := by
  have e : exp 7.5 ^ 2 = exp 1 ^ 15 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  have a : exp 1 ^ 15 ≤ 2.7182818286 ^ 15 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 15
  exact (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)).1 (by rw [e]; exact a.trans (by norm_num))
theorem rpow_77 {Z a : ℝ} (Z0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2 ^ 77) (a1 : 1 ≤ a) : Z ^ (1 - 1 / a) ≤ 1 / 2 ^ 77 * exp (53.4 / a) := by
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; exact a1
  have e : ((1 : ℝ) / 2 ^ 77) ^ (1 - 1 / a) = 1 / 2 ^ 77 * exp (77 * log 2 / a) := by
    rw [rpow_def_of_pos (by positivity), one_div, log_inv, log_pow]
    have h77 : exp (77 * log 2) = 2 ^ 77 := by
      rw [show (77 : ℝ) * log 2 = log (2 ^ 77) by rw [log_pow]; norm_num, exp_log (by positivity)]
    rw [show -(((77 : ℕ) : ℝ) * log 2) * (1 - 1 / a) = -(77 * log 2) + 77 * log 2 / a by push_cast; field_simp; ring, exp_add,
      exp_neg, h77]
  calc Z ^ (1 - 1 / a) ≤ ((1 : ℝ) / 2 ^ 77) ^ (1 - 1 / a) := rpow_le_rpow Z0 hZ θ
    _ = 1 / 2 ^ 77 * exp (77 * log 2 / a) := e
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith [log_two_lt_d9]) (by linarith)))
      (by positivity)
theorem ending_small {f : ℕ} (hf : f ≤ 6000) {k s x y z : ℝ} (k1 : k ≤ 1 / 2 ^ 80) (s1 : s ≤ 1 / 2 ^ 80)
    (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2 ^ 108) (y1 : y ≤ 1 / 2 ^ 233) (z1 : z ≤ 1 / 2 ^ 367) :
    Num.ending f k s x y z ≤ 1 / 2 ^ 77 := by
  have f' : (f : ℝ) ≤ 6000 := by exact_mod_cast hf
  have r₁ := root_le (A := 1001 / 1000 / 2 ^ 40) (by norm_num) ((add_le_add s1 y1).trans (by norm_num)) x0 x1
  have r₂ := root_le (A := 246 / 100 / 2 ^ 40) (by norm_num) ((add_le_add (mul_le_mul (div_le_div_of_nonneg_right (c := (1000 : ℝ)) f' (by norm_num))
    r₁ (sq_nonneg _) (by norm_num)) y1).trans (by norm_num)) x0 x1
  have r₃ := root_le (A := 266 / 100 / 2 ^ 40) (by norm_num) ((add_le_add (add_le_add (add_le_add k1 (le_refl (1 / 2 ^ 3799 : ℝ))) r₂) y1).trans
    (by norm_num)) x0 x1
  unfold Num.ending
  linarith [show (266 / 100 / 2 ^ 40 + 1 / 2 ^ 108 : ℝ) ^ 2 + 1 / 2 ^ 367 ≤ 1 / 2 ^ 77 by norm_num]
theorem plain_small {P Z x y t : ℝ} {d Λ a : ℕ} (hP : 1 / 2 ≤ P) (hd : d ≤ 3000) (ha : 2 ≤ a) (hΛ : 10 * Λ + 53400 ≤ 7500 * a)
    (Z0 : 0 ≤ Z) (Z1 : Z ≤ 1 / 2 ^ 77) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2 ^ 109) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 2 ^ 234) (t0 : 0 ≤ t)
    (t1 : t ≤ 1 / 2 ^ 69) : Num.plain P d Λ a Z x y t ≤ 21 / 10 / 2 ^ 66 := by
  have a' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h' : (10 : ℝ) * Λ + 53400 ≤ 7500 * a := by exact_mod_cast hΛ
  have d' : (d : ℝ) ≤ 3000 := by exact_mod_cast hd
  have R := rpow_77 (a := (a : ℝ)) Z0 Z1 (by linarith)
  have E : exp (Λ / 100 / a) * exp (53.4 / a) ≤ 1809 := by
    rw [← exp_add]; refine (exp_le_exp.2 ?_).trans exp_75
    rw [show (Λ : ℝ) / 100 / a + 53.4 / a = (Λ / 100 + 53.4) / a by ring, div_le_iff₀ (by positivity)]; linarith
  have T : 1 / 2 ^ 290 + 1.001 * exp (Λ / 100 / a) * Z ^ (1 - 1 / a : ℝ) + y ≤ 8851 / 10000 / 2 ^ 66 := by
    have := mul_le_mul_of_nonneg_left R (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.001) (exp_pos (Λ / 100 / a)).le)
    have u : 1.001 * exp (Λ / 100 / a) * (1 / 2 ^ 77 * exp (53.4 / a)) ≤ 1.001 * 1809 * (1 / 2 ^ 77) := by
      rw [show 1.001 * exp (Λ / 100 / a) * (1 / 2 ^ 77 * exp (53.4 / a)) = 1.001 * (exp (Λ / 100 / a) * exp (53.4 / a)) * (1 / 2 ^ 77)
        by ring]
      gcongr
    norm_num at this u y1 ⊢; linarith
  have r₁ := root_le (A := 9408 / 10000 / 2 ^ 33) (by norm_num) (T.trans (by norm_num)) x0 x1
  have I0 : 0 ≤ 1.002 * ((√(1 / 2 ^ 290 + 1.001 * exp (Λ / 100 / a) * Z ^ (1 - 1 / a : ℝ) + y) + x) ^ 2 + t) := by positivity
  have I : 1.002 * ((√(1 / 2 ^ 290 + 1.001 * exp (Λ / 100 / a) * Z ^ (1 - 1 / a : ℝ) + y) + x) ^ 2 + t) ≤ 10123 / 10000 / 2 ^ 66 :=
    (mul_le_mul_of_nonneg_left (add_le_add r₁ t1) (by norm_num)).trans (by norm_num)
  have r₂ := rpow_near (η := 1 / 16384) I0 I (by norm_num) (by norm_num) (by norm_num)
  have e : exp (d / 10 ^ 5) ≤ 1 / (1 - 3 / 100) := exp_le (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num)
  have p : 1 / P ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  unfold Num.plain
  refine (mul_le_mul p (add_le_add le_rfl (mul_le_mul e r₂ (rpow_nonneg I0 _) (by norm_num)))
    (add_nonneg (by norm_num) (mul_nonneg (exp_pos _).le (rpow_nonneg I0 _))) zero_le_two).trans ?_
  norm_num
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] {O : Opener ρ Cn}
omit [Fintype Cn] [Nonempty Cn] in
theorem share_small (ok : O.Ok) (e12 : ρ.eb = 12) : O.share ≤ 1 / 2 ^ 12 := by
  have p : 0 < (1 - O.φ) ^ ρ.K := pow_pos (by linarith [ok.2.1]) _
  have q : (1 - O.φ) ^ ρ.K ≤ 1 := pow_le_one₀ (by linarith [ok.2.1]) (by linarith [ok.1])
  have r : 1 - 1 / 2 ^ 12 ≤ (1 - 1 / 2 ^ 12) / (1 - O.φ) ^ ρ.K := by rw [le_div_iff₀ p]; nlinarith
  unfold Opener.share; rw [e12]; linarith
theorem tok_small (w) (r : Tokens.Rates) (B : Tokens.Caller ρ n) (v : Gains) (g : More) (N : ℕ) (ok : O.Ok)
    (sh : 1 / 2 ^ 13 ≤ O.share) (e12 : ρ.eb = 12) (w8 : ρ.wb = 8) (hK : ρ.K ≤ 40) (hm : ρ.m ≤ 64) (hn : n ≤ 2 ^ 68)
    (tot : r.total ≤ 2 ^ 164) (er0 : 0 ≤ r.err) (er : r.err ≤ 1 / 2 ^ 83)
    (hA : mlwe w.one.Z w.two.Z ((Tokens.toMarks n O w r).run B) ≤ 1 / 2 ^ 250)
    (hS : ∀ b, mlwe w.one.P w.two.P ((Tokens.toMates n O w b).run B) ≤ 1 / 2 ^ 210)
    (hN : mlwe ρ.vc1 ρ.vc2 ((Tokens.toNever n O).run B) ≤ 1 / 2 ^ 155) (hU : mlwe ρ.vc1 ρ.vc2 ((Tokens.toCols n O).run B) ≤ 1 / 2 ^ 155)
    (x0 : 0 ≤ Tokens.xT O v g N) (x1 : Tokens.xT O v g N ≤ 1 / 2 ^ 109) (e0 : 0 ≤ Tokens.eT O v g N)
    (e1 : Tokens.eT O v g N ≤ 1 / 2 ^ 234) (l1 : O.lost ≤ 1 / 2 ^ 500) : Tokens.tok O w r B v g N ≤ 1 / 2 ^ 70 := by
  have s1 := share_small ok e12
  have s0 := ok.2.2
  have l0 : 0 ≤ O.lost := ENNReal.toReal_nonneg
  have n' : (n : ℝ) ≤ 2 ^ 68 := by exact_mod_cast hn
  have K' : (ρ.K : ℝ) ≤ 40 := by exact_mod_cast hK
  have m' : (ρ.m : ℝ) ≤ 64 := by exact_mod_cast hm
  have t0 : 0 ≤ r.total := sum_nonneg fun _ _ => abs_nonneg _
  have A : Tokens.advA O w r B ≤ 1 / 2 ^ 79 := by
    unfold Tokens.advA
    exact (mul_le_mul (mul_le_mul tot (show 2 * (ρ.m : ℝ) ≤ 128 by linarith) (by positivity) (by norm_num)) hA (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  have A0 : 0 ≤ Tokens.advA O w r B := by unfold Tokens.advA; exact mul_nonneg (by positivity) (abs_nonneg _)
  have S : Tokens.advS O w B ≤ 1 / 2 ^ 67 := by
    unfold Tokens.advS
    have b : ∑ b, mlwe w.one.P w.two.P ((Tokens.toMates n O w b).run B) ≤ 2 * (1 / 2 ^ 210) := by
      rw [Fintype.sum_bool]; linarith [hS true, hS false]
    have nn : (n : ℝ) ^ 2 * ρ.m ≤ (2 ^ 68) ^ 2 * 64 := mul_le_mul (pow_le_pow_left₀ (by positivity) n' 2) m' (by positivity) (by positivity)
    exact (mul_le_mul nn b (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans (by norm_num)
  have S0 : 0 ≤ Tokens.advS O w B := by unfold Tokens.advS; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  have Nn : Tokens.advN O B ≤ 1 / 2 ^ 80 := by
    unfold Tokens.advN
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left n' (by norm_num)) m' (by positivity) (by positivity)) hN (abs_nonneg _)
      (by positivity)).trans (by norm_num)
  have N0 : 0 ≤ Tokens.advN O B := by unfold Tokens.advN; exact mul_nonneg (by positivity) (abs_nonneg _)
  have U : Tokens.advU O B ≤ 1 / 2 ^ 81 := by
    unfold Tokens.advU
    exact (mul_le_mul (mul_le_mul n' m' (by positivity) (by positivity)) hU (abs_nonneg _) (by positivity)).trans (by norm_num)
  have U0 : 0 ≤ Tokens.advU O B := by unfold Tokens.advU; exact mul_nonneg (by positivity) (abs_nonneg _)
  have c : 1 / 2 ^ 8 / O.share ≤ 2 ^ 5 := by rw [div_le_iff₀ s0]; nlinarith
  have i0 : 0 ≤ Tokens.advA O w r B + r.total / 2 ^ 3799 + r.err := by positivity
  have i1 : Tokens.advA O w r B + r.total / 2 ^ 3799 + r.err ≤ 1 / 2 ^ 79 + 2 ^ 164 / 2 ^ 3799 + 1 / 2 ^ 83 :=
    add_le_add (add_le_add A (div_le_div_of_nonneg_right tot (by positivity))) er
  have h1 := mul_le_mul c i1 i0 (by norm_num)
  have h2 := mul_le_mul s1 S S0 (by norm_num)
  have x2 : Tokens.xT O v g N ^ 2 ≤ (1 / 2 ^ 109) ^ 2 := pow_le_pow_left₀ x0 x1 2
  have L0 : 0 ≤ (2 ^ 10 * (n : ℝ) + 1) * Tokens.xT O v g N ^ 2 + Tokens.eT O v g N + ρ.K * O.lost := by positivity
  have L1 : (2 ^ 10 * (n : ℝ) + 1) * Tokens.xT O v g N ^ 2 + Tokens.eT O v g N + ρ.K * O.lost ≤
      (2 ^ 10 * 2 ^ 68 + 1) * (1 / 2 ^ 109) ^ 2 + 1 / 2 ^ 234 + 40 * (1 / 2 ^ 500) :=
    add_le_add (add_le_add (mul_le_mul (by linarith) x2 (sq_nonneg _) (by positivity)) e1) (mul_le_mul K' l1 l0 (by norm_num))
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left n' (show (0 : ℝ) ≤ 2 by norm_num)) L1 L0 (by positivity)
  set X := 1 / 2 ^ 8 / O.share * (Tokens.advA O w r B + r.total / 2 ^ 3799 + r.err) + O.share * Tokens.advS O w B +
    Tokens.advN O B + 2 * n * ((2 ^ 10 * n + 1) * Tokens.xT O v g N ^ 2 + Tokens.eT O v g N + ρ.K * O.lost) with hX
  have X0 : 0 ≤ X := by positivity
  have X1 : X ≤ 2 ^ 5 * (1 / 2 ^ 79 + 2 ^ 164 / 2 ^ 3799 + 1 / 2 ^ 83) + 1 / 2 ^ 12 * (1 / 2 ^ 67) + 1 / 2 ^ 80 +
      2 * 2 ^ 68 * ((2 ^ 10 * 2 ^ 68 + 1) * (1 / 2 ^ 109) ^ 2 + 1 / 2 ^ 234 + 40 * (1 / 2 ^ 500)) := by
    rw [hX]; linarith
  have h4 : (1 - O.share) * X ≤ X := mul_le_of_le_one_left X0 (by linarith)
  have h5 : O.share * Tokens.advU O B ≤ Tokens.advU O B := mul_le_of_le_one_left U0 (by linarith)
  have h6 : (3 * (n : ℝ) + 1) / 2 ^ 3799 ≤ (3 * 2 ^ 68 + 1) / 2 ^ 3799 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold Tokens.tok; rw [w8]
  have : (1 - O.share) * X + O.share * Tokens.advU O B + (3 * n + 1) / 2 ^ 3799 ≤ 1 / 2 ^ 70 := by
    have := add_le_add (add_le_add (h4.trans X1) (h5.trans U)) h6
    exact this.trans (by norm_num)
  rw [hX] at this; exact this
end Rime.Mldsa87.Bound
