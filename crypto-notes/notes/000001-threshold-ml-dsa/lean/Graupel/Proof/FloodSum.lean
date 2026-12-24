import Graupel.Proof.FloodTheta
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Common Real
open Common.Gauss (rho theta rho_pos theta_pos gauss_apply)
open scoped ENNReal
variable {β γ E : Type} {s : ℝ} {n : ℕ}

theorem each_succ (P : Fin (n + 1) → PMF β) :
    each (n + 1) P = (P 0).bind fun b => (each n fun i => P i.succ).map (Fin.cons (α := fun _ => β) b) := rfl
theorem map_inj (P : PMF β) {f : β → γ} (hf : f.Injective) (b : β) : P.map f (f b) = P b := by
  rw [PMF.map_apply, tsum_eq_single b fun b' h => if_neg fun e => h (hf e).symm, if_pos rfl]
theorem coined_apply (U : PMF E) (K : E → PMF β) (e : E) (y : β) : coined U K (e, y) = U e * K e y := by
  rw [coined, PMF.bind_apply, tsum_eq_single e, map_inj (K e) (f := fun y => (e, y)) fun _ _ h => (Prod.mk.inj h).2]
  intro e' h
  simp [PMF.map_apply, h.symm]
theorem gauss_add (hs : s ≠ 0) (c : ℝ) (t : ℤ) : (gauss s c).map (· + t) = gauss s (c + t) := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, y = x + t := ⟨y - t, by ring⟩
  rw [map_inj (gauss s c) (f := (· + t)) (add_left_injective t), gauss_apply hs, gauss_apply hs, Gauss.theta_add_int]
  congr 3; push_cast; ring
theorem total_zero (L : Fin 0 → PMF ℤ) : total L = .pure 0 := PMF.pure_map _ _
theorem total_succ (L : Fin (n + 1) → PMF ℤ) :
    total L = (total fun i => L i.succ).bind fun t => (L 0).map (· + t) := by
  simp only [total, each_succ, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  exact PMF.bind_comm _ _ _
theorem total_band (hs : 2 ≤ s) : ∀ (n : ℕ) (c : Fin (n + 1) → ℝ),
    Band ((if n = 0 then 0 else lam (s / √2)) + 4 * n * lam (0.8 * s)) (total fun j => gauss s (c j))
      (gauss (s * √(n + 1 : ℕ)) (∑ j, c j))
  | 0, c => fun y => by
    rw [total_succ, total_zero, PMF.pure_bind, gauss_add (by linarith)]; simp [Hop.Moment.ex]
  | n + 1, c => by
    have s0 : 0 < s := by linarith
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have a1 : 1 ≤ √((n + 1 : ℕ) : ℝ) := one_le_sqrt.2 (by push_cast; linarith)
    have a2 : 1 ≤ √((n + 1 + 1 : ℕ) : ℝ) := one_le_sqrt.2 (by push_cast; linarith)
    have q1 : √((n + 1 : ℕ) : ℝ) ^ 2 = n + 1 := by rw [sq_sqrt (by positivity)]; push_cast; ring
    have q2 : √((n + 1 + 1 : ℕ) : ℝ) ^ 2 = n + 2 := by rw [sq_sqrt (by positivity)]; push_cast; ring
    have r2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    have r0 : 0 < √2 := by positivity
    have one : 1 ≤ s / √2 := by rw [le_div_iff₀ r0]; nlinarith
    have low {t : ℝ} (t0 : 0 ≤ t) (h : t ^ 2 * (n + 2) ≤ s ^ 2 * (n + 1)) :
        t ≤ s * √(n + 1 : ℕ) * s / (s * √(n + 1 + 1 : ℕ)) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_of_sq_le_sq ?_ (by positivity)
      simp only [mul_pow, q1, q2]; nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg s)]
    have mix {t : ℝ} (t1 : 1 ≤ t) (h : t ^ 2 * (n + 2) ≤ s ^ 2 * (n + 1)) :=
      mix_band (σ := s * √(n + 1 : ℕ)) (τ := s) (B := s * √(n + 1 + 1 : ℕ)) (h := 1) (s₁ := 0.8 * s) (s₂ := 0.8 * s)
        (s₃ := 0.8 * s) (s₄ := t) (∑ j : Fin (n + 1), c j.succ) (c 0) (by simp only [mul_pow, q1, q2]; ring) (by linarith)
        (by nlinarith) (by linarith) (by linarith) (by linarith) (by nlinarith) t1 (low (by linarith) h)
    have ih := (total_band hs n fun j => c j.succ).bind fun t : ℤ => gauss s (c 0 + t)
    have L := lam_pos (0.8 * s)
    simp only [one_mul] at mix
    rw [total_succ, Fin.sum_univ_succ, if_neg n.succ_ne_zero]
    simp only [gauss_add s0.ne']
    rcases n.eq_zero_or_pos with rfl | pos
    · refine (ih.trans (mix one ?_)).mono (by simp; linarith)
      rw [div_pow, r2]; simp
    · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast pos
      refine (ih.trans (mix (t := 0.8 * s) (by linarith) ?_)).mono (by rw [if_neg pos.ne']; push_cast; linarith)
      nlinarith [mul_le_mul_of_nonneg_left n1 (sq_nonneg s)]
theorem join_pos (s : ℝ) : 0 < join s := by have := eps_pos (s / √2); unfold join; positivity
theorem join_anti {s₀ : ℝ} (h0 : 0 ≤ s₀) (h : s₀ ≤ s) : join s ≤ join s₀ := by
  have := eps_anti (s₀ := s₀ / √2) (s := s / √2) (by positivity) (by gcongr); unfold join; linarith
theorem eps_half {k m : ℝ} (hk : 0 ≤ k + 1) (h : (k + 1) * 0.6931471808 + m ≤ 9.8696 * s ^ 2) :
    eps (s / √2) * (1 + m) ≤ 2 ^ (-k) := eps_le hk (by rw [div_pow, sq_sqrt zero_le_two]; linarith)
theorem join_le (hs : 2 ≤ s) : join s ≤ 2 ^ (-55 : ℝ) := by
  have := eps_half (s := s) (k := 55) (m := 0.01) (by norm_num) (by nlinarith)
  unfold join; linarith
theorem later_le (hs : 2 ≤ s) : 59000 * eps (0.8 * s) ≤ eps (s / √2) := by
  have e : (59000 : ℝ) ≤ exp 11 := by
    rw [show (11 : ℝ) = (11 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 11)
  have p := Gauss.pi_sq_gt
  have s2 : 4 ≤ s ^ 2 := by nlinarith
  calc 59000 * eps (0.8 * s) ≤ exp 11 * eps (0.8 * s) := mul_le_mul_of_nonneg_right e (eps_pos _).le
    _ = 2 * exp (11 + -2 * π ^ 2 * (0.8 * s) ^ 2) := by rw [eps, exp_add]; ring
    _ ≤ _ := by
      rw [eps, div_pow, sq_sqrt zero_le_two]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) zero_le_two
theorem total_within (hs : 2 ≤ s) {η : ℕ} (c : Fin η → ℝ) (h1 : 1 ≤ η) (h : η ≤ 128) :
    Within (join s) (total fun j => gauss s (c j)) (gauss (s * √η) (∑ j, c j)) := by
  obtain ⟨n, rfl⟩ : ∃ n, η = n + 1 := ⟨η - 1, by omega⟩
  have n1 : (n : ℝ) ≤ 127 := by exact_mod_cast (by omega : n ≤ 127)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have a := later_le hs
  have b := (join_le hs).trans (two_small (k := 55) 55 (by norm_num))
  have e0 := eps_pos (0.8 * s)
  have l0 := lam_pos (s / √2)
  have l1 := lam_pos (0.8 * s)
  unfold join at b ⊢
  have c0 : lam (s / √2) ≤ 1.0001 * eps (s / √2) := by unfold lam; nlinarith
  have c1 : lam (0.8 * s) ≤ 1.0001 * eps (0.8 * s) := by unfold lam; nlinarith
  refine ((total_band hs n c).mono (v := 1.009 * eps (s / √2)) ?_).within (by linarith) (by linarith) (by nlinarith)
  split_ifs <;> nlinarith
end Graupel.Proof.Flood
