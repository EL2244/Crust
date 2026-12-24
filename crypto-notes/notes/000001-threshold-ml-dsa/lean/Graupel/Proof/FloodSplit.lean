import Graupel.Proof.FloodSum
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Common Real
open Common.Gauss (rho theta rho_pos theta_pos gauss_apply)
open scoped ENNReal
variable {s : ℝ} {η N : ℕ}

theorem under {k s₁ : ℝ} (hk : 50 ≤ k) (hk' : k ≤ 100) (h : (k + 1) * 0.6931471808 + 0.006 ≤ 19.7392 * s₁ ^ 2) :
    let u := lam s₁ + 3 * lam 4
    0 ≤ u ∧ u ≤ 1 ∧ u * (1 + u) ≤ 2 ^ (-k) := by
  have a := eps_le (s := s₁) (k := k) (m := 0.006) (by linarith) h
  have b := eps_le (s := 4) (k := k + (20 : ℕ)) (m := 0) (by push_cast; linarith) (by push_cast; linarith)
  have z := two_small (k := k) 50 (by exact_mod_cast hk)
  rw [two_sub] at b
  have e1 := eps_pos s₁
  have e4 := eps_pos 4
  have c1 : lam s₁ ≤ 1.0001 * eps s₁ := by unfold lam; nlinarith
  have c4 : lam 4 ≤ 1.0001 * eps 4 := by unfold lam; nlinarith
  have l1 := lam_pos s₁
  have l4 := lam_pos 4
  have u : lam s₁ + 3 * lam 4 ≤ 0.995 * 2 ^ (-k) := by linarith
  exact ⟨by linarith, by linarith, by nlinarith⟩
theorem rest_sq (hs : 4.25 ≤ s) (h : 1 ≤ η) :
    restDeviation s η ^ 2 = s ^ 2 * η - (2 ^ 11 * 1.5 / 769) ^ 2 ∧ 4.25 ^ 2 ≤ s ^ 2 * η := by
  have : (1 : ℝ) ≤ η := by exact_mod_cast h
  have l : 4.25 ^ 2 ≤ s ^ 2 * η := by nlinarith
  exact ⟨sq_sqrt (by norm_num at l ⊢; linarith), l⟩
theorem rest_ge (hs : 4.25 ≤ s) (h : 1 ≤ η) : 1.4505 ≤ restDeviation s η := by
  obtain ⟨e, l⟩ := rest_sq hs h
  exact le_of_sq_le_sq (by rw [e]; norm_num at l ⊢; linarith) (sqrt_nonneg _)
theorem split_eq (hN : 2 ^ 10 ≤ N) (r V : ℝ) :
    split N r V = (gauss (1.5 * N) 0).bind fun j => gauss r (2 ^ 11 * V + 2 ^ 11 / (769 * N) * j) := by
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have e (j : ℤ) : 2 ^ 11 * (V + j / N / 769) = 2 ^ 11 * V + 2 ^ 11 / (769 * N) * j := by field_simp
  simp only [split, wireDraw, e]
theorem split_band (hN : 2 ^ 10 ≤ N) {B r s₁ : ℝ} (V : ℝ) (e : B ^ 2 = (2 ^ 11 * 1.5 / 769) ^ 2 + r ^ 2) (o : 1 ≤ s₁)
    (l : s₁ ≤ r) (hB : 4 ≤ B) (h3 : B ≤ 3 * r) : Band (lam s₁ + 3 * lam 4) (split N r V) (gauss B (2 ^ 11 * V)) := by
  have n : (1024 : ℝ) ≤ N := by exact_mod_cast hN
  have := mix_band (σ := 1.5 * N) (τ := r) (B := B) (h := 2 ^ 11 / (769 * N)) (s₁ := 4) (s₂ := s₁) (s₃ := 4) (s₄ := 4)
    0 (2 ^ 11 * V) (by rw [e]; field_simp) (by norm_num) (by linarith) o l (by norm_num) hB (by norm_num)
    (by rw [le_div_iff₀ (by linarith)]; nlinarith)
  rw [mul_zero, add_zero, ← split_eq hN] at this
  exact this.mono (by linarith)
theorem split_within (hs : 4.25 ≤ s) (h : 1 ≤ η) (hN : 2 ^ 10 ≤ N) (V : ℝ) :
    Within (2 ^ (-58.9 : ℝ)) (gauss (s * √η) (2 ^ 11 * V)) (split N (restDeviation s η) V) := by
  obtain ⟨e, l⟩ := rest_sq hs h
  have r := rest_ge hs h
  have q : (s * √η) ^ 2 = s ^ 2 * η := by rw [mul_pow, sq_sqrt η.cast_nonneg]
  have p : 0 ≤ s * √η := mul_nonneg (by linarith) (sqrt_nonneg _)
  obtain ⟨u0, u1, u2⟩ := under (k := 58.9) (s₁ := 1.4505) (by norm_num) (by norm_num) (by norm_num)
  refine (split_band hN V (by rw [q, e]; ring) (by norm_num) r ?_ ?_).symm.within u0 u1 u2
  · exact le_of_sq_le_sq (by rw [q]; norm_num at l ⊢; linarith) p
  · exact le_of_sq_le_sq (by rw [q, mul_pow, e]; norm_num at l ⊢; linarith) (by linarith)

variable [NeZero N]
theorem pair_inj : Function.Injective fun w : Fin N × ℤ => (N : ℤ) * w.2 + w.1.val := by
  rintro ⟨r, k⟩ ⟨r', k'⟩ h
  have n : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have a (r : Fin N) (k : ℤ) : ((N : ℤ) * k + r.val) / N = k := by
    rw [add_comm, Int.add_mul_ediv_left _ _ n.ne', Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast r.2), zero_add]
  obtain rfl : k = k' := by rw [← a r k, ← a r' k']; exact congrArg (· / (N : ℤ)) h
  simp only [add_right_inj, Nat.cast_inj, Fin.val_inj] at h
  rw [h]
theorem pair_surj (j : ℤ) : ∃ w : Fin N × ℤ, j = N * w.2 + w.1.val := by
  have n : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have a := Int.emod_nonneg j n.ne'
  have b := Int.emod_lt_of_pos j n
  exact ⟨(⟨(j % N).toNat, by omega⟩, j / N), by simp [Int.toNat_of_nonneg a, Int.mul_ediv_add_emod]⟩
theorem wrap_mass (σ : ℝ) (hσ : 0 < σ) (r : Fin N) (k : ℤ) {t₁ t₂ : ℝ}
    (e₁ : theta (σ * N) 0 = σ * N * √(2 * π) * exp t₁) (e₂ : theta σ (-gridPoint r) = σ * √(2 * π) * exp t₂) :
    gauss (σ * N) 0 (N * k + r.val) = Hop.Moment.ex (t₂ - t₁) * (unif (Fin N) r * gauss σ (-gridPoint r) k) := by
  have n : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have p := rho_pos σ (k - -gridPoint r)
  have e : rho (σ * N) (((N : ℤ) * k + r.val : ℤ) - 0) = rho σ (k - -gridPoint r) := by
    unfold rho gridPoint; congr 1; push_cast; field_simp; ring
  rw [gauss_apply (by positivity), gauss_apply hσ.ne', PMF.uniformOfFintype_apply, Fintype.card_fin, e, e₁, e₂,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos n, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (exp_pos _).le, exp_sub]
  congr 1; field_simp
theorem wrap_apply (w : Fin N × ℤ) :
    (realError N).map (fun w => (N : ℤ) * w.2 + w.1.val) (N * w.2 + w.1.val) = unif (Fin N) w.1 * gauss 1.5 (-gridPoint w.1) w.2 :=
  (map_inj _ pair_inj w).trans (coined_apply (unif (Fin N)) (fun r => gauss 1.5 (-gridPoint r)) w.1 w.2)
theorem wrap_band (hN : 2 ^ 10 ≤ N) :
    Band (lam 1.5 + 3 * lam 4) (gauss (1.5 * N) 0) ((realError N).map fun w => N * w.2 + w.1.val) := fun j => by
  have n : (1024 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨w, rfl⟩ := pair_surj (N := N) j
  obtain ⟨t₁, b₁, e₁⟩ := theta_log (s₀ := 4) (s := 1.5 * N) (by norm_num) (by linarith) 0
  obtain ⟨t₂, b₂, e₂⟩ := theta_log (s₀ := 1.5) (s := 1.5) (by norm_num) le_rfl (-gridPoint w.1)
  have := lam_pos 4
  rw [wrap_apply, wrap_mass 1.5 (by norm_num) w.1 w.2 e₁ e₂]
  exact ⟨mul_le_mul_left (ex_mono (by linarith [abs_le.1 b₁, abs_le.1 b₂])) _,
    mul_le_mul_left (ex_mono (by linarith [abs_le.1 b₁, abs_le.1 b₂])) _⟩
theorem wrap_within (hN : 2 ^ 10 ≤ N) :
    Within (2 ^ (-63 : ℝ)) (gauss (1.5 * N) 0) ((realError N).map fun w => N * w.2 + w.1.val) := by
  obtain ⟨u0, u1, u2⟩ := under (k := 63) (s₁ := 1.5) (by norm_num) (by norm_num) (by norm_num)
  exact (wrap_band hN).within u0 u1 u2
theorem wrapped_within (hN : 2 ^ 10 ≤ N) (r V : ℝ) : Within (2 ^ (-63 : ℝ)) (split N r V) (wrappedDraw N r V) := by
  have n : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have := (wrap_within hN).bind fun j => wireDraw r (V + j / N / 769)
  have e (w : Fin N × ℤ) : (((N : ℤ) * w.2 + w.1.val : ℤ) : ℝ) / N = gridPoint w.1 + w.2 := by
    rw [gridPoint]; push_cast; field_simp; ring
  simpa only [PMF.bind_map, Function.comp_def, e, split, wrappedDraw] using this
theorem fold_within (hs : 4.25 ≤ s) (h : 1 ≤ η) (hN : 2 ^ 10 ≤ N) (X : ℝ) :
    Within fold (gauss (s * √η) X) (wrappedDraw N (restDeviation s η) (X / 2 ^ 11)) := by
  have := (split_within hs h hN (X / 2 ^ 11)).trans (wrapped_within hN _ _)
    (rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num))
  rwa [← rpow_add two_pos, show (-58.9 + -63 : ℝ) = -121.9 by norm_num, mul_div_cancel₀ _ (by norm_num)] at this
end Graupel.Proof.Flood
