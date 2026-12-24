import QuantumRewinding.CoupledEnergy
import QuantumRewinding.EffectRealisation
/-! For gfill: the rate step (rate_U, rate_M) and the inequality at one place. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section rate
variable {μ' s ν'' : ℝ} {J : E →ₗ[ℂ] F} {Θ : F →ₗ[ℂ] F} {Δ : E →ₗ[ℂ] E}
/-- s = √ϑ, B = S†. -/
theorem rate_U (hμ : 0 < μ') (hs : 0 < s) (hν : 0 < ν'') (hΘ : Proj Θ) (hΔ : Δ.IsSymmetric)
    {χ0 ϱ0 : E} {ψ' : F} (h' : Θ ψ' = ψ') (row : Δ χ0 = (μ' : ℂ) • J† ψ' + ϱ0) :
    ‖Θ (J χ0)‖ ^ 2 + ‖ψ'‖ ^ 2 - (s ^ 2 * ‖χ0‖ ^ 2 + ‖ϱ0‖ ^ 2 / (μ' * s) ^ 2) ≤
      ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) (rateS (μ' * s) μ' ν'' J Θ Δ ∘ₗ (rateS (μ' * s) μ' ν'' J Θ Δ)†))
        (pr (Θ (J χ0)) (pr ψ' 0)) := by
  have e : (rateS (μ' * s) μ' ν'' J Θ Δ)† (pr (Θ (J χ0)) (pr ψ' ((s : ℂ) • χ0)))
      = pr 0 (((-(s / ν'') : ℝ) : ℂ) • ϱ0) := by
    refine ext_inner_right ℂ fun ξ => ?_
    have a1 : ⟪χ0, J† (Θ ξ.fst)⟫_ℂ = ⟪Θ (J χ0), ξ.fst⟫_ℂ := by rw [adjoint_inner_right, hΘ.sym]
    have a2 : ⟪ψ', Θ (J ξ.snd)⟫_ℂ = ⟪J† ψ', ξ.snd⟫_ℂ := by rw [adjoint_inner_left, ← hΘ.sym, h']
    have a3 : ⟪χ0, Δ ξ.snd⟫_ℂ = μ' * ⟪J† ψ', ξ.snd⟫_ℂ + ⟪ϱ0, ξ.snd⟫_ℂ := by
      rw [← hΔ, row, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    rw [adjoint_inner_left, rateS_ap, inner_smul_right]
    simp only [pr_inner, pr_fst, pr_snd, inner_smul_right, inner_smul_left, inner_sub_right, inner_neg_right,
      Complex.conj_ofReal, a1, a2, a3, inner_zero_left]
    push_cast; ring
  have h := ridge_dual (Pos.gram (rateS (μ' * s) μ' ν'' J Θ Δ)) (τ := (μ' * s ^ 2 / ν'') ^ 2) (by positivity)
    (pr (Θ (J χ0)) (pr ψ' 0)) (pr (Θ (J χ0)) (pr ψ' ((s : ℂ) • χ0)))
  rw [ev_gram, e, pr_inner, pr_norm, pr_norm, pr_norm, nsmul, nsmul, pr_fst, pr_snd, pr_inner, pr_fst, pr_snd,
    inner_zero_right, add_zero, Complex.add_re, nsq, nsq, norm_zero] at h
  refine le_trans (le_of_eq ?_) h
  field_simp; ring
/-- For u = ψ_m and u' = ψ'_m. -/
theorem rate_M (hμ : 0 < μ') (hs : 0 < s) (hν : 0 < ν'') {χ ϱ : E} {u : F} (u' : F) (hu : Θ u = u)
    (row : Δ χ = (μ' : ℂ) • J† u + ϱ) :
    ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) (rateS (μ' * s) μ' ν'' J Θ Δ ∘ₗ (rateS (μ' * s) μ' ν'' J Θ Δ)†))
        (pr u (pr u' 0))
      ≤ 1 / 9 * ‖u‖ ^ 2 + ‖u' + ((2 / 3 : ℝ) : ℂ) • Θ (J χ)‖ ^ 2
        + 4 / 9 * (s ^ 2 * (‖u‖ ^ 2 + ‖χ‖ ^ 2) + ‖ϱ‖ ^ 2 / (μ' * s) ^ 2) := by
  have c1 : (μ' : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have c2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have c3 : (ν'' : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have e : pr u (pr u' 0) - rateS (μ' * s) μ' ν'' J Θ Δ (((2 / 3 * (ν'' / (μ' * s)) : ℝ) : ℂ) • pr u (-χ))
      = pr (((1 / 3 : ℝ) : ℂ) • u) (pr (u' + ((2 / 3 : ℝ) : ℂ) • Θ (J χ)) (((-(2 / 3 * (μ' * s)⁻¹) : ℝ) : ℂ) • ϱ)) := by
    rw [map_smul, rateS_ap]
    simp only [pr_smul, pr_sub, pr_fst, pr_snd, map_neg, hu, row]
    push_cast
    congr 1
    · match_scalars; field_simp; ring
    · congr 1 <;> match_scalars <;> field_simp <;> ring
  have h := ridge_le (Pos.gram (rateS (μ' * s) μ' ν'' J Θ Δ)) (τ := (μ' * s ^ 2 / ν'') ^ 2) (by positivity) _
    (fun _ => le_rfl) (pr u (pr u' 0)) (((2 / 3 * (ν'' / (μ' * s)) : ℝ) : ℂ) • pr u (-χ))
  rw [e, nsmul, pr_norm, pr_norm, pr_norm, nsmul, nsmul, norm_neg] at h
  refine h.trans (le_of_eq ?_)
  field_simp; ring

theorem rateS_contr' {L : ℝ} (hν : 0 < ν'') (L0 : 0 ≤ L) (hL : 2 / 49 + L ^ 2 ≤ ν'' ^ 2)
    (m0 : 0 ≤ μ') (m1 : μ' ≤ 1 / 7) (s0 : 0 ≤ s) (s1 : s ≤ 1) (hJ : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2) (hΘ : Proj Θ)
    (hΔ : Δ.IsSymmetric) (h : ∀ x, |ev Δ x| ≤ L * ‖x‖ ^ 2) (ξ : Pr F E) :
    ‖rateS (μ' * s) μ' ν'' J Θ Δ ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have nξ : ‖ξ‖ ^ 2 = ‖ξ.fst‖ ^ 2 + ‖ξ.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have adj : ∀ y, ‖J† y‖ ^ 2 ≤ ‖y‖ ^ 2 := fun y => by simpa [ev_gram] using gram_le_one hJ y
  have a1 : ‖Θ (J ξ.snd)‖ ^ 2 ≤ ‖ξ.snd‖ ^ 2 := (hΘ.le _).trans (hJ _)
  have a2 : ‖J† (Θ ξ.fst)‖ ≤ ‖ξ.fst‖ := abs_le_of_sq_le_sq' ((adj _).trans (hΘ.le _)) (norm_nonneg _) |>.2
  have a3 : ‖Δ ξ.snd‖ ≤ L * ‖ξ.snd‖ :=
    abs_le_of_sq_le_sq' (by rw [mul_pow]; exact norm_of_ev hΔ h ξ.snd) (by positivity) |>.2
  have t : ‖-((μ' : ℂ) • J† (Θ ξ.fst)) - Δ ξ.snd‖ ≤ 1 / 7 * ‖ξ.fst‖ + L * ‖ξ.snd‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ a3)
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg m0]; gcongr
  have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
  have g : (μ' * s) ^ 2 ≤ 1 / 49 := by
    nlinarith [mul_nonneg m0 s0, mul_le_mul m1 s1 s0 (by norm_num : (0:ℝ) ≤ 1 / 7)]
  rw [rateS_ap, nsmul, pr_norm, pr_norm, nsmul, nsmul, nξ, inv_pow, inv_mul_le_iff₀ (by positivity)]
  have b1 : (μ' * s) ^ 2 * ‖ξ.fst‖ ^ 2 ≤ 1 / 49 * ‖ξ.fst‖ ^ 2 := by gcongr
  have b2 : (μ' * s) ^ 2 * ‖Θ (J ξ.snd)‖ ^ 2 ≤ 1 / 49 * ‖ξ.snd‖ ^ 2 := by gcongr
  have b3 := mul_le_mul_of_nonneg_right hL (show 0 ≤ ‖ξ.fst‖ ^ 2 + ‖ξ.snd‖ ^ 2 by positivity)
  nlinarith [sq_nonneg (1 / 7 * ‖ξ.snd‖ - L * ‖ξ.fst‖)]
end rate

section place
variable {Pl Vv : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv]
theorem amp_psi' (p : Pl) {J : E →ₗ[ℂ] F} {Θ : Vv → F →ₗ[ℂ] F} (h : Orth Θ) (Ξ : Reg (Bx Pl Vv) E) (m : Vv) :
    amp (Θ m) (psi' p J Θ Ξ) = amp (Θ m) (amp J (mv p none (some m) Ξ)) := by
  rw [psi', map_sum, Finset.sum_eq_single (f := fun j => amp (Θ m) (amp (Θ j) (amp J (mv p none (some j) Ξ)))) m
    (fun j _ ne => LinearMap.congr_fun ((amp_orth h).orth m j ne.symm) _) (by simp)]
  exact ((amp_orth h).proj m).ap _
/-- The arithmetic of rate_U, rate_M and the sum; t = b + c. -/
theorem garith {a b t a' b' x0 x1 xa r0 r1 U M cp : ℝ} (lo : a + b - (x0 + r0) ≤ U)
    (up : M ≤ 1.03 * (1 / 9 * a' + (7 / 3 * b' + 4 / 9 * t) + 4 / 9 * (xa + x1 + r1))) (one : M ≤ a' + b')
    (a1 : a' ≤ a) (a2 : b' ≤ b) (b1 : b ≤ t) (c1 : -(a + b) ≤ cp) (p1 : xa ≤ x0) (p2 : 0 ≤ x0) (p3 : 0 ≤ x1)
    (p4 : 0 ≤ r1) (p5 : 0 ≤ a) (p6 : 0 ≤ b) :
    5 / 4 * a ≤ a + t + cp / 7 + (0.672 * (x0 + x1) + 0.461 * (r0 + r1) + 0.461 * (U - M)) ∧
      0 ≤ 0.672 * (x0 + x1) + 0.461 * (r0 + r1) + 0.461 * (U - M) := by
  constructor <;> linarith
/-- The energy, rate and sum steps at one place, for one history.  υ = rej′ − rej. -/
theorem gplace (p : Pl) {J : E →ₗ[ℂ] F} {Θ : Vv → F →ₗ[ℂ] F} (h : Orth Θ) (hJ : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2)
    {μ' s ν'' : ℝ} (hμ : 0 < μ') (hs : 0 < s) (hν : 0 < ν'') {Δ : Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E}
    (hΔ : Δ.IsSymmetric) (cΔ : ∀ a b, mv p a b * Δ = Δ * mv p a b) {Ξ ϱ : Reg (Bx Pl Vv) E}
    (hϱ : Δ Ξ = (μ' : ℂ) • cpl p J Θ Ξ + ϱ) {Ft : Pr _ _ →ₗ[ℂ] Pr _ _} {X : Pr _ _ →ₗ[ℂ] Pr _ _}
    (hX : X = rateS (μ' * s) μ' ν'' (amp J) (amp (∑ m, Θ m)) Δ ∘ₗ (rateS (μ' * s) μ' ν'' (amp J) (amp (∑ m, Θ m)) Δ)†)
    (hF : ∀ x, ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) X) x ≤ ev Ft x ∧
      ev Ft x ≤ 1.03 * ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) X) x ∧ ev Ft x ≤ ‖x‖ ^ 2) {κ : ℝ}
    (hκ : κ = 0.672 * (s ^ 2 * ‖Ξ‖ ^ 2) + 0.461 * (‖ϱ‖ ^ 2 / (μ' * s) ^ 2)
      + 0.461 * (ev Ft (pr (psi p J Θ Ξ) (pr (psi' p J Θ Ξ) 0))
        - ∑ m, ev Ft (pr (amp (Θ m) (psi p J Θ Ξ)) (pr (amp (Θ m) (psi' p J Θ Ξ)) 0)))) :
    5 / 4 * ‖psi p J Θ Ξ‖ ^ 2 ≤ ev (amp (J† ∘ₗ (∑ m, Θ m) ∘ₗ J)) Ξ + ev (cpl p J Θ) Ξ / 7 + κ ∧ 0 ≤ κ := by
  subst hX hκ
  have row : ∀ b, Δ (mv p none b Ξ) = (μ' : ℂ) • mv p none b (cpl p J Θ Ξ) + mv p none b ϱ := fun b => by
    rw [← map_smul, ← map_add, ← hϱ]; exact (LinearMap.congr_fun (cΔ none b) Ξ).symm
  have lo := (rate_U hμ hs hν (tot_proj h) hΔ (psi'_fix p h Ξ) (by rw [row none, row_bot])).trans (hF _).1
  have mid : ∀ m, ‖amp (Θ m) (psi' p J Θ Ξ) + ((2 / 3 : ℝ) : ℂ) • amp (∑ j, Θ j) (amp J (mv p none (some m) Ξ))‖ ^ 2
      = 7 / 3 * ‖amp (Θ m) (psi' p J Θ Ξ)‖ ^ 2 + 4 / 9 * ‖amp (∑ j, Θ j) (amp J (mv p none (some m) Ξ))‖ ^ 2 := fun m => by
    have : (⟪amp (Θ m) (psi' p J Θ Ξ), amp (∑ j, Θ j) (amp J (mv p none (some m) Ξ))⟫_ℂ).re
        = ‖amp (Θ m) (psi' p J Θ Ξ)‖ ^ 2 := by
      rw [← (tot_proj h).sym, amp_absorb h, amp_psi' p h, re_symm]; exact ((amp_orth h).proj m).ev_eq _
    rw [nadd, re_smul_right, this, nsmul]; ring
  have up := Finset.sum_le_sum fun m (_ : m ∈ univ) => (hF _).2.1.trans (mul_le_mul_of_nonneg_left
    (rate_M hμ hs hν (amp (Θ m) (psi' p J Θ Ξ)) (amp_absorb h m (psi p J Θ Ξ))
      (by rw [row (some m), row_val p h])) (by norm_num))
  have one := Finset.sum_le_sum fun m (_ : m ∈ univ) =>
    (hF (pr (amp (Θ m) (psi p J Θ Ξ)) (pr (amp (Θ m) (psi' p J Θ Ξ)) 0))).2.2
  have n1 := mv_norm p none Ξ
  have n2 := mv_norm p none ϱ
  rw [Fintype.sum_option] at n1 n2
  have a1 := (amp_orth h).sum_le univ (psi p J Θ Ξ)
  have a1' := (amp_orth h).sum_le univ (psi' p J Θ Ξ)
  have a2 : ‖psi p J Θ Ξ‖ ^ 2 ≤ ‖mv p none none Ξ‖ ^ 2 := ((tot_proj h).le _).trans (amp_le hJ _)
  have b1 := psi'_le p (J := J) h Ξ
  have c1 := (cpl_abs p (J := J) h Ξ).1
  simp only [mid, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div] at up
  simp only [pr_norm, norm_zero, Finset.sum_add_distrib, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at one
  rw [ev_tot p h, ← n1, ← n2, add_div]
  rw [← psi] at lo
  have p1 := mul_le_mul_of_nonneg_left (a1.trans a2) (sq_nonneg s)
  rw [mul_add (s ^ 2)] at up ⊢
  exact garith lo up one a1 a1' b1 c1 p1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)) (sq_nonneg _) (sq_nonneg _)
end place

end QuantumRewinding
