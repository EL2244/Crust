import QuantumEngine.Dephase
import QuantumEngine.ClockFilters
/-! The rate step at one place. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section after
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : ι† ∘ₗ ι = 1) (hY : Proj Y)
/-- Parameters of Dephase. -/
structure DPar (ν e0 η : ℝ) (n n' : ℕ) : Prop where
  ν2 : 2 ≤ ν
  two : 2 ≤ n
  win : Real.pi * √ν / n ≤ η
  η1 : η ≤ 1
  back : ν ≤ (n' : ℝ) ^ 2 * e0
include hι hY
/-- The Dephase bound after a map K that keeps the planes, for H' = ν ι†Yι ≽ e₀. -/
theorem dph_after {ν e0 η : ℝ} {n n' : ℕ} (R : ℕ) (P : DPar ν e0 η n n') (lo : ∀ v, e0 * ‖v‖ ^ 2 ≤ ν * ev (ι† ∘ₗ Y ∘ₗ ι) v)
    {K : E →ₗ[ℂ] F} {x : ℝ → ℂ × ℂ}
    (h : ∀ (σ : ℝ) v, (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v → K v = (x σ).1 • (1 - Y) (ι v) + (x σ).2 • Y (ι v)) :
    (∀ 𝒦 : Submodule ℂ E, (∀ v ∈ 𝒦, (ι† ∘ₗ Y ∘ₗ ι) v ∈ 𝒦) → ∀ k, ∀ v ∈ 𝒦, (dph ι Y ν n n' R).K k (K v) ∈ 𝒦) ∧ ∀ v,
    (dph ι Y ν n n' R).wt (K v) ≤ ‖K v‖ ^ 2 ∧
    ‖K v‖ ^ 2 - (dph ι Y ν n n' R).wt (K v) + (dph ι Y ν n n' R).ex (fun _ y => ev ((ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) y) (K v)
      ≤ ∑ i, min (ν * el (X_pos (ι := ι) hY).sym i) 1 * (pln (el (X_pos (ι := ι) hY).sym i) (x (el (X_pos (ι := ι) hY).sym i))
        * co (X_pos (ι := ι) hY).sym v i) + (2 * η + (3 / 4) ^ R) * ‖K v‖ ^ 2 ∧
    (dph ι Y ν n n' R).ex (fun e y => ‖(e : ℂ) • y - ((ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) y‖ ^ 2) (K v)
      ≤ η ^ 2 / 2 * (‖K v‖ ^ 2 + ∑ i, ν * el (X_pos (ι := ι) hY).sym i * (pln (el (X_pos (ι := ι) hY).sym i)
        (x (el (X_pos (ι := ι) hY).sym i)) * co (X_pos (ι := ι) hY).sym v i)) := by
  obtain ⟨r, hr, hb⟩ := dph_spec hι hY R P.ν2 P.two P.win P.η1 P.back
  set hX := (X_pos (ι := ι) hY).sym
  have fn : ∀ k, IsFn (ι† ∘ₗ Y ∘ₗ ι) (fun σ => r k σ (x σ)) ((dph ι Y ν n n' R).K k ∘ₗ K) := fun k σ v hv => by
    rw [comp_apply, h σ v hv, hr k σ v hv]
  refine ⟨fun 𝒦 hK k => (fn k).inv hX 𝒦 hK, fun v => ?_⟩
  have b := fun i => hb _ (el_mem (piso_of hι rfl) hY i).1 (el_mem (piso_of hι rfl) hY i).2 (by
    have := lo (eb hX i); rwa [eb_norm, mul_one, ← el_eq] at this) (x (el hX i))
  have gen : ∀ (c : ℝ → ℝ → ℝ) (f : ℝ → E → ℝ) (_ : ∀ e y, f e y = ∑ i, c e (el hX i) * co hX y i),
      (dph ι Y ν n n' R).ex f (K v) = ∑ i, (∑ k, ‖r k (el hX i) (x (el hX i))‖ ^ 2
        * c ((dph ι Y ν n n' R).out k) (el hX i)) * co hX v i := by
    intro c f hf
    simp only [Prog.ex, hf, fun k => show ∀ i, co hX ((dph ι Y ν n n' R).K k (K v)) i = _ from (fn k).co hX v, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have w := gen (fun _ _ => 1) (fun _ y => ‖y‖ ^ 2) fun _ y => by simp [sum_co]
  simp only [mul_one] at w
  have nk : ‖K v‖ ^ 2 = ∑ i, pln (el hX i) (x (el hX i)) * co hX v i := by
    rw [← ev_gram', (gram_fn hι hY h).ev hX]
  rw [Prog.wt, w, nk, gen (fun _ l => ν * l) _ fun _ y => by
    rw [ev_smul, IsFn.ev hX (g := fun σ => σ) isFn_self y, mul_sum]; simp only [mul_assoc],
    gen (fun e l => (e - ν * l) ^ 2) _ fun e y => by
      have : IsFn (ι† ∘ₗ Y ∘ₗ ι) (fun l => ((e - ν * l : ℝ) : ℂ)) ((e : ℂ) • 1 - (ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) := fun l v hv => by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hv, smul_smul, Module.End.one_apply, ← sub_smul]
        push_cast; rfl
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, LinearMap.sub_apply, LinearMap.smul_apply (e : ℂ),
        Module.End.one_apply] using this.norm hX y]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (b i).1 (co_nonneg _ _ _), sum_le_sum fun i _ => ?_,
    sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (b i).2.2 (co_nonneg _ _ _)).trans_eq (by ring)⟩
  have := mul_le_mul_of_nonneg_right (b i).2.1 (co_nonneg hX v i)
  rw [← sum_mul]; linarith
end after

/-- Dephase for H' on the fixed realisation of H'/ν̄. -/
def dpU (ν : ℝ) (n n' R : ℕ) (H : G →ₗ[ℂ] G) : Prog G G ℝ :=
  (Prog.one () (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1).bind fun _ => dph (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1 (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).2 ν n n' R
structure DU (H : G →ₗ[ℂ] G) (d η : ℝ) (p : Prog G G ℝ) : Prop where
  wt_le : ∀ x, p.wt x ≤ ‖x‖ ^ 2
  en : ∀ x, ‖x‖ ^ 2 - p.wt x + p.ex (fun _ y => ev H y) x ≤ ev H x + d * ‖x‖ ^ 2
  cap : ∀ x, ‖x‖ ^ 2 - p.wt x + p.ex (fun _ y => ev H y) x ≤ ‖x‖ ^ 2 + d * ‖x‖ ^ 2
  res : ∀ x, p.ex (fun e y => ‖(e : ℂ) • y - H y‖ ^ 2) x ≤ η ^ 2 / 2 * (‖x‖ ^ 2 + ev H x)
  out : ∀ k x, p.K k x ≠ 0 → 0 ≤ p.out k ∧ p.out k ≤ 1
  inv : ∀ 𝒦 : Submodule ℂ G, (∀ v ∈ 𝒦, H v ∈ 𝒦) → ∀ k, ∀ v ∈ 𝒦, p.K k v ∈ 𝒦
theorem rlz_div {H : G →ₗ[ℂ] G} {ν : ℝ} (hν : 0 < ν) (h : Pos H) (le : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2) :
    (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1† ∘ₗ (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1 = 1 ∧ Proj (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).2 ∧
    (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1† ∘ₗ (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).2 ∘ₗ (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1 = ((ν⁻¹ : ℝ) : ℂ) • H ∧
    (ν : ℂ) • ((ν⁻¹ : ℝ) : ℂ) • H = H := by
  obtain ⟨a, b, c⟩ := rlz_spec (h.smul (inv_pos.2 hν).le) fun x => by
    rw [ev_smul, ev_one, inv_mul_le_iff₀ hν]; exact le x
  exact ⟨a, b, c, by rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hν.ne', Complex.ofReal_one, one_smul]⟩
/-- The Dephase bound from the image of ι. -/
theorem dpU_ok {ν e0 η : ℝ} {n n' : ℕ} (R : ℕ) (P : DPar ν e0 η n n') {H : G →ₗ[ℂ] G} (h : Pos H)
    (lo : ∀ x, e0 * ‖x‖ ^ 2 ≤ ev H x) (le : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2) : DU H (2 * η + (3 / 4) ^ R) η (dpU ν n n' R H) := by
  have ν0 : 0 < ν := by linarith [P.ν2]
  obtain ⟨a, b, c, d⟩ := rlz_div ν0 h le
  obtain ⟨i, k⟩ := dph_after a b R P (fun v => by rw [← ev_smul, c, d]; exact lo v) (K := (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1)
    (x := fun _ => (1, 1)) fun σ v _ => by simp
  have n1 : ∀ v, ‖(rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1 v‖ ^ 2 = ‖v‖ ^ 2 := fun v => by rw [← ev_gram', a, ev_one]
  have e : ∀ v, ∑ i, ν * el (X_pos (ι := (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1) b).sym i
      * co (X_pos (ι := (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1) b).sym v i = ev H v := fun v => by
    simp only [mul_assoc, ← mul_sum]
    rw [← IsFn.ev _ (g := fun σ => σ) isFn_self v, ← ev_smul, c, d]
  have q : (ν : ℂ) • ((rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1† ∘ₗ (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).2 ∘ₗ (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1) = H := by
    rw [c, d]
  simp only [pln, norm_one, one_pow, one_mul, sub_add_cancel, n1, e, q, Prog.wt] at k
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun k x ne => dph_out ν0.le _ _ _ k.2 _ ne,
    fun 𝒦 hK k v hv => i 𝒦 (fun v hv => by rw [c]; exact 𝒦.smul_mem _ (hK v hv)) k.2 v hv⟩ <;>
    simp only [dpU, Prog.wt, Prog.ex_bind, Prog.ex_one]
  · exact (k x).1
  · refine (k x).2.1.trans (add_le_add ?_ le_rfl)
    rw [← e]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (co_nonneg _ _ _)
  · refine (k x).2.1.trans (add_le_add ?_ le_rfl)
    rw [← sum_co (X_pos (ι := (rlz (((ν⁻¹ : ℝ) : ℂ) • H)).1) b).sym]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (co_nonneg _ _ _) (min_le_right _ _)
  · exact (k x).2.2
theorem tstStd_near_ridge {τ : ℝ} (hτ : 0 < τ) {X : G →ₗ[ℂ] G} (h : Pos X) (k : X ≼ 1) (x : G) :
    ev (ridge τ X) x ≤ ev (tstStd τ X) x ∧ ev (tstStd τ X) x ≤ 1.0274 * ev (ridge τ X) x := by
  obtain ⟨a, b, c, d⟩ := tpar_spec hτ
  have e : Real.exp (-5) ≤ 0.00675 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), show Real.exp 5 = Real.exp 1 ^ 5 by
      rw [← Real.exp_nat_mul]; norm_num]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5)
  have t := tstX_ok hτ ⟨a, b, c, d.trans e, by norm_num⟩ h k x
  exact ⟨t.1, t.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) ((ridge_pos h hτ).nonneg x))⟩

/-- Δ = [[e, −2B†], [−2B, 4]]. -/
def Dm (e : ℝ) (B : E →ₗ[ℂ] G) : Pr E G →ₗ[ℂ] Pr E G where
  toFun ξ := pr ((e : ℂ) • ξ.fst - ((2 : ℝ) : ℂ) • B† ξ.snd) (((4 : ℝ) : ℂ) • ξ.snd - ((2 : ℝ) : ℂ) • B ξ.fst)
  map_add' x y := by
    rw [pr_add]; simp only [WithLp.add_fst, WithLp.add_snd, map_add, smul_add]; congr 1 <;> abel
  map_smul' c x := by
    rw [RingHom.id_apply, pr_smul c]
    simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, smul_sub, smul_comm c]
theorem Dm_ap (e : ℝ) (B : E →ₗ[ℂ] G) (ξ : Pr E G) : Dm e B ξ
    = pr ((e : ℂ) • ξ.fst - ((2 : ℝ) : ℂ) • B† ξ.snd) (((4 : ℝ) : ℂ) • ξ.snd - ((2 : ℝ) : ℂ) • B ξ.fst) := rfl
theorem Dm_sym (e : ℝ) (B : E →ₗ[ℂ] G) : (Dm e B).IsSymmetric := fun x y => by
  rw [show ⟪x, Dm e B y⟫_ℂ = ⟪pr x.fst x.snd, Dm e B y⟫_ℂ from rfl]
  simp only [Dm_ap, pr_inner, pr_fst, pr_snd, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, adjoint_inner_left, adjoint_inner_right]
  ring
theorem Dm_lift (e : ℝ) (B : E →ₗ[ℂ] G) (x : E) :
    Dm e B (pr x (((1 / 2 : ℝ) : ℂ) • B x)) = pr ((e : ℂ) • x - B† (B x)) 0 := by
  simp only [Dm_ap, pr_fst, pr_snd, map_smul, smul_smul, ← Complex.ofReal_mul]
  norm_num
theorem Dm_le {e L : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1) (L0 : 0 < L) {B : E →ₗ[ℂ] G} (h : ∀ x, ‖B x‖ ^ 2 ≤ L ^ 2 * ‖x‖ ^ 2)
    (ξ : Pr E G) : |ev (Dm e B) ξ| ≤ (2 * L + 4) * ‖ξ‖ ^ 2 := by
  have nξ : ‖ξ‖ ^ 2 = ‖ξ.fst‖ ^ 2 + ‖ξ.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have v : ev (Dm e B) ξ = e * ‖ξ.fst‖ ^ 2 + 4 * ‖ξ.snd‖ ^ 2 - 4 * (⟪B ξ.fst, ξ.snd⟫_ℂ).re := by
    rw [ev, show ⟪ξ, Dm e B ξ⟫_ℂ = ⟪pr ξ.fst ξ.snd, Dm e B ξ⟫_ℂ from rfl]
    simp only [Dm_ap, pr_inner, pr_fst, pr_snd, inner_sub_right, Complex.add_re, Complex.sub_re, re_smul_right, nsq,
      adjoint_inner_right, re_symm ξ.snd (B _)]
    ring
  have a := two_re (B ξ.fst) ξ.snd L0
  have b := two_re (B ξ.fst) (-ξ.snd) L0
  rw [inner_neg_right, Complex.neg_re, norm_neg] at b
  have c : ‖B ξ.fst‖ ^ 2 / L ≤ L * ‖ξ.fst‖ ^ 2 := by rw [div_le_iff₀ L0]; linarith [h ξ.fst]
  rw [v, nξ, abs_le]
  constructor <;> nlinarith [sq_nonneg ‖ξ.fst‖, sq_nonneg ‖ξ.snd‖]
theorem rateS_con {μ' s L : ℝ} {J : E →ₗ[ℂ] F} {Θ : F →ₗ[ℂ] F} {Δ : E →ₗ[ℂ] E} (L1 : 1 ≤ L) (m0 : 0 ≤ μ') (m1 : μ' ≤ 1)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (hJ : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2) (hΘ : Proj Θ) (hΔ : Δ.IsSymmetric)
    (h : ∀ x, |ev Δ x| ≤ L * ‖x‖ ^ 2) (ξ : Pr F E) : ‖rateS (μ' * s) μ' (L + 3) J Θ Δ ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have nξ : ‖ξ‖ ^ 2 = ‖ξ.fst‖ ^ 2 + ‖ξ.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have a1 : ‖Θ (J ξ.snd)‖ ^ 2 ≤ ‖ξ.snd‖ ^ 2 := (hΘ.le _).trans (hJ _)
  have a2 : ‖J† (Θ ξ.fst)‖ ^ 2 ≤ ‖ξ.fst‖ ^ 2 := by
    have := adj_bound one_pos.le (fun x => by rw [one_mul]; exact hJ x) (Θ ξ.fst)
    linarith [hΘ.le ξ.fst]
  have a3 := norm_of_ev hΔ h ξ.snd
  have t := two_re ((μ' : ℂ) • J† (Θ ξ.fst)) (Δ ξ.snd) (c := 1 / L) (by positivity)
  have g : (μ' * s) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg m0 s0) (mul_le_one₀ m1 s0 s1)
  have g' : μ' ^ 2 ≤ 1 := pow_le_one₀ m0 m1
  rw [rateS_ap, nsmul, pr_norm, pr_norm, nsmul, nsmul, nsub, norm_neg, inner_neg_left, Complex.neg_re, nsmul, nξ,
    inv_pow, inv_mul_le_iff₀ (by positivity)]
  rw [nsmul, div_div_eq_mul_div, div_one] at t
  set x := ‖ξ.fst‖ ^ 2
  set y := ‖ξ.snd‖ ^ 2
  have x0 : 0 ≤ x := by positivity
  have y0 : 0 ≤ y := by positivity
  have b1 : (μ' * s) ^ 2 * x ≤ 1 * x := by gcongr
  have b2 : (μ' * s) ^ 2 * ‖Θ (J ξ.snd)‖ ^ 2 ≤ 1 * y := by gcongr
  have b3 : μ' ^ 2 * ‖J† (Θ ξ.fst)‖ ^ 2 ≤ 1 * x := by gcongr
  have b4 : μ' ^ 2 * ‖J† (Θ ξ.fst)‖ ^ 2 * L ≤ 1 * x * L := by gcongr
  have b5 : 1 / L * ‖Δ ξ.snd‖ ^ 2 ≤ L * y := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; nlinarith
  have L0 : 0 ≤ L := by linarith
  nlinarith [mul_nonneg L0 x0, mul_nonneg L0 y0, mul_nonneg (mul_nonneg L0 L0) x0]
/-- a(ψ)/√5, a(ψ) = (2ψ, ψ, 0). -/
def avec : F →ₗ[ℂ] Pr F (Pr F E) where
  toFun y := (((√5)⁻¹ : ℝ) : ℂ) • pr (y + y) (pr y 0)
  map_add' x y := by rw [← smul_add, pr_add, pr_add, add_zero, add_add_add_comm]
  map_smul' c x := by rw [RingHom.id_apply, smul_comm c, pr_smul c, pr_smul c, smul_add, smul_zero]
theorem ev_avec (T : Pr F (Pr F E) →ₗ[ℂ] Pr F (Pr F E)) (y : F) : ev T (pr (y + y) (pr y 0)) = 5 * ev (avec† ∘ₗ T ∘ₗ avec) y := by
  rw [ev_conj, show (avec y : Pr F (Pr F E)) = (((√5)⁻¹ : ℝ) : ℂ) • pr (y + y) (pr y 0) from rfl, ev_vsmul, inv_pow,
    Real.sq_sqrt (by norm_num)]
  ring
theorem avec_eff (τ : ℝ) (X : Pr F (Pr F E) →ₗ[ℂ] Pr F (Pr F E)) : avec† ∘ₗ tstStd τ X ∘ₗ avec ≼ 1 := fun y => by
  have := tstStd_eff τ X (pr (y + y) (pr y 0))
  rw [ev_avec, pr_norm, pr_norm, nadd, nsq, norm_zero] at this
  rw [ev_one]; linarith

section rate
variable {μ' s ν'' : ℝ} {J : E →ₗ[ℂ] F} {Θ : F →ₗ[ℂ] F} {Δ : E →ₗ[ℂ] E} (hμ : 0 < μ') (hs : 0 < s) (hν : 0 < ν'')
include hμ hs hν
theorem lowerU (hΘ : Proj Θ) (hΔ : Δ.IsSymmetric) {χ0 ϱ0 : E} {ψ ψ' : F} (hψ : Θ (J χ0) = ψ) (h' : Θ ψ' = ψ')
    (row : Δ χ0 = (μ' : ℂ) • J† (ψ + ψ') + ϱ0) :
    4 * ‖ψ‖ ^ 2 - ‖ψ'‖ ^ 2 - s ^ 2 * ‖χ0‖ ^ 2 - ‖ϱ0‖ ^ 2 / (μ' * s) ^ 2 ≤
      ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) (rateS (μ' * s) μ' ν'' J Θ Δ ∘ₗ (rateS (μ' * s) μ' ν'' J Θ Δ)†))
        (pr (ψ + ψ) (pr ψ 0)) := by
  have e : (rateS (μ' * s) μ' ν'' J Θ Δ)† (pr ψ (pr (ψ + ψ') ((s : ℂ) • χ0))) = pr 0 (((-(s / ν'') : ℝ) : ℂ) • ϱ0) := by
    refine ext_inner_right ℂ fun ξ => ?_
    have a1 : ⟪χ0, J† (Θ ξ.fst)⟫_ℂ = ⟪ψ, ξ.fst⟫_ℂ := by rw [adjoint_inner_right, ← hΘ.sym, hψ]
    have a2 : ⟪ψ + ψ', Θ (J ξ.snd)⟫_ℂ = ⟪J† (ψ + ψ'), ξ.snd⟫_ℂ := by
      rw [adjoint_inner_left, ← hΘ.sym, map_add, h', ← hψ, hΘ.ap]
    have a3 : ⟪χ0, Δ ξ.snd⟫_ℂ = μ' * ⟪J† (ψ + ψ'), ξ.snd⟫_ℂ + ⟪ϱ0, ξ.snd⟫_ℂ := by
      rw [← hΔ, row, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    rw [adjoint_inner_left, rateS_ap, inner_smul_right]
    simp only [pr_inner, pr_fst, pr_snd, inner_smul_right, inner_smul_left, inner_sub_right, inner_neg_right,
      Complex.conj_ofReal, a1, a2, a3, inner_zero_left]
    push_cast; ring
  have h := ridge_dual (Pos.gram (rateS (μ' * s) μ' ν'' J Θ Δ)) (τ := (μ' * s ^ 2 / ν'') ^ 2) (by positivity)
    (pr (ψ + ψ) (pr ψ 0)) (pr ψ (pr (ψ + ψ') ((s : ℂ) • χ0)))
  rw [ev_gram, e] at h
  simp only [pr_inner, pr_norm, nsmul, pr_fst, pr_snd, inner_zero_right, add_zero, inner_add_left, inner_add_right,
    Complex.add_re, nsq, norm_zero, nadd, re_symm ψ' ψ] at h
  refine le_trans (le_of_eq ?_) h
  field_simp; ring
theorem upperU {χ ϱ : E} {u : F} (hu : Θ u = u) (row : Δ χ = (μ' : ℂ) • J† u + ϱ) :
    ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) (rateS (μ' * s) μ' ν'' J Θ Δ ∘ₗ (rateS (μ' * s) μ' ν'' J Θ Δ)†)) (pr (u + u) (pr u 0))
      ≤ (2 + s ^ 2) * ‖u‖ ^ 2 + 2 * (⟪u, Θ (J χ)⟫_ℂ).re + ‖Θ (J χ)‖ ^ 2 + s ^ 2 * ‖χ‖ ^ 2 + ‖ϱ‖ ^ 2 / (μ' * s) ^ 2 := by
  have c1 : (μ' : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have c2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have c3 : (ν'' : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have e : pr (u + u) (pr u 0) - rateS (μ' * s) μ' ν'' J Θ Δ (((ν'' / (μ' * s) : ℝ) : ℂ) • pr u (-χ))
      = pr u (pr (u + Θ (J χ)) (((-(μ' * s)⁻¹ : ℝ) : ℂ) • ϱ)) := by
    rw [map_smul, rateS_ap]
    simp only [pr_smul, pr_sub, pr_fst, pr_snd, map_neg, hu, row]
    push_cast
    congr 1
    · match_scalars; field_simp; ring
    · congr 1 <;> match_scalars <;> field_simp <;> ring
  have h := ridge_le (Pos.gram (rateS (μ' * s) μ' ν'' J Θ Δ)) (τ := (μ' * s ^ 2 / ν'') ^ 2) (by positivity) _
    (fun _ => le_rfl) (pr (u + u) (pr u 0)) (((ν'' / (μ' * s) : ℝ) : ℂ) • pr u (-χ))
  rw [e, nsmul, pr_norm, pr_norm, pr_norm, nsmul, norm_neg, nadd] at h
  refine h.trans (le_of_eq ?_)
  field_simp; ring
end rate

section place
variable {Pl Vv : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] (p : Pl)
/-- The part of the box term that acts on the box: Θ ⊗ |⊥⟩⟨⊥| and the coupling. -/
def bx (J : E →ₗ[ℂ] F) (Θ : Vv → F →ₗ[ℂ] F) : Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E :=
  amp (J† ∘ₗ (∑ m, Θ m) ∘ₗ J) * mv p none none + cpl p J Θ
variable {J : E →ₗ[ℂ] F} {Θ : Vv → F →ₗ[ℂ] F}
theorem bx_comm {p' : Pl} (ne : p' ≠ p) (a b : Option Vv) : Commute (mv p' a b) (bx p J Θ) :=
  Commute.add_right (Commute.mul_right (LinearMap.ext fun ξ => mv_amp p' a b _ ξ) (mv_comm ne _ _ _ _)) (cpl_comm p ne a b)
theorem bx_bot (Ξ : Reg (Bx Pl Vv) E) : mv p none none (bx p J Θ Ξ) = (amp J)† (psi p J Θ Ξ + psi' p J Θ Ξ) := by
  rw [bx, LinearMap.add_apply, map_add, row_bot, Module.End.mul_apply, mv_amp, mv_mv, if_pos rfl, map_add, adj_amp]; rfl
variable (h : Orth Θ)
include h
theorem bx_sym : (bx p J Θ).IsSymmetric := IsSymmetric.add (fun x y => by
  rw [Module.End.mul_apply, Module.End.mul_apply, amp_sym (sym_conj J (h.sum univ).sym), mv_inner, mv_amp]) (cpl_sym p h)
theorem bx_val (Ξ : Reg (Bx Pl Vv) E) (m : Vv) : mv p none (some m) (bx p J Θ Ξ) = (amp J)† (amp (Θ m) (psi p J Θ Ξ)) := by
  rw [bx, LinearMap.add_apply, map_add, row_val p h, Module.End.mul_apply, mv_amp, mv_mv, if_neg (by simp), map_zero, zero_add]
theorem ev_bx (Ξ : Reg (Bx Pl Vv) E) : ev (bx p J Θ) Ξ = ‖psi p J Θ Ξ‖ ^ 2 + ev (cpl p J Θ) Ξ := by
  rw [bx, ev_add, psi, ← (tot_proj h).ev_eq, ← ev_conj, adj_amp]
  congr 1
  rw [ev, ev, Module.End.mul_apply, mv_inner]
  congr 2
  exact ((mv_amp p none none (J† ∘ₗ (∑ m, Θ m) ∘ₗ J) _).trans (by rw [mv_mv, if_pos rfl])).symm
theorem bx_range (Ξ : Reg (Bx Pl Vv) E) : -ev (amp (J† ∘ₗ (∑ m, Θ m) ∘ₗ J)) Ξ ≤ ev (bx p J Θ) Ξ ∧
    ev (bx p J Θ) Ξ ≤ 2 * ev (amp (J† ∘ₗ (∑ m, Θ m) ∘ₗ J)) Ξ := by
  have a := cpl_abs p (J := J) h Ξ
  have b := psi'_le p (J := J) h Ξ
  rw [ev_bx p h, ev_tot p h]
  constructor <;> linarith [a.1, a.2, sq_nonneg ‖psi p J Θ Ξ‖, sq_nonneg ‖psi' p J Θ Ξ‖]
/-- The rate step at one place, for one history. -/
theorem placeU {μ' s ν'' e : ℝ} (hμ : 0 < μ') (hs : 0 < s) (hν : 0 < ν'') (s1 : s ^ 2 ≤ 0.0027)
    {B : Reg (Bx Pl Vv) E →ₗ[ℂ] G} (cB : ∀ a b, Commute (mv p a b) (B† ∘ₗ B)) {Ξ ϱ : Reg (Bx Pl Vv) E}
    (hϱ : (e : ℂ) • Ξ - (B† ∘ₗ B) Ξ = (μ' : ℂ) • bx p J Θ Ξ + ϱ) {Ft X : Pr _ _ →ₗ[ℂ] Pr _ _}
    (hX : X = rateS (μ' * s) μ' ν'' (amp J ∘ₗ pin†) (amp (∑ m, Θ m)) (Dm e B)
      ∘ₗ (rateS (μ' * s) μ' ν'' (amp J ∘ₗ pin†) (amp (∑ m, Θ m)) (Dm e B))†)
    (hF : ∀ x, ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) X) x ≤ ev Ft x ∧
      ev Ft x ≤ 1.0274 * ev (ridge ((μ' * s ^ 2 / ν'') ^ 2) X) x) :
    4.89 * ‖psi p J Θ Ξ‖ ^ 2 ≤ 2 * ev (amp (J† ∘ₗ (∑ m, Θ m) ∘ₗ J)) Ξ + ev (bx p J Θ) Ξ
      + (s ^ 2 * (‖Ξ‖ ^ 2 + ev (B† ∘ₗ B) Ξ / 4) + ‖ϱ‖ ^ 2 / (μ' * s) ^ 2)
      + 5 / 1.0274 * (ev (avec† ∘ₗ Ft ∘ₗ avec) (psi p J Θ Ξ) - ∑ m, ev (avec† ∘ₗ Ft ∘ₗ avec) (amp (Θ m) (psi p J Θ Ξ))) := by
  subst hX
  have row : ∀ b u, mv p none b (bx p J Θ Ξ) = (amp J)† u → Dm e B (pr (mv p none b Ξ) (((1 / 2 : ℝ) : ℂ) • B (mv p none b Ξ)))
      = (μ' : ℂ) • (amp J ∘ₗ (pin : _ →ₗ[ℂ] Pr _ G)†)† u + pr (mv p none b ϱ) 0 := fun b u k => by
    rw [Dm_lift, adjoint_comp, adjoint_adjoint, comp_apply, ← k, show ∀ y, (pin : _ →ₗ[ℂ] Pr _ G) y = pr y 0 from fun _ => rfl,
      pr_smul, pr_add, smul_zero, add_zero, ← map_smul (mv p none b), ← map_smul (mv p none b), ← map_add, ← hϱ, map_sub]
    exact congrArg (fun y => pr (_ - y) 0) (LinearMap.congr_fun (cB none b) Ξ).symm
  have lo := (lowerU hμ hs hν (tot_proj h) (Dm_sym e B) (ψ := psi p J Θ Ξ) (by rw [comp_apply, pin_adj]; rfl)
    (psi'_fix p h Ξ) (row none _ (bx_bot p Ξ))).trans (hF _).1
  have up := Finset.sum_le_sum fun m (_ : m ∈ univ) => (hF _).2.trans (mul_le_mul_of_nonneg_left
    (upperU hμ hs hν (amp_absorb h m (psi p J Θ Ξ)) (row (some m) _ (bx_val p h Ξ m))) (by norm_num))
  have n1 := mv_norm p none Ξ
  have n2 := mv_norm p none ϱ
  have n3 : ∑ b, ‖B (mv p none b Ξ)‖ ^ 2 = ev (B† ∘ₗ B) Ξ := by
    rw [ev, mv_parse p none, Complex.re_sum]
    exact sum_congr rfl fun b _ => by
      rw [show mv p none b ((B† ∘ₗ B) Ξ) = (B† ∘ₗ B) (mv p none b Ξ) from LinearMap.congr_fun (cB none b) Ξ, ← ev_gram']; rfl
  rw [Fintype.sum_option] at n1 n2 n3
  have a1 := (amp_orth h).sum_le univ (psi p J Θ Ξ)
  have b1 := psi'_le p (J := J) h Ξ
  have c1 : ∑ m, (⟪amp (Θ m) (psi p J Θ Ξ), amp (∑ m, Θ m) (amp J (mv p none (some m) Ξ))⟫_ℂ).re
      = (⟪psi p J Θ Ξ, psi' p J Θ Ξ⟫_ℂ).re := by
    rw [psi', inner_sum, Complex.re_sum]
    exact sum_congr rfl fun m _ => by rw [← (tot_proj h).sym, amp_absorb h, amp_sym (h.proj m).sym]
  simp only [ev_avec, comp_apply, pin_adj, pr_norm, nsmul, norm_zero, zero_pow two_ne_zero, add_zero, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_div, c1] at lo up
  rw [ev_bx p h, ev_cpl p h, ev_tot p h, ← n1, ← n2, ← n3, add_div]
  have q1 := mul_le_mul (show 2 + s ^ 2 ≤ 2.0027 by linarith) a1 (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have q2 : 0 ≤ s ^ 2 * (‖mv p none none Ξ‖ ^ 2 + (1 / 2) ^ 2 * ‖B (mv p none none Ξ)‖ ^ 2) := by positivity
  have q3 : 0 ≤ ‖mv p none none ϱ‖ ^ 2 / (μ' * s) ^ 2 := by positivity
  rw [add_div]
  linarith [sq_nonneg ‖psi p J Θ Ξ‖, sq_nonneg ‖psi' p J Θ Ξ‖]
end place

open Classical Supply
variable {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  (S : Supply E F Ω Pl Vv) (ch : Chains Pl Vv Str Dg)
/-- End of the first stage on Ξ: measure the place p (leaving √μ ψ) and the first l links; B is link l;
the second stage accepts with T p. -/
def lastU (l : ℕ) (μ : ℝ) (tb : Bx Pl Vv) (T : Pl → Reg (Bx Pl Vv) F →ₗ[ℂ] Reg (Bx Pl Vv) F) :
    Game (Reg (Bx Pl Vv) E) (Reg (Bx Pl Vv) F) Str Dg :=
  Prog.meas (fun x : Pl × (Fin l → Str) =>
    { dig := ch.dig x.1 l x.2
      B := fun a => ∑ m ∈ univ.filter fun m => ch.lk m l = a, amp (S.Th μ tb x.1 m)
      T := T x.1 })
    fun x => if x.1 ∈ S.pl ∧ l < ch.len x.1 then ((√μ : ℝ) : ℂ) •
      ((∑ m ∈ univ.filter fun m => pf ch.lk l m = x.2, amp (S.Th μ tb x.1 m)) ∘ₗ amp S.J ∘ₗ mv x.1 none none) else 0
variable {S ch} {h : ℕ → Str → Dg} {k : ℕ}
theorem lastU_valid (hc : S.IsChains ch h k) (l : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (tb : Bx Pl Vv)
    {T : Pl → Reg (Bx Pl Vv) F →ₗ[ℂ] Reg (Bx Pl Vv) F} (t0 : ∀ p, Pos (T p)) (t1 : ∀ p, T p ≼ 1) :
    Game.Valid (h l) (lastU S ch l μ tb T) := by
  constructor
  · intro Ξ
    refine le_trans ?_ (S.stage_weight hμ tb Ξ)
    rw [Prog.wt, lastU, Prog.ex_meas, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.univ_inter S.pl,
      ← Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases a : p ∈ S.pl ∧ l < ch.len p
    · simp only [if_pos a, if_pos a.1, LinearMap.smul_apply, nsmul, Real.sq_sqrt hμ, sum_Th, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((((amp_orth (S.Th_orth μ tb p)).fib (pf ch.lk l)).sum_le _ _).trans
        (le_add_of_nonneg_right (sq_nonneg _))) hμ
    · simp only [if_neg a, LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
      split_ifs <;> positivity
  · rintro ⟨p, w⟩ Ξ
    have o := amp_orth (ι := Bx Pl Vv) (S.Th_orth μ tb p)
    refine ⟨o.fib fun m => ch.lk m l, ?_, t0 p, t1 p⟩
    · show ∑ a ∈ univ.filter fun a => h l a = ch.dig p l w,
        (∑ m ∈ univ.filter fun m => ch.lk m l = a, amp (S.Th μ tb p m)) ((if p ∈ S.pl ∧ l < ch.len p then ((√μ : ℝ) : ℂ) •
          ((∑ m ∈ univ.filter fun m => pf ch.lk l m = w, amp (S.Th μ tb p m)) ∘ₗ amp S.J ∘ₗ mv p none none) else 0) Ξ)
        = (if p ∈ S.pl ∧ l < ch.len p then ((√μ : ℝ) : ℂ) •
          ((∑ m ∈ univ.filter fun m => pf ch.lk l m = w, amp (S.Th μ tb p m)) ∘ₗ amp S.J ∘ₗ mv p none none) else 0) Ξ
      split_ifs with a
      swap; · simp
      rw [← LinearMap.sum_apply, Finset.sum_fiberwise_eq_sum_filter univ _ (fun m => ch.lk m l), LinearMap.smul_apply, map_smul, comp_apply,
        ← Module.End.mul_apply, o.mul_sum]
      congr 2
      refine Finset.sum_subset inter_subset_right fun m hm hn => ?_
      by_contra ne
      obtain ⟨ω, hω, op, rfl⟩ := S.Th_support (μ := μ) (tb := tb) (p := p) (m := m) fun z => ne (by rw [z]; rfl)
      exact hn (mem_inter.2 ⟨by simpa [← (mem_filter.1 hm).2] using hc.link ω hω p op l a.2, hm⟩)
theorem lastU_diff (hc : S.IsChains ch h k) {μ : ℝ} (hμ : 0 ≤ μ) (tb : Bx Pl Vv)
    (T : Pl → Reg (Bx Pl Vv) F →ₗ[ℂ] Reg (Bx Pl Vv) F) (Ξ : Reg (Bx Pl Vv) E) :
    μ * ∑ p ∈ S.pl, (ev (T p) (psi p S.J (S.Th μ tb p) Ξ) - ∑ m, ev (T p) (amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ)))
    = ∑ l ∈ range k, Game.diff (lastU S ch l μ tb T) Ξ := by
  simp only [Game.diff, lastU, Prog.ex_meas, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_subset (subset_univ S.pl) fun p _ hp => by simp [hp]]
  refine Finset.sum_congr rfl fun p hp => ?_
  have o := amp_orth (ι := Bx Pl Vv) (S.Th_orth μ tb p)
  have t := link_tele ch.lk (T := fun y => ev (T p) y) (ev_zero' _)
    (fun m => amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ)) (ch.len p) fun m m' a a' q => by
      obtain ⟨ω, hω, op, rfl⟩ := S.Th_support (μ := μ) (tb := tb) (p := p) (m := m) fun z => a (by rw [z]; rfl)
      obtain ⟨ω', hω', op', rfl⟩ := S.Th_support (μ := μ) (tb := tb) (p := p) (m := m') fun z => a' (by rw [z]; rfl)
      exact hc.inj ω hω ω' hω' p op op' fun l hl => congrFun q ⟨l, hl⟩
  rw [(S.sum_psi μ tb p Ξ).1] at t
  rw [t, Finset.mul_sum, ← Finset.sum_subset (range_subset_range.2 (hc.len p hp)) fun l _ hl => by
    simp [mt mem_range.2 hl]]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [if_pos (And.intro hp (mem_range.1 hl)), LinearMap.smul_apply, map_smul, ev_vsmul, Real.sq_sqrt hμ, sum_Th,
    ← Finset.mul_sum, ← mul_sub, ← Module.End.mul_apply, o.mul_sum, ← Finset.filter_and]
  simp only [LinearMap.sum_apply]

end QueryEngine
