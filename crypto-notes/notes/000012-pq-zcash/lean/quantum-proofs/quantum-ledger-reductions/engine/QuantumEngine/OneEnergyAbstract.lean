import QuantumEngine.AbstractBlockTheorem
/-! One energy, the cover and the start, abstractly. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
def pfst : Pr E F →ₗ[ℂ] E where
  toFun x := x.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def psnd : Pr E F →ₗ[ℂ] F where
  toFun x := x.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem pr_sq (x : Pr E F) : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
theorem pfst_adj (x : E) : (pfst : Pr E F →ₗ[ℂ] E)† x = pr x 0 := ext_inner_right ℂ fun v => by
  rw [adjoint_inner_left, pr_inner, inner_zero_left, add_zero]; rfl
/-- The data of the energy for one label: Π, the isometries ι_i on its image, the projectors P_i, X₀ = ι₀†Y₀ι₀. -/
structure Nest (E F I : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  Pi : E →ₗ[ℂ] E
  ι : I → E →ₗ[ℂ] F
  P : I → F →ₗ[ℂ] F
  X0 : E →ₗ[ℂ] E
  (ν e0 : ℝ)
  (c G : I → ℝ)
namespace Nest
variable {I : Type} [Fintype I] (N : Nest E F I)
/-- 𝓔 = {(χ, v) : Πχ = χ, ι_i† v_i = c_i χ}. -/
def sp : Submodule ℂ (Pr E (Reg I F)) where
  carrier := {x | N.Pi x.fst = x.fst ∧ ∀ i, (N.ι i)† (x.snd i) = (N.c i : ℂ) • x.fst}
  add_mem' a b := ⟨by rw [WithLp.add_fst, map_add, a.1, b.1], fun i => by
    rw [WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, map_add, a.2, b.2, smul_add]⟩
  zero_mem' := ⟨map_zero _, fun i => (map_zero _).trans (smul_zero _).symm⟩
  smul_mem' r _ a := ⟨by rw [WithLp.smul_fst, map_smul, a.1], fun i => by
    rw [WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, map_smul, a.2, smul_comm]⟩
def prj : Pr E (Reg I F) →ₗ[ℂ] Pr E (Reg I F) := N.sp.starProjection
def form : Pr E (Reg I F) →ₗ[ℂ] Pr E (Reg I F) := (N.ν : ℂ) • (pfst† ∘ₗ N.X0 ∘ₗ pfst)
  + psnd† ∘ₗ blk (fun i => (N.ν : ℂ) • (1 - N.P i) + (N.G i : ℂ) • 1) ∘ₗ psnd
/-- The energy: the form compressed to 𝓔, plus e₀. -/
def H : Pr E (Reg I F) →ₗ[ℂ] Pr E (Reg I F) := N.prj * N.form * N.prj + (N.e0 : ℂ) • 1
/-- The component χ. -/
def J : Pr E (Reg I F) →ₗ[ℂ] E := pfst ∘ₗ N.prj
/-- jχ ∝ (χ, c_i ι_i χ). -/
def j (χ : E) : Pr E (Reg I F) := (((√(1 + ∑ i, N.c i ^ 2))⁻¹ : ℝ) : ℂ) • pr χ (WithLp.toLp 2 fun i => (N.c i : ℂ) • N.ι i χ)
structure Hyp (Gm : ℝ) : Prop where
  proj : Proj N.Pi
  gram : ∀ i, (N.ι i)† ∘ₗ N.ι i = N.Pi
  sup : ∀ i, N.ι i ∘ₗ N.Pi = N.ι i
  pP : ∀ i, Proj (N.P i)
  pos : Pos N.X0
  le : N.X0 ≼ 1
  ν0 : 0 < N.ν
  e0 : 0 ≤ N.e0
  c0 : ∀ i, 0 ≤ N.c i
  G1 : ∀ i, 1 ≤ N.G i
  Gm0 : 0 ≤ Gm
  Gm : ∀ i, N.G i ≤ Gm
theorem prj_mem (x) : N.prj x ∈ N.sp := N.sp.starProjection_apply_mem x
variable {N}
theorem prj_fix {x} (h : x ∈ N.sp) : N.prj x = x := Submodule.starProjection_eq_self_iff.2 h
theorem prj_proj : Proj N.prj := ⟨N.sp.starProjection_isSymmetric, LinearMap.ext fun x => prj_fix (N.prj_mem x)⟩
theorem J_mem {x} (h : x ∈ N.sp) : N.J x = x.fst := by rw [J, comp_apply, prj_fix h]; rfl
theorem J_le (x) : ‖N.J x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  le_trans (by rw [pr_sq]; exact le_add_of_nonneg_right (sq_nonneg _)) ((prj_proj (N := N)).le x)
theorem J_adj (y : E) : N.J† y ∈ N.sp := by rw [J, adjoint_comp, comp_apply, sym_adj (prj_proj (N := N)).sym]; exact N.prj_mem _
theorem H_mem {x} (h : x ∈ N.sp) : N.H x ∈ N.sp := N.sp.add_mem (N.prj_mem _) (N.sp.smul_mem _ h)
theorem ev_H (x) : ev N.H x = ev N.form (N.prj x) + N.e0 * ‖x‖ ^ 2 := by
  rw [H, ev_add, ev_sandwich (prj_proj (N := N)).sym, ev_smul, ev_one]
variable {Gm : ℝ} (h : N.Hyp Gm)
include h
theorem Hyp.ev_form (x) : ev N.form x
    = N.ν * ev N.X0 x.fst + ∑ i, (N.ν * ‖(1 - N.P i) (x.snd i)‖ ^ 2 + N.G i * ‖x.snd i‖ ^ 2) := by
  simp only [form, ev_add, ev_smul, ev_conj, ev_blk, ev_one, fun i => (h.pP i).compl.ev_eq]; rfl
theorem Hyp.form_pos : Pos N.form := ((h.pos.conj _).smul h.ν0.le).add (Pos.conj _ ⟨blk_sym fun i =>
  (sym_rsmul (h.pP i).compl.sym _).add (sym_rsmul sym_one _), fun x => by
    rw [ev_blk]
    exact sum_nonneg fun i _ => (((h.pP i).compl.pos.smul h.ν0.le).add
      (Proj.one.pos.smul (zero_le_one.trans (h.G1 i)))).nonneg _⟩)
theorem Hyp.H_range : Pos N.H ∧ (∀ x, N.e0 * ‖x‖ ^ 2 ≤ ev N.H x) ∧ ∀ x, ev N.H x ≤ (N.ν + Gm + N.e0) * ‖x‖ ^ 2 := by
  refine ⟨(h.form_pos.sandwich (prj_proj (N := N)).sym).add (Proj.one.pos.smul h.e0),
    fun x => by rw [ev_H]; exact le_add_of_nonneg_left (h.form_pos.nonneg _), fun x => ?_⟩
  rw [ev_H, add_mul _ N.e0]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left ((prj_proj (N := N)).le x) (add_nonneg h.ν0.le h.Gm0))) le_rfl
  rw [h.ev_form, pr_sq, mul_add, reg_norm, mul_sum]
  refine add_le_add (mul_le_mul (le_add_of_nonneg_right h.Gm0) ((h.le _).trans_eq (ev_one _)) (h.pos.nonneg _)
    (add_nonneg h.ν0.le h.Gm0)) (sum_le_sum fun i _ => ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((h.pP i).compl.le _) h.ν0.le) (mul_le_mul_of_nonneg_right (h.Gm i) (sq_nonneg _))
theorem Hyp.ι_norm (i : I) (y : E) : ‖N.ι i y‖ ^ 2 = ‖N.Pi y‖ ^ 2 := by rw [← ev_gram', h.gram, h.proj.ev_eq]
theorem Hyp.ι_le (i : I) (y : E) : ‖N.ι i y‖ ≤ ‖y‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((h.ι_norm i y).trans_le (h.proj.le y))
theorem Hyp.round {x} (m : x ∈ N.sp) (i : I) {R : E →ₗ[ℂ] E} (hR : Proj R) {ε β : ℝ} (ε0 : 0 ≤ ε) (β0 : 0 ≤ β)
    (α1 : 1 < N.c i ^ 2 * N.ν) (b : ‖N.P i (N.ι i (R x.fst))‖ ≤ √ε * ‖R x.fst‖ + β) :
    ‖R x.fst‖ ^ 2 ≤ N.ν * ‖(1 - N.P i) (x.snd i)‖ ^ 2 + N.ν * ε / (N.c i ^ 2 * N.ν - 1) * ‖x.snd i‖ ^ 2
      + 2 * β * ‖x.snd i‖ / N.c i := by
  have c0 : 0 < N.c i := (h.c0 i).lt_of_ne fun e => by rw [← e] at α1; norm_num at α1
  have ν0 := h.ν0
  have e : N.c i * ‖R x.fst‖ ^ 2 = (⟪N.ι i (R x.fst), (1 - N.P i) (x.snd i)⟫_ℂ).re
      + (⟪N.P i (N.ι i (R x.fst)), x.snd i⟫_ℂ).re := by
    rw [(h.pP i).sym, ← Complex.add_re, ← inner_add_right, LinearMap.sub_apply, sub_add_cancel, Module.End.one_apply,
      ← adjoint_inner_right, m.2, re_smul_right, ← hR.ev_eq, ev, hR.sym]
  have a1 := (re_le (N.ι i (R x.fst)) ((1 - N.P i) (x.snd i))).trans (mul_le_mul_of_nonneg_right (h.ι_le i _) (norm_nonneg _))
  have a2 := (re_le _ (x.snd i)).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  have q := Real.sq_sqrt ε0
  generalize ‖R x.fst‖ = s at *
  generalize ‖(1 - N.P i) (x.snd i)‖ = a at *
  generalize ‖x.snd i‖ = w at *
  generalize √ε = r at *
  generalize N.c i = c at *
  subst q
  have k1 : (c * s) ^ 2 ≤ (a + r * w) ^ 2 + 2 * (c * β * w) := by
    nlinarith [mul_le_mul_of_nonneg_left (e.trans_le (add_le_add a1 a2)) c0.le, sq_nonneg (c * s - (a + r * w))]
  have d0 : 0 < c ^ 2 * N.ν - 1 := sub_pos.2 α1
  have k2 : 0 ≤ ((c ^ 2 * N.ν - 1) * a - r * w) ^ 2 / (c ^ 2 * N.ν - 1) := by positivity
  refine le_of_mul_le_mul_left (a := c ^ 2) ((mul_pow _ _ _).ge.trans (k1.trans ((le_add_of_nonneg_right k2).trans_eq ?_)))
    (by positivity)
  field_simp; ring
/-- The cover, the analytic half.  R_i are projectors with ‖P_i ι_i R_i χ‖ ≤ √ε_i ‖R_i χ‖, with the read's terms at i₀. -/
theorem Hyp.cover {x} (m : x ∈ N.sp) (s : Finset I) (rd : I → Prop) (one : ∀ i j, rd i → rd j → i = j)
    {R : I → E →ₗ[ℂ] E} (hR : ∀ i, Proj (R i)) {ε : I → ℝ} (ε0 : ∀ i, 0 ≤ ε i) {κ : ℝ} (κ0 : 0 ≤ κ) (hκ : κ * √N.ν ≤ N.e0)
    (α1 : ∀ i ∈ s, 1 < N.c i ^ 2 * N.ν)
    (G : ∀ i ∈ s, 1 + N.ν * ε i / (N.c i ^ 2 * N.ν - 1) + (if rd i then 1 / (N.c i ^ 2 * N.ν) else 0) ≤ N.G i)
    (b : ∀ i ∈ s, ‖N.P i (N.ι i (R i x.fst))‖
      ≤ √(ε i) * ‖R i x.fst‖ + if rd i then √(ev N.X0 x.fst) + κ * ‖x.fst‖ else 0) :
    ∑ i ∈ s, ‖R i x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 ≤ ev N.H x := by
  have ν0 := h.ν0
  have e0 := h.e0
  have X0 := h.pos.nonneg x.fst
  have k : ∀ i, (if i ∈ s then ‖R i x.fst‖ ^ 2 else 0) + ‖x.snd i‖ ^ 2
      ≤ (N.ν * ‖(1 - N.P i) (x.snd i)‖ ^ 2 + N.G i * ‖x.snd i‖ ^ 2) + N.e0 * ‖x.snd i‖ ^ 2
        + if rd i then N.ν * ev N.X0 x.fst + N.e0 * ‖x.fst‖ ^ 2 else 0 := fun i => by
    have z1 : 0 ≤ N.e0 * ‖x.snd i‖ ^ 2 := by positivity
    by_cases a : i ∈ s
    swap
    · have z2 : 0 ≤ N.ν * ‖(1 - N.P i) (x.snd i)‖ ^ 2 := by positivity
      have z3 : 0 ≤ if rd i then N.ν * ev N.X0 x.fst + N.e0 * ‖x.fst‖ ^ 2 else 0 := by split_ifs <;> positivity
      rw [if_neg a]; linarith [mul_le_mul_of_nonneg_right (h.G1 i) (sq_nonneg ‖x.snd i‖)]
    have r := h.round m i (hR i) (ε0 i) (by split_ifs <;> positivity) (α1 i a) (b i a)
    have g := mul_le_mul_of_nonneg_right (G i a) (sq_nonneg ‖x.snd i‖)
    rw [if_pos a]
    split_ifs at r g ⊢
    · have α := α1 i a
      have c0 : 0 < N.c i := (h.c0 i).lt_of_ne fun e => by rw [← e] at α; norm_num at α
      have t1 : 0 ≤ (N.c i * N.ν * √(ev N.X0 x.fst) - ‖x.snd i‖) ^ 2 / (N.c i ^ 2 * N.ν) := by positivity
      have t2 : (N.c i * N.ν * √(ev N.X0 x.fst) - ‖x.snd i‖) ^ 2 / (N.c i ^ 2 * N.ν) = N.ν * √(ev N.X0 x.fst) ^ 2
          + 1 / (N.c i ^ 2 * N.ν) * ‖x.snd i‖ ^ 2 - 2 * √(ev N.X0 x.fst) * ‖x.snd i‖ / N.c i := by field_simp; ring
      have t3 : κ / N.c i ≤ N.e0 := by
        refine le_trans ?_ hκ
        rw [div_le_iff₀ c0, mul_assoc]
        refine le_mul_of_one_le_right κ0 (abs_le_of_sq_le_sq' ?_ (by positivity)).2
        rw [mul_pow, Real.sq_sqrt ν0.le]; linarith
      have t4 := mul_le_mul t3 (two_mul_le_add_sq ‖x.fst‖ ‖x.snd i‖) (by positivity) e0
      rw [t2, Real.sq_sqrt X0] at t1
      rw [show 2 * (√(ev N.X0 x.fst) + κ * ‖x.fst‖) * ‖x.snd i‖ / N.c i = 2 * √(ev N.X0 x.fst) * ‖x.snd i‖ / N.c i
        + κ / N.c i * (2 * ‖x.fst‖ * ‖x.snd i‖) by ring] at r
      linarith
    · rw [mul_zero, zero_mul, zero_div] at r; linarith
  have t := sum_le_sum fun i (_ : i ∈ univ) => k i
  have u : (∑ i, if rd i then N.ν * ev N.X0 x.fst + N.e0 * ‖x.fst‖ ^ 2 else 0) ≤ N.ν * ev N.X0 x.fst + N.e0 * ‖x.fst‖ ^ 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by
      exact_mod_cast card_le_one.2 fun i a j b => one i j (mem_filter.1 a).2 (mem_filter.1 b).2)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← reg_norm, sum_ite_mem, univ_inter] at t
  rw [ev_H, prj_fix m, h.ev_form, pr_sq]
  linarith
variable {χ : E} (hχ : N.Pi χ = χ)
include hχ
theorem Hyp.back (i : I) : (N.ι i)† (N.ι i χ) = χ := (LinearMap.congr_fun (h.gram i) χ).trans hχ
theorem Hyp.j_mem : N.j χ ∈ N.sp := N.sp.smul_mem _ ⟨hχ, fun i => (map_smul _ _ _).trans (congrArg _ (h.back hχ i))⟩
theorem Hyp.j_norm : ‖N.j χ‖ ^ 2 = ‖χ‖ ^ 2 := by
  have p : 0 < 1 + ∑ i, N.c i ^ 2 := by positivity
  rw [j, nsmul, pr_norm, reg_norm, inv_pow, Real.sq_sqrt p.le]
  simp only [nsmul, h.ι_norm, hχ, ← sum_mul]
  field_simp
/-- The test vector. -/
theorem Hyp.start {lam : ℝ} {τ : I → ℝ} (t0 : ∀ i, 0 < τ i) (t1 : ∀ i, τ i ≤ 1 / 2 ^ 20) (G : ∀ i, N.G i + lam ≤ N.ν * τ i) :
    ∃ Ξ, ‖N.j χ‖ ^ 2 ≤ (⟪Ξ, N.j χ⟫_ℂ).re ∧ ev N.H Ξ + (lam - N.e0) * ‖Ξ‖ ^ 2 ≤ lam * ‖N.j χ‖ ^ 2 + (N.ν * ev N.X0 χ
      + 1.002 * ∑ i, N.c i ^ 2 * N.ν * ev (ridge (τ i) ((N.P i ∘ₗ N.ι i)† ∘ₗ (N.P i ∘ₗ N.ι i))) χ) := by
  choose ξ hξ using fun i => ridge_attain (t0 i) (N.P i ∘ₗ N.ι i)† χ
  simp only [adjoint_adjoint] at hξ
  have ad : ∀ i y, (N.P i ∘ₗ N.ι i)† y = (N.ι i)† (N.P i y) := fun i y => by
    rw [adjoint_comp, comp_apply, sym_adj (h.pP i).sym]
  have pa : ∀ i y, N.Pi ((N.ι i)† y) = (N.ι i)† y := fun i y => by
    rw [← sym_adj h.proj.sym, ← comp_apply, ← adjoint_comp, h.sup]
  have m : pr χ (WithLp.toLp 2 fun i => (N.c i : ℂ) • (N.P i (ξ i) + N.ι i (χ - (N.ι i)† (N.P i (ξ i))))) ∈ N.sp :=
    ⟨hχ, fun i => (map_smul _ _ _).trans (congrArg _ (by
      rw [map_add, h.back (by rw [map_sub, hχ, pa]) i, add_sub_cancel]; rfl))⟩
  have p : 1 ≤ 1 + ∑ i, N.c i ^ 2 := le_add_of_nonneg_right (by positivity)
  refine ⟨_, ?_, (congrArg (· + _) ((ev_H _).trans (congrArg (ev N.form · + _) (prj_fix m)))).trans_le ?_⟩
  · rw [h.j_norm hχ, j, re_smul_right, pr_inner, pr_fst, pr_snd, Complex.add_re, nsq, PiLp.inner_apply, Complex.re_sum,
      sum_congr rfl (f := fun i => Complex.re _) (g := fun i => N.c i ^ 2 * ‖χ‖ ^ 2) fun i _ => by
        refine (re_smul_right _ _ _).trans ?_
        rw [← adjoint_inner_left]
        exact (congrArg (fun y => N.c i * (⟪y, χ⟫_ℂ).re) (m.2 i)).trans (by rw [re_smul_left, pr_fst, nsq]; ring),
      ← sum_mul, ← one_add_mul, ← mul_assoc, inv_mul_eq_div, Real.div_sqrt]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.2 p)
  · rw [h.ev_form, h.j_norm hχ, add_assoc, ← add_mul, add_sub_cancel, pr_norm, reg_norm, mul_add lam, mul_sum, mul_sum, pr_fst,
      pr_snd, add_add_add_comm, ← sum_add_distrib, add_comm (N.ν * _), add_assoc]
    refine add_le_add le_rfl (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
    have a1 : ‖(1 - N.P i) (N.P i (ξ i) + N.ι i (χ - (N.ι i)† (N.P i (ξ i))))‖ ^ 2 ≤ ‖χ - (N.ι i)† (N.P i (ξ i))‖ ^ 2 := by
      rw [map_add, show (1 - N.P i) (N.P i (ξ i)) = 0 by simp [(h.pP i).ap], zero_add]
      exact ((h.pP i).compl.le _).trans (pow_le_pow_left₀ (norm_nonneg _) (h.ι_le i _) 2)
    have a2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (N.P i (ξ i)) (N.ι i (χ - (N.ι i)† (N.P i (ξ i))))).trans
      (add_le_add ((h.pP i).le' _) (h.ι_le i _))) 2
    simp only [map_smul, nsmul, hξ, ad]
    have a3 := mul_le_mul (G i) a2 (sq_nonneg _) (mul_pos h.ν0 (t0 i)).le
    generalize ‖χ - (N.ι i)† (N.P i (ξ i))‖ = y at *
    have a4 : τ i * (‖ξ i‖ + y) ^ 2 ≤ 1.002 * (τ i * ‖ξ i‖ ^ 2) + 0.002 * y ^ 2 := by
      nlinarith [mul_nonneg (t0 i).le (sq_nonneg (‖ξ i‖ - 500 * y)), mul_le_mul_of_nonneg_right (t1 i) (sq_nonneg y), sq_nonneg y]
    have a5 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left a1 h.ν0.le) (a3.trans ((mul_assoc _ _ _).trans_le
      (mul_le_mul_of_nonneg_left a4 h.ν0.le)))) (sq_nonneg (N.c i))
    linarith
end Nest

end QueryEngine
