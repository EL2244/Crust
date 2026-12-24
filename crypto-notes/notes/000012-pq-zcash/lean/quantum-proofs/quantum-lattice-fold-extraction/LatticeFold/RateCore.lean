import QuantumRewinding.OracleCells
import LatticeFold.Amplify
/-! Mass, inverse moment and amplified tests, for abstract operators. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem mass_core {U O : ℕ → E →ₗ[ℂ] E} (hU : ∀ t, Uni (U t)) (hO : ∀ t, Uni (O t)) (q : ℕ) {P Ib : E →ₗ[ℂ] E}
    (I : ℕ → E →ₗ[ℂ] E) (hP : Proj P) (hI : Proj Ib) (cU : ∀ t, P * U t = U t * P)
    (cO : ∀ t, P * O t * (1 - I t) = O t * P * (1 - I t)) (cI : Ib * P = P * Ib) {φ0 u : E} (h0 : P φ0 = φ0) (hu : Ib u = u) :
    ‖⟪u, At U O q 0 (U 0 φ0)⟫_ℂ‖ ^ 2 ≤ 4 * (∑ t ∈ range (q + 1), ‖fr (At U O q t) P u‖ ^ 2)
      * (∑ t ∈ range q, ‖fr (At U O q t) (I t) (At U O q 0 (U 0 φ0))‖ ^ 2 + ‖Ib (At U O q 0 (U 0 φ0))‖ ^ 2) := by
  set φ := At U O q 0 (U 0 φ0) with hφ
  set Pt : ℕ → E →ₗ[ℂ] E := fun t => fr (At U O q t) P with hPt
  set x : ℕ → E := fun t => if t < q then fr (At U O q t) (I t) φ else Ib φ with hx
  have pp : ∀ t, Proj (Pt t) := fun t => fr_proj (run_uni hU hO _ _) hP
  have e0 : Pt 0 φ = φ := by
    have u : Uni (At U O q 0) := run_uni hU hO _ _
    show (At U O q 0 * P * (At U O q 0)† * At U O q 0 * U 0) φ0 = _
    rw [mul_assoc _ _ (At U O q 0), u.left, mul_one, mul_assoc, cU 0]
    simp only [Module.End.mul_apply, h0, hφ]
  have tel : φ = Pt q φ + ∑ t ∈ range q, (Pt t (x t) - Pt (t + 1) (x t)) := by
    have : ∀ t ∈ range q, Pt t (x t) - Pt (t + 1) (x t) = Pt t φ - Pt (t + 1) φ := fun t ht => by
      have ht' := Finset.mem_range.1 ht
      have := congrArg (· φ) (congrArg DFunLike.coe (fork_step hU hO ht' (cU _) (cO t)))
      simp only [hx, if_pos ht']
      exact this.symm
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub' (fun t => Pt t φ), e0]; simp
  have eq : ⟪u, Pt q φ⟫_ℂ = ⟪Pt q u, x q⟫_ℂ := by
    simp only [hPt, hx, At_end, fr, adj_one, one_mul, mul_one, lt_irrefl, if_false]
    rw [hP.sym, ← Module.End.mul_apply P Ib, ← cI, Module.End.mul_apply, ← hI.sym, hu]
  have e : ⟪u, φ⟫_ℂ = ∑ t ∈ range (q + 1), ⟪Pt t u, x t⟫_ℂ - ∑ t ∈ range q, ⟪Pt (t + 1) u, x t⟫_ℂ := by
    conv_lhs => rw [tel]
    rw [inner_add_right, eq, inner_sum, sum_range_succ]
    simp only [inner_sub_right, ← (pp _).sym u, sum_sub_distrib]; ring
  have m : ∑ t ∈ range q, ‖fr (At U O q t) (I t) φ‖ ^ 2 + ‖Ib φ‖ ^ 2 = ∑ t ∈ range (q + 1), ‖x t‖ ^ 2 := by
    rw [sum_range_succ]; simp only [hx, lt_irrefl, if_false]
    exact congrArg (· + _) (sum_congr rfl fun t h => by rw [if_pos (mem_range.1 h)])
  have a := sum_mul_sq_le_sq_mul_sq (range (q + 1)) (fun t => ‖Pt t u‖) fun t => ‖x t‖
  have b := (sum_mul_sq_le_sq_mul_sq (range q) (fun t => ‖Pt (t + 1) u‖) fun t => ‖x t‖).trans
    (mul_le_mul (b := ∑ t ∈ range (q + 1), ‖Pt t u‖ ^ 2) (d := ∑ t ∈ range (q + 1), ‖x t‖ ^ 2)
      (by rw [sum_range_succ']; exact le_add_of_nonneg_right (sq_nonneg _))
      (by rw [sum_range_succ]; exact le_add_of_nonneg_right (sq_nonneg _)) (by positivity) (by positivity))
  have c : ‖⟪u, φ⟫_ℂ‖ ≤ ∑ t ∈ range (q + 1), ‖Pt t u‖ * ‖x t‖ + ∑ t ∈ range q, ‖Pt (t + 1) u‖ * ‖x t‖ := by
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le_of_le _ fun _ _ => norm_inner_le_norm _ _)
      (norm_sum_le_of_le _ fun _ _ => norm_inner_le_norm _ _))
  rw [m, mul_assoc]
  refine (pow_le_pow_left₀ (norm_nonneg _) c 2).trans ?_
  generalize ∑ t ∈ range (q + 1), ‖Pt t u‖ * ‖x t‖ = y at *
  generalize ∑ t ∈ range q, ‖Pt (t + 1) u‖ * ‖x t‖ = z at *
  nlinarith [sq_nonneg (y - z)]

theorem effect_sq {T : E →ₗ[ℂ] E} (h : Pos T) (l : T ≼ 1) (x : E) : ‖T x‖ ^ 2 ≤ ev T x := by
  have a := h.nonneg (x - T x)
  have b := l (T x)
  have e : ev T (x - T x) = ev T x - 2 * ‖T x‖ ^ 2 + ev T (T x) := by
    simp only [ev, map_sub, inner_sub_left, inner_sub_right, Complex.sub_re, ← h.sym x (T x), nsq]; ring
  rw [ev_one] at b
  linarith
theorem fn_comm {X G C : E →ₗ[ℂ] E} {g : ℝ → ℂ} (hX : X.IsSymmetric) (h : IsFn X g G) (c : C * X = X * C) :
    C * G = G * C := (eb hX).toBasis.ext fun i => by
  have e := eb_eig hX i
  have : X (C (eb hX i)) = (el hX i : ℂ) • C (eb hX i) := by
    rw [← Module.End.mul_apply, ← c, Module.End.mul_apply, e, map_smul]
  simp only [OrthonormalBasis.coe_toBasis, Module.End.mul_apply, h _ _ e, h _ _ this, map_smul]

/-- The step from the mass bound to moments: test it on a function of the rate applied to Π φ. -/
theorem moment {X Pi : E →ₗ[ℂ] E} (hX : X.IsSymmetric) (hP : Proj Pi) (c : Pi * X = X * Pi) {φ : E} {C : ℝ}
    (h : ∀ u, Pi u = u → ‖⟪u, φ⟫_ℂ‖ ^ 2 ≤ C * ev X u) (g : ℝ → ℝ) :
    (∑ i, g (el hX i) * co hX (Pi φ) i) ^ 2 ≤ C * ∑ i, el hX i * (g (el hX i) ^ 2 * co hX (Pi φ) i) := by
  obtain ⟨G, hG⟩ := exists_fn hX fun x => (g x : ℂ)
  have k : Pi (G (Pi φ)) = G (Pi φ) := by
    rw [← Module.End.mul_apply, fn_comm hX hG c, Module.End.mul_apply, hP.ap]
  have a := h _ k
  rw [(isFn_self (X := X)).ev hX] at a
  simp only [hG.co hX, Complex.norm_real, Real.norm_eq_abs, sq_abs] at a
  refine le_trans ?_ a
  rw [← hG.ev hX, ev, re_symm, ← hP.sym, k, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
theorem le_of_sq {s c : ℝ} (c0 : 0 ≤ c) (h : s ^ 2 ≤ c * s) : s ≤ c := by
  by_contra k; push Not at k; nlinarith
section moments
variable {X Pi : E →ₗ[ℂ] E} (hX : Pos X) (hP : Proj Pi) (c : Pi * X = X * Pi) {φ : E} {C : ℝ} (C0 : 0 ≤ C)
  (h : ∀ u, Pi u = u → ‖⟪u, φ⟫_ℂ‖ ^ 2 ≤ C * ev X u)
include hP c C0 h
theorem inverse_core : ∑ i, co hX.sym (Pi φ) i / el hX.sym i ≤ C := by
  have := moment hX.sym hP c h fun x => x⁻¹
  refine le_of_sq C0 ?_
  simp only [div_eq_inv_mul]
  refine this.trans_eq (congrArg _ (sum_congr rfl fun i _ => ?_))
  by_cases z : el hX.sym i = 0
  · simp [z]
  · field_simp
theorem below_core {τ : ℝ} (τ0 : 0 ≤ τ) : ∑ i, (if el hX.sym i ≤ τ then 1 else 0) * co hX.sym (Pi φ) i ≤ C * τ := by
  refine le_of_sq (by positivity) ((moment hX.sym hP c h fun x => if x ≤ τ then 1 else 0).trans ?_)
  rw [mul_assoc, mul_sum _ _ τ]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) C0
  split_ifs with k
  · simpa using mul_le_mul_of_nonneg_right k (co_nonneg _ _ i)
  · simp
end moments

section test
variable {J : E →ₗ[ℂ] F} {Pi : E →ₗ[ℂ] E} {S : F →ₗ[ℂ] F} {τ β : ℝ}
/-- Attach ancillas by J on im Π, and amplify. -/
def lifted (τ β : ℝ) (J : E →ₗ[ℂ] F) (Pi : E →ₗ[ℂ] E) (S : F →ₗ[ℂ] F) : E →ₗ[ℂ] F :=
  amp τ β (J ∘ₗ Pi ∘ₗ J†) S ∘ₗ J ∘ₗ Pi
variable (hJ : J† ∘ₗ J = 1) (hP : Proj Pi) (hS : Proj S)
include hJ in
theorem iso_ap (x : E) : J† (J x) = x := congrArg (· x) (congrArg DFunLike.coe hJ)
include hJ in
theorem iso_norm (x : E) : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by rw [← ev_gram', hJ, ev_one]
include hJ hP in
theorem lift_proj : Proj (J ∘ₗ Pi ∘ₗ J†) :=
  ⟨sym_conj' J hP.sym, by ext1 x; simp only [Module.End.mul_apply, LinearMap.comp_apply, iso_ap hJ, hP.ap]⟩
include hP hS in
theorem core_pos : Pos (Pi * (J† ∘ₗ S ∘ₗ J) * Pi) := (hS.pos.conj J).sandwich hP.sym
include hJ hP hS
theorem core_le : Pi * (J† ∘ₗ S ∘ₗ J) * Pi ≼ 1 := fun x => by
  rw [ev_sandwich hP.sym, ev_conj, hS.ev_eq, ev_one]
  exact (hS.le _).trans ((iso_norm hJ _).trans_le (hP.le _))
theorem core_el (i : Ix E) : 0 ≤ el (core_pos (J := J) hP hS).sym i ∧ el (core_pos (J := J) hP hS).sym i ≤ 1 := by
  rw [el_eq]; exact ⟨(core_pos hP hS).nonneg _, (core_le hJ hP hS _).trans_eq ((ev_one _).trans (eb_norm _ i))⟩
theorem lifted_norm (x : E) : ‖lifted τ β J Pi S x‖ ^ 2 = ‖Pi x‖ ^ 2 :=
  ((amp_uni (lift_proj hJ hP) hS τ β).norm _).trans (iso_norm hJ _)
theorem lifted_split : (lifted τ β J Pi S)† ∘ₗ (1 - S) ∘ₗ lifted τ β J Pi S
    = Pi - (lifted τ β J Pi S)† ∘ₗ S ∘ₗ lifted τ β J Pi S := by
  have u := (amp_uni (lift_proj hJ hP) hS τ β).left
  ext1 x
  have := congrArg (· (J (Pi x))) (congrArg DFunLike.coe u)
  simp only [Module.End.mul_apply, Module.End.one_apply] at this
  simp only [lifted, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, Module.End.one_apply, LinearMap.adjoint_comp, this,
    iso_ap hJ, sym_adj hP.sym, hP.ap]
theorem lifted_fn (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β < 1) : IsFn (Pi * (J† ∘ₗ S ∘ₗ J) * Pi) (fun x => (ampFn τ β x : ℂ))
    ((lifted τ β J Pi S)† ∘ₗ S ∘ₗ lifted τ β J Pi S) := fun x v h => by
  obtain ⟨-, r, b⟩ := amp_spec τ0 β0 β1
  simp only [Module.End.mul_apply, LinearMap.comp_apply] at h
  have e : Pi (J† (S (J (Pi v)))) = (x : ℂ) • Pi v := by
    have := congrArg Pi h
    rwa [hP.ap, map_smul] at this
  have k := congrArg J† (r F _ S (lift_proj hJ hP) hS x (J (Pi v))
    (by simp only [LinearMap.comp_apply, iso_ap hJ, hP.ap]) (by simp only [LinearMap.comp_apply, e, map_smul]))
  simp only [LinearMap.comp_apply, iso_ap hJ, map_smul] at k
  simp only [lifted, amp, LinearMap.comp_apply, LinearMap.adjoint_comp, sym_adj hP.sym, k]
  by_cases x0 : x = 0
  · have := b 0 le_rfl zero_le_one
    have z := le_antisymm (this.2.2.2.trans_eq (mul_zero _)) this.1
    simp [x0, z]
  · rw [smul_right_injective E (Complex.ofReal_ne_zero.2 x0) (e.symm.trans h)]
theorem fail_ev (x : E) : ev ((lifted τ β J Pi S)† ∘ₗ (1 - S) ∘ₗ lifted τ β J Pi S) x ≤ ‖Pi x‖ ^ 2 := by
  rw [ev_conj, hS.compl.ev_eq]; exact (hS.compl.le _).trans_eq (lifted_norm hJ hP hS x)
omit hJ hS in
theorem lifted_abs : lifted τ β J Pi S ∘ₗ Pi = lifted τ β J Pi S := by
  ext1 x; simp only [lifted, LinearMap.comp_apply, hP.ap]
theorem fail_small (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β < 1) {φ : E} {C : ℝ} (C0 : 0 ≤ C)
    (h : ∀ u, Pi u = u → ‖⟪u, φ⟫_ℂ‖ ^ 2 ≤ C * ev (Pi * (J† ∘ₗ S ∘ₗ J) * Pi) u) :
    ev ((lifted τ β J Pi S)† ∘ₗ (1 - S) ∘ₗ lifted τ β J Pi S) φ ≤ C * τ + β * ‖Pi φ‖ ^ 2 := by
  have p := core_pos (J := J) hP hS
  have low := below_core p hP (by rw [← mul_assoc, ← mul_assoc, hP.idem, mul_assoc _ Pi, hP.idem]) C0 h τ0.le
  have e : ev ((lifted τ β J Pi S)† ∘ₗ S ∘ₗ lifted τ β J Pi S) φ
      = ev ((lifted τ β J Pi S)† ∘ₗ S ∘ₗ lifted τ β J Pi S) (Pi φ) := by
    rw [ev_conj, ev_conj, ← LinearMap.comp_apply (lifted τ β J Pi S), lifted_abs hP]
  rw [lifted_split hJ hP hS, ev_sub, hP.ev_eq, e, (lifted_fn hJ hP hS τ0 β0 β1).ev p.sym, ← sum_co p.sym, ← sum_sub_distrib]
  refine le_trans ?_ (add_le_add low le_rfl)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have a := (amp_spec τ0 β0 β1).2.2 _ (core_el hJ hP hS i).1 (core_el hJ hP hS i).2
  have c := co_nonneg p.sym (Pi φ) i
  split_ifs with k
  · nlinarith [mul_nonneg a.1 c, mul_nonneg β0.le c]
  · nlinarith [mul_le_mul_of_nonneg_right (a.2.2.1 (not_le.1 k).le) c]
theorem fail_sparse (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β < 1) {Z : E →ₗ[ℂ] E} (hZ : Proj Z) {e : ℝ} (e0 : 0 ≤ e)
    (h : ∀ x, ev (Pi * (J† ∘ₗ S ∘ₗ J) * Pi) (Z x) ≤ e * ‖x‖ ^ 2) {u : E} (hu : Pi u = u) :
    ‖Z u‖ ^ 2 ≤ 2 * ev ((lifted τ β J Pi S)† ∘ₗ (1 - S) ∘ₗ lifted τ β J Pi S) u
      + 2 * ((2 * pairs τ β + 1) ^ 2 * e * ‖u‖ ^ 2) := by
  have p := core_pos (J := J) hP hS
  have f := lifted_fn hJ hP hS τ0 β0 β1
  have fp := hS.compl.pos.conj (lifted τ β J Pi S)
  have a := effect_sq fp (fun x => (fail_ev hJ hP hS x).trans ((hP.le x).trans_eq (ev_one x).symm)) u
  have tp := hS.pos.conj (lifted τ β J Pi S)
  have tl : (lifted τ β J Pi S)† ∘ₗ S ∘ₗ lifted τ β J Pi S ≼ 1 := fun x => by
    rw [ev_conj, hS.ev_eq, ev_one]; exact (hS.le _).trans ((lifted_norm hJ hP hS x).trans_le (hP.le x))
  have sp := lifted_split (τ := τ) (β := β) hJ hP hS
  generalize (lifted τ β J Pi S)† ∘ₗ S ∘ₗ lifted τ β J Pi S = T at *
  generalize (lifted τ β J Pi S)† ∘ₗ (1 - S) ∘ₗ lifted τ β J Pi S = G at *
  have b := adj_bound (T := T * Z) (c := (2 * pairs τ β + 1) ^ 2 * e) (by positivity) (fun x => by
    refine (effect_sq tp tl (Z x)).trans ?_
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x) (by positivity))
    rw [f.ev p.sym, (isFn_self).ev p.sym, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((amp_spec τ0 β0 β1).2.2 _ (core_el hJ hP hS i).1 (core_el hJ hP hS i).2).2.2.2
      (co_nonneg _ _ i)) u
  rw [adj_mul, sym_adj hZ.sym, sym_adj tp.sym, Module.End.mul_apply] at b
  have d : Z u = Z (G u) + Z (T u) := by rw [← map_add, sp, LinearMap.sub_apply, hu, sub_add_cancel]
  have := two_re (Z (G u)) (Z (T u)) one_pos
  rw [d, nadd]; linarith [hZ.le (G u)]
end test
end LatticeFold
