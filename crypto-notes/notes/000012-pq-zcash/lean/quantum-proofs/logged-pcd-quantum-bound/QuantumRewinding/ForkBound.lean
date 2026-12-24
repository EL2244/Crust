import QuantumRewinding.OperatorTools
/-! Filters, the fork bound and the bad-part bound, for abstract operators. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem adj_bound {T : E →ₗ[ℂ] F} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖T x‖ ^ 2 ≤ c * ‖x‖ ^ 2) (y : F) :
    ‖T† y‖ ^ 2 ≤ c * ‖y‖ ^ 2 := by
  have e : ‖T† y‖ ^ 2 = (⟪y, T (T† y)⟫_ℂ).re := (ev_gram T y).symm
  have h1 := re_le y (T (T† y))
  have h2 := h (T† y)
  set a := ‖T† y‖ ^ 2 with ha
  have a0 : 0 ≤ a := by positivity
  by_contra hcon
  push Not at hcon
  have apos : 0 < a := lt_of_le_of_lt (by positivity) hcon
  have h3 : a ^ 2 ≤ (‖y‖ * ‖T (T† y)‖) ^ 2 := by gcongr; linarith
  have h4 : ‖y‖ ^ 2 * ‖T (T† y)‖ ^ 2 ≤ ‖y‖ ^ 2 * (c * a) := by gcongr
  nlinarith

/-- A system of frames: unitaries A t with weights w t. -/
structure Frames (T E : Type) [Fintype T] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] where
  A : T → E →ₗ[ℂ] E
  w : T → ℝ
  uni : ∀ t, Uni (A t)
  pos : ∀ t, 0 < w t
  sum : ∑ t, w t = 1

namespace Frames
variable {T : Type} [Fintype T] (f : Frames T E)
/-- S_β(ξ) = Π_β Σ_t √w_t P̄^(t) ξ_t. -/
def S (Pi Pb : E →ₗ[ℂ] E) : Reg T E →ₗ[ℂ] E :=
  Pi ∘ₗ row fun t => ((√(f.w t) : ℝ) : ℂ) • fr (f.A t) Pb
/-- The filter F_β = τ (S S† + τ)⁻¹ Π_β. -/
def filt (Pi Pb : E →ₗ[ℂ] E) (τ : ℝ) : E →ₗ[ℂ] E := ridge τ (f.S Pi Pb ∘ₗ (f.S Pi Pb)†) * Pi

variable {Pi Pb D : E →ₗ[ℂ] E} {τ : ℝ}
theorem adjS (hPi : Proj Pi) (hPb : Proj Pb) :
    (f.S Pi Pb)† = col fun t => ((√(f.w t) : ℝ) : ℂ) • (fr (f.A t) Pb * Pi) := by
  rw [S, adjoint_comp, adj_row, sym_adj hPi.sym, col_comp]
  congr; funext t
  rw [sym_adj (sym_rsmul (fr_proj (f.uni t) hPb).sym _)]; rfl
theorem adjS_norm (hPi : Proj Pi) (hPb : Proj Pb) (η : E) :
    ‖(f.S Pi Pb)† η‖ ^ 2 = ∑ t, f.w t * ‖fr (f.A t) Pb (Pi η)‖ ^ 2 := by
  rw [f.adjS hPi hPb, col_norm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LinearMap.smul_apply, nsmul, Real.sq_sqrt (f.pos t).le]; rfl
theorem gram (hPi : Proj Pi) (hPb : Proj Pb) :
    f.S Pi Pb ∘ₗ (f.S Pi Pb)† = Pi * (∑ t, (f.w t : ℂ) • fr (f.A t) Pb) * Pi := by
  rw [f.adjS hPi hPb, S, comp_assoc, row_col, mul_assoc, Finset.sum_mul]
  congr; funext t
  show (_ • fr (f.A t) Pb) * (_ • (fr (f.A t) Pb * Pi)) = _
  rw [smul_mul_smul_comm, ← mul_assoc, (fr_proj (f.uni t) hPb).idem, smul_mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (f.pos t).le]
theorem gram_comm (hPi : Proj Pi) (hPb : Proj Pb) (c1 : D * Pi = Pi * D)
    (c2 : ∀ t, D * f.A t = f.A t * D) (c3 : D * Pb = Pb * D) :
    D * (f.S Pi Pb ∘ₗ (f.S Pi Pb)†) = (f.S Pi Pb ∘ₗ (f.S Pi Pb)†) * D := by
  rw [f.gram hPi hPb]
  have c4 : Commute D (∑ t, (f.w t : ℂ) • fr (f.A t) Pb) :=
    Commute.sum_right _ _ _ fun t _ => Commute.smul_right (fr_comm (f.uni t) (c2 t) c3) _
  exact (Commute.mul_right (Commute.mul_right c1 c4) c1)
theorem gram_comm_Pi (hPi : Proj Pi) (hPb : Proj Pb) :
    Pi * (f.S Pi Pb ∘ₗ (f.S Pi Pb)†) = (f.S Pi Pb ∘ₗ (f.S Pi Pb)†) * Pi := by
  rw [f.gram hPi hPb, ← mul_assoc, ← mul_assoc, hPi.idem, mul_assoc _ Pi Pi, hPi.idem]
/-- The filter commutes with whatever commutes with its ingredients. -/
theorem filt_comm (hPi : Proj Pi) (hPb : Proj Pb) (hτ : 0 < τ) (c1 : D * Pi = Pi * D)
    (c2 : ∀ t, D * f.A t = f.A t * D) (c3 : D * Pb = Pb * D) :
    D * f.filt Pi Pb τ = f.filt Pi Pb τ * D :=
  Commute.mul_right (ridge_comm (Pos.gram _) hτ (f.gram_comm hPi hPb c1 c2 c3)) c1
theorem filt_eq (hPi : Proj Pi) (hPb : Proj Pb) (hτ : 0 < τ) :
    f.filt Pi Pb τ = Pi * ridge τ (f.S Pi Pb ∘ₗ (f.S Pi Pb)†) * Pi := by
  rw [ridge_comm (Pos.gram _) hτ (f.gram_comm_Pi hPi hPb), mul_assoc, hPi.idem]; rfl
theorem ev_filt (hPi : Proj Pi) (hPb : Proj Pb) (hτ : 0 < τ) (φ : E) :
    ev (f.filt Pi Pb τ) φ = ev (ridge τ (f.S Pi Pb ∘ₗ (f.S Pi Pb)†)) (Pi φ) := by
  rw [f.filt_eq hPi hPb hτ, ev_sandwich hPi.sym]
theorem filt_pos (hPi : Proj Pi) (hPb : Proj Pb) (hτ : 0 < τ) : Pos (f.filt Pi Pb τ) := by
  rw [f.filt_eq hPi hPb hτ]; exact (ridge_pos (Pos.gram _) hτ).sandwich hPi.sym

/-- The bad-part bound, abstract form. -/
theorem bad (hPi : Proj Pi) (hPb : Proj Pb) (hD : Proj D) (hτ : 0 < τ) {ε : ℝ} (hε : 0 ≤ ε)
    (c1 : D * Pi = Pi * D) (c2 : ∀ t, D * f.A t = f.A t * D)
    (dens : ∀ x, ‖Pb (D x)‖ ^ 2 ≤ ε * ‖x‖ ^ 2) :
    D * Pi ≼ ((1 + ε / τ : ℝ) : ℂ) • f.filt Pi Pb τ := by
  intro φ
  rw [ev_smul, f.ev_filt hPi hPb hτ, (hD.mul hPi c1).ev_eq]
  set y := (D * Pi) φ with hy
  have a0 : 0 < 1 + ε / τ := by positivity
  set a := 1 + ε / τ with ha
  have hyP : Pi y = y := by
    rw [hy, c1]; exact hPi.ap _
  have hyD : D y = y := hD.ap _
  have hS : ‖(f.S Pi Pb)† y‖ ^ 2 ≤ ε * ‖y‖ ^ 2 := by
    rw [f.adjS_norm hPi hPb, hyP]
    calc _ ≤ ∑ t, f.w t * (ε * ‖y‖ ^ 2) := by
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (f.pos t).le
          rw [fr_norm (f.uni t), ← (f.uni t).adj.norm y]
          have : (f.A t)† y = D ((f.A t)† y) := by
            have := LinearMap.congr_fun (comm_adj hD.sym (c2 t)) y
            simp only [Module.End.mul_apply, hyD] at this
            exact this.symm
          nth_rw 1 [this]; exact dens _
      _ = _ := by rw [← Finset.sum_mul, f.sum, one_mul]
  have h := ridge_dual (Pos.gram (f.S Pi Pb)) hτ (Pi φ) (((a⁻¹ : ℝ) : ℂ) • y)
  have e1 : (⟪y, Pi φ⟫_ℂ).re = ‖y‖ ^ 2 := by
    rw [← nsq]; nth_rw 1 [← hyD]; rw [hD.sym]; rfl
  rw [re_smul_left, e1, nsmul, ev_vsmul, ev_gram] at h
  have h2 : a⁻¹ ^ 2 * ‖(f.S Pi Pb)† y‖ ^ 2 / τ ≤ a⁻¹ ^ 2 * (ε * ‖y‖ ^ 2) / τ := by gcongr
  have e2 : a * (2 * (a⁻¹ * ‖y‖ ^ 2) - a⁻¹ ^ 2 * ‖y‖ ^ 2 - a⁻¹ ^ 2 * (ε * ‖y‖ ^ 2) / τ) = ‖y‖ ^ 2 := by
    have : a⁻¹ ^ 2 * ‖y‖ ^ 2 + a⁻¹ ^ 2 * (ε * ‖y‖ ^ 2) / τ = a⁻¹ ^ 2 * ‖y‖ ^ 2 * a := by rw [ha]; ring
    rw [sub_sub, this]; field_simp; ring
  rw [← e2]; gcongr; linarith

/-- A decomposition of Π φ over the frames bounds the filter. -/
theorem decomp {P Z : E →ₗ[ℂ] E} (hPi : Proj Pi) (hPb : Proj Pb) (hτ : 0 < τ) {p : ℝ}
    (hZ : Pi * Z = Pi) (cZ : ∀ t, Z * f.A t = f.A t * Z) (hZP : Pb * (Z * P) = Z * P)
    (hp : ∀ x, ‖Z (P x)‖ ^ 2 ≤ p * ‖x‖ ^ 2) (φ : E) (v : T → E)
    (hv : Pi φ = Pi (∑ t, fr (f.A t) P (v t))) :
    ev (f.filt Pi Pb τ) φ ≤ τ * p * ∑ t, ‖v t‖ ^ 2 / f.w t := by
  set ξ : Reg T E := WithLp.toLp 2 fun t => (((√(f.w t))⁻¹ : ℝ) : ℂ) • fr (f.A t) (Z * P) (v t) with hξ
  have e : f.S Pi Pb ξ = Pi φ := by
    rw [hv, S, comp_apply, row_ap]
    nth_rw 2 [← hZ]
    rw [Module.End.mul_apply, map_sum Z]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hs : √(f.w t) ≠ 0 := (Real.sqrt_pos.2 (f.pos t)).ne'
    simp only [hξ, LinearMap.smul_apply, map_smul, smul_smul]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hs, Complex.ofReal_one, one_smul,
      ← Module.End.mul_apply, fr_mul (f.uni t), hZP, ← fr_mul (f.uni t), fr_fix (f.uni t) (cZ t)]
    rfl
  have h := ridge_le (Pos.gram (f.S Pi Pb)) hτ (f.S Pi Pb) (fun _ => le_rfl) (Pi φ) ξ
  rw [e, sub_self, norm_zero, ← f.ev_filt hPi hPb hτ] at h
  have h2 : ‖ξ‖ ^ 2 ≤ p * ∑ t, ‖v t‖ ^ 2 / f.w t := by
    rw [reg_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    simp only [hξ]
    rw [nsmul, inv_pow, Real.sq_sqrt (f.pos t).le, fr_norm (f.uni t), ← (f.uni t).adj.norm (v t)]
    have := hp ((f.A t)† (v t))
    have w0 := f.pos t
    calc _ ≤ (f.w t)⁻¹ * (p * ‖(f.A t)† (v t)‖ ^ 2) := by gcongr; exact this
      _ = _ := by ring
  calc _ ≤ τ * ‖ξ‖ ^ 2 := by simpa using h
    _ ≤ τ * (p * ∑ t, ‖v t‖ ^ 2 / f.w t) := by gcongr
    _ = _ := by ring
end Frames

/-! ### The run and the fork bound -/

/-- k steps from time t: U_(t+k) O ⋯ U_(t+1) O.  O t is the query number t+1. -/
def run (U O : ℕ → E →ₗ[ℂ] E) : ℕ → ℕ → E →ₗ[ℂ] E
  | _, 0 => 1
  | t, k + 1 => run U O (t + 1) k * (U (t + 1) * O t)
/-- A_t, the run from time t to the end q. -/
def At (U O : ℕ → E →ₗ[ℂ] E) (q t : ℕ) : E →ₗ[ℂ] E := run U O t (q - t)

section run
variable {U O : ℕ → E →ₗ[ℂ] E}
theorem run_uni (hU : ∀ t, Uni (U t)) (hO : ∀ t, Uni (O t)) (k : ℕ) : ∀ t, Uni (run U O t k) := by
  induction k with
  | zero => exact fun _ => Uni.one
  | succ k ih => exact fun t => (ih _).mul ((hU _).mul (hO _))
theorem run_comm {D : E →ₗ[ℂ] E} (hU : ∀ t, D * U t = U t * D) (hO : ∀ t, D * O t = O t * D) (k : ℕ) :
    ∀ t, D * run U O t k = run U O t k * D := by
  induction k with
  | zero => exact fun _ => Commute.one_right D
  | succ k ih => exact fun t => Commute.mul_right (ih _) (Commute.mul_right (hU _) (hO _))
theorem At_end (q : ℕ) : At U O q q = 1 := by simp [At, run]
theorem At_step {q t : ℕ} (h : t < q) : At U O q t = At U O q (t + 1) * (U (t + 1) * O t) := by
  have : q - t = (q - (t + 1)) + 1 := by omega
  rw [At, this]; rfl

/-- P^(t) − P^(t+1) equals its product with "query t+1 asks z". -/
theorem fork_step (hU : ∀ t, Uni (U t)) (hO : ∀ t, Uni (O t)) {P I : E →ₗ[ℂ] E} {q t : ℕ} (h : t < q)
    (cU : P * U (t + 1) = U (t + 1) * P) (cO : P * O t * (1 - I) = O t * P * (1 - I)) :
    fr (At U O q t) P - fr (At U O q (t + 1)) P
      = (fr (At U O q t) P - fr (At U O q (t + 1)) P) * fr (At U O q t) I := by
  have uA : Uni (At U O q t) := run_uni hU hO _ _
  have e : fr (At U O q (t + 1)) P = fr (At U O q t) ((O t)† * P * O t) := by
    rw [At_step h]
    unfold fr
    rw [adj_mul, adj_mul]
    calc _ = At U O q (t + 1) * (P * (U (t + 1) * (U (t + 1))†)) * (At U O q (t + 1))† := by
          rw [(hU _).right, mul_one]
      _ = At U O q (t + 1) * (U (t + 1) * (O t * (O t)†) * P * (O t * (O t)†) * (U (t + 1))†)
            * (At U O q (t + 1))† := by
          rw [(hO _).right, mul_one, mul_one, ← cU, mul_assoc P]
      _ = _ := by noncomm_ring
  have e2 : (P - (O t)† * P * O t) * (1 - I) = 0 := by
    rw [sub_mul, mul_assoc (O t)†, mul_assoc (O t)†, cO, ← mul_assoc, ← mul_assoc, (hO t).left]; simp
  have e3 : fr (At U O q t) P - fr (At U O q t) ((O t)† * P * O t)
      = fr (At U O q t) (P - (O t)† * P * O t) := by unfold fr; noncomm_ring
  rw [e, e3, fr_mul uA]
  congr 1
  rw [mul_sub, mul_one, sub_eq_zero] at e2
  exact e2
end run

/-- Λ = 2q + √r̄. -/
def Lam (q : ℕ) (rb : ℝ) : ℝ := 2 * q + √rb
/-- The weights w_t of the standard frames. -/
def wt (q : ℕ) (rb : ℝ) (t : ℕ) : ℝ :=
  ((if 0 < t then 1 else 0) + (if t < q then 1 else 0) + (if t = q then √rb else 0)) / Lam q rb
theorem Lam_pos (q : ℕ) {rb : ℝ} (h : 0 < rb) : 0 < Lam q rb := by
  have := Real.sqrt_pos.2 h; unfold Lam; positivity
theorem wt_pos (q : ℕ) {rb : ℝ} (h : 0 < rb) {t : ℕ} (ht : t ≤ q) : 0 < wt q rb t := by
  have := Real.sqrt_pos.2 h
  refine div_pos ?_ (Lam_pos q h)
  split_ifs <;> first | positivity | omega
theorem wt_sum (q : ℕ) {rb : ℝ} (h : 0 < rb) : ∑ t : Fin (q + 1), wt q rb t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (wt q rb) (q + 1)]
  unfold wt
  rw [← Finset.sum_div, div_eq_one_iff_eq (Lam_pos q h).ne', Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl (fun t ht => if_pos (Finset.mem_range.1 ht))]
  simp [Lam]; ring

/-- The standard frames, with the weights w_t. -/
def stdFrames {U O : ℕ → E →ₗ[ℂ] E} (hU : ∀ t, Uni (U t)) (hO : ∀ t, Uni (O t)) (q : ℕ) {rb : ℝ}
    (h : 0 < rb) : Frames (Fin (q + 1)) E where
  A t := At U O q t
  w t := wt q rb t
  uni _ := run_uni hU hO _ _
  pos t := wt_pos q h (Nat.lt_succ_iff.1 t.2)
  sum := wt_sum q h

theorem diff_div (x y : E) {g : ℝ} (hg : 0 < g) : ‖x - y‖ ^ 2 / (1 + g) ≤ ‖x‖ ^ 2 / g + ‖y‖ ^ 2 := by
  have h := two_re x (-y) hg
  rw [inner_neg_right, Complex.neg_re, norm_neg] at h
  rw [div_le_iff₀ (by positivity), nsub]
  have : (‖x‖ ^ 2 / g + ‖y‖ ^ 2) * (1 + g) = ‖x‖ ^ 2 + (‖x‖ ^ 2 / g + g * ‖y‖ ^ 2) + ‖y‖ ^ 2 := by
    field_simp; ring
  linarith

/-- The fork bound for one site. -/
theorem fork_site {U O : ℕ → E →ₗ[ℂ] E} (hU : ∀ t, Uni (U t)) (hO : ∀ t, Uni (O t)) (q : ℕ) {rb : ℝ}
    (hr : 0 < rb) {Pi Pb P Z Ib : E →ₗ[ℂ] E} (I : ℕ → E →ₗ[ℂ] E) (hPi : Proj Pi) (hPb : Proj Pb)
    {τ p : ℝ} (hτ : 0 < τ) (hp0 : 0 ≤ p)
    (cU : ∀ t, P * U t = U t * P) (cO : ∀ t, P * O t * (1 - I t) = O t * P * (1 - I t))
    (hZ : Pi * Z = Pi) (zU : ∀ t, Z * U t = U t * Z) (zO : ∀ t, Z * O t = O t * Z)
    (hZP : Pb * (Z * P) = Z * P) (hp : ∀ x, ‖Z (P x)‖ ^ 2 ≤ p * ‖x‖ ^ 2)
    (hI : Pi * Ib = Pi) (cI : Ib * P = P * Ib) (φ0 : E) (h0 : P φ0 = φ0) :
    ev ((stdFrames hU hO q hr).filt Pi Pb τ) (At U O q 0 (U 0 φ0)) ≤
      τ * p * (Lam q rb * (2 * ∑ t ∈ range q, ‖fr (At U O q t) (I t) (At U O q 0 (U 0 φ0))‖ ^ 2
        + ‖Ib (At U O q 0 (U 0 φ0))‖ ^ 2 / √rb)) := by
  set φ := At U O q 0 (U 0 φ0) with hφ
  set Pt : ℕ → E →ₗ[ℂ] E := fun t => fr (At U O q t) P with hPt
  set x : ℕ → E := fun t => if t < q then fr (At U O q t) (I t) φ else Ib φ with hx
  set y : ℕ → E := fun t => if 0 < t then x (t - 1) else 0 with hy
  have hs := Real.sqrt_pos.2 hr
  have hL := Lam_pos q hr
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
  have eq : Pi (Pt q φ) = Pi (Pt q (x q)) := by
    simp only [hPt, hx, At_end, fr, adj_one, one_mul, mul_one, lt_irrefl, if_false]
    show _ = (Pi * (P * Ib)) φ
    rw [← cI, ← mul_assoc, hI]; rfl
  have hv : Pi φ = Pi (∑ t : Fin (q + 1), fr ((stdFrames hU hO q hr).A t) P (x t - y t)) := by
    have : ∑ t : Fin (q + 1), fr ((stdFrames hU hO q hr).A t) P (x t - y t)
        = Pt q (x q) + ∑ t ∈ range q, (Pt t (x t) - Pt (t + 1) (x t)) := by
      rw [show (∑ t : Fin (q + 1), fr ((stdFrames hU hO q hr).A t) P (x t - y t))
        = ∑ t ∈ range (q + 1), Pt t (x t - y t) from
          Fin.sum_univ_eq_sum_range (fun t => Pt t (x t - y t)) (q + 1)]
      simp only [map_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun t => Pt t (y t))]
      simp only [hy, Nat.succ_pos, if_true, Nat.add_sub_cancel, lt_irrefl, if_false, map_zero]
      abel
    rw [this, map_add, ← eq, ← map_add, ← tel]
  have h := (stdFrames hU hO q hr).decomp hPi hPb hτ hZ (fun t => run_comm zU zO _ _) hZP hp φ _ hv
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hb : ∀ t ∈ range (q + 1), ‖x t - y t‖ ^ 2 / wt q rb t ≤
      Lam q rb * (‖x t‖ ^ 2 / (if t < q then 1 else √rb) + ‖y t‖ ^ 2) := fun t ht => by
    have ht' := Finset.mem_range.1 ht
    have g0 : 0 < (if t < q then 1 else √rb) := by split_ifs <;> positivity
    have ew : wt q rb t = ((if 0 < t then 1 else 0) + (if t < q then 1 else √rb)) / Lam q rb := by
      unfold wt; congr 1; split_ifs <;> first | omega | simp
    rw [ew, div_div_eq_mul_div, mul_comm, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    by_cases t0 : 0 < t
    · rw [if_pos t0]; exact diff_div _ _ g0
    · simp [hy, t0]
  calc _ = ∑ t ∈ range (q + 1), ‖x t - y t‖ ^ 2 / wt q rb t :=
        Fin.sum_univ_eq_sum_range (fun t => ‖x t - y t‖ ^ 2 / wt q rb t) (q + 1)
    _ ≤ _ := Finset.sum_le_sum hb
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_succ,
        Finset.sum_range_succ' (fun t => ‖y t‖ ^ 2)]
      have a1 : ∑ t ∈ range q, ‖x t‖ ^ 2 / (if t < q then 1 else √rb)
          = ∑ t ∈ range q, ‖fr (At U O q t) (I t) φ‖ ^ 2 :=
        Finset.sum_congr rfl fun t ht => by simp [hx, Finset.mem_range.1 ht]
      have a2 : ∑ t ∈ range q, ‖y (t + 1)‖ ^ 2 = ∑ t ∈ range q, ‖fr (At U O q t) (I t) φ‖ ^ 2 :=
        Finset.sum_congr rfl fun t ht => by simp [hy, hx, Finset.mem_range.1 ht]
      rw [a1, a2]; simp [hx, hy]; left; ring

/-- Summing a per-site bound over the sites: a z is the mass of queries to z, b β the mass of I_β. -/
theorem sum_sites {Site Pt : Type} [Fintype Site] [Fintype Pt] [DecidableEq Pt] (pt : Site → Pt)
    (s : Pt → ℝ) (hs : ∀ z, ((Finset.univ.filter fun β => pt β = z).card : ℝ) ≤ s z)
    (a : Pt → ℝ) (b : Site → ℝ) (ha : ∀ z, 0 ≤ a z) (hb : ∀ β, 0 ≤ b β) :
    ∑ β, (a (pt β) + b β) / s (pt β) ≤ ∑ z, a z + ∑ β, b β := by
  have s1 : ∀ β, 1 ≤ s (pt β) := fun β => le_trans (by
    exact_mod_cast Finset.card_pos.2 ⟨β, by simp⟩) (hs _)
  simp only [add_div, Finset.sum_add_distrib]
  refine add_le_add ?_ (Finset.sum_le_sum fun β _ => div_le_self (hb β) (s1 β))
  rw [← Finset.sum_fiberwise Finset.univ pt]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => a z / s z) fun β hβ => by rw [(Finset.mem_filter.1 hβ).2]]
  rw [Finset.sum_const, nsmul_eq_mul]
  have s0 : 0 ≤ s z := le_trans (Nat.cast_nonneg _) (hs z)
  rcases s0.eq_or_lt with e | e
  · rw [← e]; simpa using ha z
  · calc _ ≤ s z * (a z / s z) := mul_le_mul_of_nonneg_right (hs z) (div_nonneg (ha z) s0)
      _ = _ := by field_simp

end QuantumRewinding
