import QuantumRewinding.ClockFilters
import QuantumRewinding.FillProcedure
import QuantumEngine.NearCommutingProjectors
/-! The clock: the operator X on lists and the filter inequalities, for abstract operators. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem test_ca {μ τ σ x : ℝ} {n : ℕ} (hτ : 0 < τ) (m0 : 0 < μ) (m1 : μ < 1) (hμ : (1 - μ) ^ 2 = 4 * μ * τ)
    (hn : μ ^ n ≤ x) (x1 : x < 1) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    τ / (τ + σ) ≤ testp μ n σ ∧ testp μ n σ ≤ ((1 + x) / (1 - x)) ^ 2 * (τ / (τ + σ)) := by
  obtain ⟨θ, -, -, rfl⟩ := exists_angle h0 h1
  have c := test_closed μ θ n
  have geo : (∑ j ∈ range n, μ ^ j) * (1 - μ) = 1 - μ ^ n := geom_sum_mul_neg μ n
  have u0 : 0 < μ ^ n := by positivity
  have e1 : (∑ j ∈ range n, μ ^ j * (rotc (Real.sin θ ^ 2) (1, 1) j).1) ^ 2 * (1 - Real.sin θ ^ 2)
      = (∑ j ∈ range n, μ ^ j * Real.cos ((2 * j + 1) * θ)) ^ 2 := by
    rw [← Real.cos_sq', ← mul_pow, sum_mul]; congr 1
    exact sum_congr rfl fun j _ => by rw [mul_assoc, (rotc_trig1 θ j).1]
  have e2 : (∑ j ∈ range n, μ ^ j * (rotc (Real.sin θ ^ 2) (1, 1) j).2) ^ 2 * Real.sin θ ^ 2
      = (∑ j ∈ range n, μ ^ j * Real.sin ((2 * j + 1) * θ)) ^ 2 := by
    rw [← mul_pow, sum_mul]; congr 1
    exact sum_congr rfl fun j _ => by rw [mul_assoc, (rotc_trig1 θ j).2]
  rw [testp, e1, e2]
  set M := (∑ j ∈ range n, μ ^ j * Real.cos ((2 * j + 1) * θ)) ^ 2
    + (∑ j ∈ range n, μ ^ j * Real.sin ((2 * j + 1) * θ)) ^ 2
  set N := ∑ j ∈ range n, μ ^ j
  set σ := Real.sin θ ^ 2
  set u := μ ^ n
  have s0 : 0 ≤ Real.sin (n * θ) ^ 2 := sq_nonneg _
  have s1 : Real.sin (n * θ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have N0 : 0 < N := by
    by_contra hc; push Not at hc; nlinarith
  have eN : N ^ 2 * (4 * μ * τ) = (1 - u) ^ 2 := by rw [← hμ, ← geo]; ring
  have eM : M * (τ + σ) * (4 * μ) = (1 - u) ^ 2 + 4 * u * Real.sin (n * θ) ^ 2 := by rw [← c, hμ]; ring
  have ts : 0 < τ + σ := by positivity
  constructor
  · rw [div_le_div_iff₀ ts (by positivity)]
    have : τ * N ^ 2 * (4 * μ) ≤ M * (τ + σ) * (4 * μ) := by
      rw [eM]; nlinarith [mul_nonneg u0.le s0]
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) ts]
    have : M * (τ + σ) * (4 * μ) ≤ ((1 + x) / (1 - x)) ^ 2 * τ * N ^ 2 * (4 * μ) := by
      have : ((1 + x) / (1 - x)) ^ 2 * τ * N ^ 2 * (4 * μ) = ((1 + x) / (1 - x) * (1 - u)) ^ 2 := by
        rw [mul_pow, ← eN]; ring
      have k : 1 + u ≤ (1 + x) / (1 - x) * (1 - u) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
      rw [eM, this]
      exact le_trans (by nlinarith [mul_nonneg u0.le (sub_nonneg.2 s1)]) (pow_le_pow_left₀ (by linarith) k 2)
    exact le_of_mul_le_mul_right this (by positivity)
/-- Parameters of Test, cut at x = exp(−ϰ); the ratio is c_ϰ = ((1+x)/(1−x))². -/
structure TestA (τ μ x : ℝ) (n : ℕ) : Prop where
  pos : 0 < μ
  lt : μ < 1
  eq : (1 - μ) ^ 2 = 4 * μ * τ
  small : μ ^ n ≤ x
  x1 : x < 1
/-- Test on the fixed realisation of the effect X. -/
def tstX (X : G →ₗ[ℂ] G) (μ : ℝ) (n : ℕ) : G →ₗ[ℂ] G := test (rlz X).1 (rlz X).2 μ n
theorem tstX_ok {τ μ x : ℝ} {n : ℕ} (hτ : 0 < τ) (p : TestA τ μ x n) {X : G →ₗ[ℂ] G} (h : Pos X) (k : X ≼ 1) (χ : G) :
    ev (ridge τ X) χ ≤ ev (tstX X μ n) χ ∧ ev (tstX X μ n) χ ≤ ((1 + x) / (1 - x)) ^ 2 * ev (ridge τ X) χ ∧
      ev (tstX X μ n) χ ≤ ‖χ‖ ^ 2 := by
  obtain ⟨a, b, c⟩ := rlz_spec h k
  have i : PIso (rlz X).1 := piso_of a rfl
  have e := (ridge_fn (X_pos (ι := (rlz X).1) b) hτ).ev (X_pos b).sym χ
  have s := fun j => test_ca hτ p.pos p.lt p.eq p.small p.x1 (el_mem i b j).1 (el_mem i b j).2
  rw [show ridge τ ((rlz X).1† ∘ₗ (rlz X).2 ∘ₗ (rlz X).1) = ridge τ X by rw [c]] at e
  refine ⟨?_, ?_, test_le_one i b p.pos.le n χ⟩
  · rw [e, tstX, test_spec i b χ (LinearMap.congr_fun a χ)]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (s j).1 (co_nonneg _ _ _)
  · rw [e, tstX, test_spec i b χ (LinearMap.congr_fun a χ), mul_sum]
    exact sum_le_sum fun j _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (s j).2 (co_nonneg _ _ _)

theorem sq_gauss (n : ℕ) : ∑ j : Fin n, (((j : ℝ) + 1) / (n + 1)) ^ 2 ≤ ((n : ℝ) + 1) / 3 ∧
    ∑ j : Fin n, (((j : ℝ) + 1) / (n + 1)) ^ 2 ≤ (n : ℝ) := by
  have a : ∀ n : ℕ, ∑ j : Fin n, ((j : ℝ) + 1) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, ih, Fin.val_last]; push_cast; ring
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [div_pow, ← sum_div, a]
  constructor <;> rw [div_le_iff₀ (by positivity)] <;> nlinarith [mul_nonneg n0 n0, mul_nonneg n0 (mul_nonneg n0 n0)]

/-- A line of n + 1 vertices; hops and end have the weight 1/h, the mark t sits at v t and has the weight w t. -/
structure Line (T : Type) [Fintype T] where
  n : ℕ
  h : ℝ
  v : T → Fin (n + 1)
  w : T → ℝ
  h0 : 0 < h
  pos : ∀ t, 0 < w t

namespace Line
variable {T : Type} [Fintype T] (c : Line T)
/-- S†: hops, end and marks. -/
def B (En : E →ₗ[ℂ] E) (Mk : T → E →ₗ[ℂ] E) (g : ℝ) : Reg (Fin (c.n + 1)) E →ₗ[ℂ] Reg (Fin c.n ⊕ Option T) E :=
  col (Sum.elim (fun j => ((√c.h⁻¹ : ℝ) : ℂ) • (QuantumRewinding.cmp j.succ - QuantumRewinding.cmp j.castSucc)) fun o =>
    o.elim (((√c.h⁻¹ : ℝ) : ℂ) • (En ∘ₗ QuantumRewinding.cmp (Fin.last c.n))) fun t => ((√(g * c.w t) : ℝ) : ℂ) • (Mk t ∘ₗ QuantumRewinding.cmp (c.v t)))
def X (En : E →ₗ[ℂ] E) (Mk : T → E →ₗ[ℂ] E) (g : ℝ) : Reg (Fin (c.n + 1)) E →ₗ[ℂ] Reg (Fin (c.n + 1)) E :=
  (c.B En Mk g)† ∘ₗ c.B En Mk g
def clk : Clock Unit := ⟨c.n, fun _ => 0, fun _ => 1, fun _ => one_pos, by simp⟩
/-- Jχ = (χ, …, χ)/√W. -/
def J : E →ₗ[ℂ] Reg (Fin (c.n + 1)) E := col fun _ => (((√(c.n + 1))⁻¹ : ℝ) : ℂ) • 1
/-- τ ι†J†(X + τ)⁻¹Jι with the end 1 − ιι† and marks of strength Wτ/τ_β; for ι = Π_β this is F_β. -/
def filt (ι : E →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) (τ τβ : ℝ) : E →ₗ[ℂ] E :=
  (c.J ∘ₗ ι)† ∘ₗ ridge τ (c.X (1 - ι ∘ₗ ι†) Mk ((c.n + 1) * τ / τβ)) ∘ₗ (c.J ∘ₗ ι)
/-- The effect of Test in its place. -/
def ft (ι : E →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) (τ τβ μ : ℝ) (n : ℕ) : E →ₗ[ℂ] E :=
  (c.J ∘ₗ ι)† ∘ₗ tstX (c.X (1 - ι ∘ₗ ι†) Mk ((c.n + 1) * τ / τβ)) μ n ∘ₗ (c.J ∘ₗ ι)
variable {En : E →ₗ[ℂ] E} {Mk : T → E →ₗ[ℂ] E} {g τ τβ : ℝ}
theorem B_hop (ψ : Reg (Fin (c.n + 1)) E) (j : Fin c.n) :
    c.B En Mk g ψ (.inl j) = ((√c.h⁻¹ : ℝ) : ℂ) • (ψ j.succ - ψ j.castSucc) := rfl
theorem B_end (ψ : Reg (Fin (c.n + 1)) E) : c.B En Mk g ψ (.inr none) = ((√c.h⁻¹ : ℝ) : ℂ) • En (ψ (Fin.last c.n)) := rfl
theorem B_mark (ψ : Reg (Fin (c.n + 1)) E) (t : T) :
    c.B En Mk g ψ (.inr (some t)) = ((√(g * c.w t) : ℝ) : ℂ) • Mk t (ψ (c.v t)) := rfl
theorem B_norm (hg : 0 ≤ g) (ψ : Reg (Fin (c.n + 1)) E) : ‖c.B En Mk g ψ‖ ^ 2
    = c.h⁻¹ * ∑ j : Fin c.n, ‖ψ j.succ - ψ j.castSucc‖ ^ 2 + c.h⁻¹ * ‖En (ψ (Fin.last c.n))‖ ^ 2
      + g * ∑ t, c.w t * ‖Mk t (ψ (c.v t))‖ ^ 2 := by
  rw [reg_norm, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [B_hop, B_end, B_mark, nsmul, Real.sq_sqrt (inv_pos.2 c.h0).le,
    fun t => Real.sq_sqrt (mul_nonneg hg (c.pos t).le), mul_assoc, ← Finset.mul_sum]
  ring
theorem J_ap (χ : E) (j : Fin (c.n + 1)) : c.J χ j = (((√(c.n + 1))⁻¹ : ℝ) : ℂ) • χ := rfl
theorem J_inner (x y : E) : (⟪c.J x, c.J y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := c.clk.J_inner x y
theorem J_norm (x : E) : ‖c.J x‖ ^ 2 = ‖x‖ ^ 2 := c.clk.J_norm x
theorem amp_J (K : E →ₗ[ℂ] F) (x : E) : amp K (c.J x) = c.J (K x) := c.clk.amp_J K x
theorem inner_J (ψ : Reg (Fin (c.n + 1)) E) (χ : E) : (⟪ψ, c.J χ⟫_ℂ).re = √(c.n + 1) * ((⟪ψ (Fin.last c.n), χ⟫_ℂ).re
    - ∑ j : Fin c.n, ((j : ℝ) + 1) / (c.n + 1) * (⟪ψ j.succ - ψ j.castSucc, χ⟫_ℂ).re) := c.clk.inner_J ψ χ
theorem pair (hg : 0 < g) (u : Fin c.n → E) (e : E) (m : T → E) : ∃ ξ : Reg (Fin c.n ⊕ Option T) E,
    ‖ξ‖ ^ 2 = c.h * ∑ j, ‖u j‖ ^ 2 + c.h * ‖e‖ ^ 2 + (∑ t, ‖m t‖ ^ 2 / c.w t) / g ∧ ∀ ψ, (⟪c.B En Mk g ψ, ξ⟫_ℂ).re =
      ∑ j : Fin c.n, (⟪ψ j.succ - ψ j.castSucc, u j⟫_ℂ).re + (⟪En (ψ (Fin.last c.n)), e⟫_ℂ).re
        + ∑ t, (⟪Mk t (ψ (c.v t)), m t⟫_ℂ).re := by
  have p := fun t => mul_pos hg (c.pos t)
  refine ⟨WithLp.toLp 2 (Sum.elim (fun j => (((√c.h⁻¹)⁻¹ : ℝ) : ℂ) • u j) fun o =>
    o.elim ((((√c.h⁻¹)⁻¹ : ℝ) : ℂ) • e) fun t => (((√(g * c.w t))⁻¹ : ℝ) : ℂ) • m t), ?_, fun ψ => ?_⟩
  · rw [reg_norm, Fintype.sum_sum_type, Fintype.sum_option, Finset.sum_div, Finset.mul_sum, add_assoc]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim, nsmul, inv_pow, Real.sq_sqrt (inv_pos.2 c.h0).le,
      fun t => Real.sq_sqrt (p t).le, inv_inv]
    congr 2
    exact Finset.sum_congr rfl fun t _ => by ring
  · rw [PiLp.inner_apply, Complex.re_sum, Fintype.sum_sum_type, Fintype.sum_option, add_assoc]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim, B_hop, B_end, B_mark, re_smul_left, re_smul_right,
      inv_mul_cancel_left₀ (Real.sqrt_pos.2 (inv_pos.2 c.h0)).ne',
      fun t => inv_mul_cancel_left₀ (Real.sqrt_pos.2 (p t)).ne']
theorem ev_filt (ι : E →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) (χ : E) :
    ev (c.filt ι Mk τ τβ) χ = ev (ridge τ (c.X (1 - ι ∘ₗ ι†) Mk ((c.n + 1) * τ / τβ))) (c.J (ι χ)) := ev_conj _ _ _
theorem filt_pos (ι : E →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) (hτ : 0 < τ) : Pos (c.filt ι Mk τ τβ) :=
  (ridge_pos (pos_gram' _) hτ).conj _
open Classical in
/-- X is an effect if the marks at each vertex weigh at most 1 − 4/h. -/
theorem X_le (hE : Proj En) (hg : 0 ≤ g)
    (l : ∀ j y, g * ∑ t ∈ univ.filter fun t => c.v t = j, c.w t * ‖Mk t y‖ ^ 2 ≤ (1 - 4 / c.h) * ‖y‖ ^ 2) :
    c.X En Mk g ≼ 1 := fun ψ => by
  have h0 := (inv_pos.2 c.h0).le
  have a : ∑ j : Fin c.n, ‖ψ j.succ - ψ j.castSucc‖ ^ 2
      ≤ 2 * ∑ j : Fin c.n, ‖ψ j.succ‖ ^ 2 + 2 * ∑ j : Fin c.n, ‖ψ j.castSucc‖ ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      have := diff_div (ψ j.succ) (ψ j.castSucc) one_pos; linarith
  have a1 := Fin.sum_univ_succ fun j => ‖ψ j‖ ^ 2
  have a2 := Fin.sum_univ_castSucc fun j => ‖ψ j‖ ^ 2
  have b : g * ∑ t, c.w t * ‖Mk t (ψ (c.v t))‖ ^ 2 ≤ (1 - 4 / c.h) * ∑ j, ‖ψ j‖ ^ 2 := by
    rw [← sum_fiberwise univ c.v, mul_sum, mul_sum]
    refine sum_le_sum fun j _ => le_trans (le_of_eq ?_) (l j (ψ j))
    congr 1; exact sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]
  have d := mul_le_mul_of_nonneg_left (show ∑ j : Fin c.n, ‖ψ j.succ - ψ j.castSucc‖ ^ 2 + ‖En (ψ (Fin.last c.n))‖ ^ 2
    ≤ 4 * ∑ j, ‖ψ j‖ ^ 2 by linarith [hE.le (ψ (Fin.last c.n)), sq_nonneg ‖ψ 0‖, sq_nonneg ‖ψ (Fin.last c.n)‖]) h0
  rw [X, ev_gram', c.B_norm hg, ev_one, reg_norm]
  rw [div_eq_mul_inv] at b
  linarith
/-- Only marks see Jy if the end kills y. -/
theorem B_J (hg : 0 ≤ g) {y : E} (e : En y = 0) :
    ‖c.B En Mk g (c.J y)‖ ^ 2 = g / (c.n + 1) * ∑ t, c.w t * ‖Mk t y‖ ^ 2 := by
  rw [c.B_norm hg]
  simp only [J_ap, sub_self, map_smul, e, smul_zero, norm_zero, nsmul, inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ c.n + 1 by positivity), mul_left_comm (c.w _), ← mul_sum]
  simp [div_eq_mul_inv, mul_assoc]
/-- The bound bad, for abstract commuting projectors Pi and D. -/
theorem bad {Pi D : E →ₗ[ℂ] E} (hPi : Proj Pi) (hD : Proj D) (k : D * Pi = Pi * D) {ε : ℝ} (hε : 0 ≤ ε) (t0 : 0 < τ)
    (hτ : 0 < τβ) (h : ∀ x, ∑ t, c.w t * ‖Mk t (D x)‖ ^ 2 ≤ ε * ‖D x‖ ^ 2) :
    D * Pi ≼ ((1 + ε / τβ : ℝ) : ℂ) • c.filt Pi Mk τ τβ := fun φ => by
  have hg : 0 < (c.n + 1) * τ / τβ := by positivity
  have a0 : 0 < 1 + ε / τβ := by positivity
  have d := ridge_dual (pos_gram' (c.B (1 - Pi) Mk ((c.n + 1) * τ / τβ))) t0 (c.J (Pi φ))
    ((((1 + ε / τβ)⁻¹ : ℝ) : ℂ) • c.J (D (Pi φ)))
  have b := (c.B_J (En := 1 - Pi) (Mk := Mk) hg.le (y := D (Pi φ)) (by
    rw [← Module.End.mul_apply D, k]; simp [hPi.ap])).trans_le (mul_le_mul_of_nonneg_left (h _) (by positivity))
  have b2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg (1 + ε / τβ)⁻¹)) t0.le
  have i : (⟪D (Pi φ), Pi φ⟫_ℂ).re = ‖D (Pi φ)‖ ^ 2 := by rw [re_symm]; exact hD.ev_eq _
  rw [ev_gram', map_smul, nsmul, nsmul, re_smul_left, J_inner, J_norm, i] at d
  rw [(hD.mul hPi k).ev_eq, ev_smul, ev_filt, Clock.proj_end hPi, Module.End.mul_apply, ← inv_mul_le_iff₀ a0]
  refine le_trans (le_of_eq ?_) ((sub_le_sub_left b2 _).trans d)
  field_simp; ring
theorem parts {ι : Type} [Fintype ι] (u : ι → Fin (c.n + 1)) (ξ : ι → E) (ψ : Reg (Fin (c.n + 1)) E) :
    (⟪ψ (Fin.last c.n), ∑ t, ξ t⟫_ℂ).re = ∑ t, (⟪ψ (u t), ξ t⟫_ℂ).re
      + ∑ j : Fin c.n, (⟪ψ j.succ - ψ j.castSucc, ∑ t, if u t ≤ j.castSucc then ξ t else 0⟫_ℂ).re := by
  simp only [inner_sum, Complex.re_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => (fin_tele c.n (fun j => (⟪ψ j, ξ t⟫_ℂ).re) (u t)).trans ?_
  congr 2; funext j; split_ifs <;> simp [inner_sub_left]
/-- Jχ = Sξ̄ + ϱ̄.  s j is the sum of all ξ and ϱ up to the vertex j. -/
theorem decomp {Pi : E →ₗ[ℂ] E} (hPi : Proj Pi) (hM : ∀ t, (Mk t).IsSymmetric) (t0 : 0 < τ) (hτ : 0 < τβ)
    (φ : E) (ξ : T → E) (hξ : ∀ t, Mk t (ξ t) = ξ t) (ρ s : Fin (c.n + 1) → E)
    (hs : ∀ j, s j = (∑ t, if c.v t ≤ j then ξ t else 0) + ∑ i, if i ≤ j then ρ i else 0)
    (e : Pi (s (Fin.last c.n)) = Pi φ) :
    ev (c.filt Pi Mk τ τβ) φ ≤ τβ * ∑ t, ‖ξ t‖ ^ 2 / c.w t + c.h * τ * (c.n + 1) *
      (∑ j : Fin c.n, ‖s j.castSucc - ((((j : ℝ) + 1) / (c.n + 1) : ℝ) : ℂ) • Pi φ‖ ^ 2 + ‖s (Fin.last c.n)‖ ^ 2)
      + (c.n + 1) * ∑ j, ‖ρ j‖ ^ 2 := by
  have hg : 0 < (c.n + 1) * τ / τβ := by positivity
  obtain ⟨x, nx, hx⟩ := c.pair (En := 1 - Pi) (Mk := Mk) hg (fun j => s j.castSucc
    - (((((j : ℝ) + 1) / (c.n + 1) : ℝ)) : ℂ) • Pi φ) (-s (Fin.last c.n)) ξ
  rw [ev_filt, Clock.proj_end hPi]
  refine ridge_up _ t0 _ fun ψ => ?_
  have i : (⟪ψ, c.J (Pi φ)⟫_ℂ).re = (⟪c.B (1 - Pi) Mk ((c.n + 1) * τ / τβ) ψ, ((√(c.n + 1) : ℝ) : ℂ) • x⟫_ℂ).re
      + (⟪ψ, ((√(c.n + 1) : ℝ) : ℂ) • (WithLp.toLp 2 ρ : Reg (Fin (c.n + 1)) E)⟫_ℂ).re := by
    rw [re_smul_right, re_smul_right, hx, inner_J, ← mul_add, PiLp.inner_apply, Complex.re_sum]
    congr 1
    have a : (⟪ψ (Fin.last c.n), s (Fin.last c.n)⟫_ℂ).re = ∑ t, (⟪ψ (c.v t), ξ t⟫_ℂ).re + ∑ j, (⟪ψ j, ρ j⟫_ℂ).re
        + ∑ j : Fin c.n, (⟪ψ j.succ - ψ j.castSucc, s j.castSucc⟫_ℂ).re := by
      simp only [hs, Fin.le_last, if_true, inner_add_right, Complex.add_re, sum_add_distrib]
      rw [c.parts c.v ξ ψ, c.parts (fun i => i) ρ ψ]; ring
    simp only [inner_sub_right, Complex.sub_re, re_smul_right, Finset.sum_sub_distrib, fun t => hM t (ψ (c.v t)), hξ,
      hPi.compl.sym (ψ (Fin.last c.n)), map_neg, inner_neg_right, Complex.neg_re, LinearMap.sub_apply,
      Module.End.one_apply, e]
    rw [inner_sub_left, hPi.sym, e, Complex.sub_re]
    linarith
  have t := two_re (c.B (1 - Pi) Mk ((c.n + 1) * τ / τβ) ψ) (((√(c.n + 1) : ℝ) : ℂ) • x) t0
  have t2 := two_re ψ (((√(c.n + 1) : ℝ) : ℂ) • (WithLp.toLp 2 ρ : Reg (Fin (c.n + 1)) E)) one_pos
  rw [nsmul, Real.sq_sqrt (by positivity)] at t t2
  rw [nx, norm_neg] at t
  rw [reg_norm (WithLp.toLp 2 ρ)] at t2
  have e2 : τ * ((c.n + 1) * ((∑ t, ‖ξ t‖ ^ 2 / c.w t) / ((c.n + 1) * τ / τβ))) = τβ * ∑ t, ‖ξ t‖ ^ 2 / c.w t := by
    field_simp
  rw [i]
  simp only [mul_add] at t ⊢
  linarith
/-- Jχ'' is the image of a short vector if the end fixes χ''. -/
theorem J_short (hg : 0 < g) (hE : En.IsSymmetric) {y : E} (e : En y = y) (ψ : Reg (Fin (c.n + 1)) E) :
    (⟪ψ, c.J y⟫_ℂ).re ≤ ‖c.B En Mk g ψ‖ * (√c.h * (c.n + 1) * ‖y‖) := by
  obtain ⟨x, nx, hx⟩ := c.pair (En := En) (Mk := Mk) hg (fun j => ((-(((j : ℝ) + 1) / (c.n + 1)) : ℝ) : ℂ) • y) y fun _ => 0
  have i : (⟪ψ, c.J y⟫_ℂ).re = (⟪c.B En Mk g ψ, ((√(c.n + 1) : ℝ) : ℂ) • x⟫_ℂ).re := by
    rw [re_smul_right, hx, inner_J, hE, e]
    simp only [re_smul_right, neg_mul, Finset.sum_neg_distrib, inner_zero_right, Complex.zero_re, Finset.sum_const_zero]
    ring
  rw [i]
  refine (re_le _ _).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
    two_ne_zero).1 ?_) (norm_nonneg _))
  have n0 : (0 : ℝ) < c.n + 1 := by positivity
  rw [nsmul, Real.sq_sqrt n0.le, nx, mul_pow, mul_pow, Real.sq_sqrt c.h0.le]
  simp only [nsmul, ← Finset.sum_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Finset.sum_const_zero, add_zero, neg_sq]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sq_gauss c.n).2 (sq_nonneg ‖y‖)) (mul_pos n0 c.h0).le
  linarith
/-- The read filter, with √σ = √h W √τ. -/
theorem read_filt {ι ω : E →ₗ[ℂ] F} {Mk' : T → F →ₗ[ℂ] F} {M Pl Pb : E →ₗ[ℂ] E} {κ : ℝ} (hκ : 3 ≤ κ) (hb0 : 0 < τβ)
    (hτ : 0 < τ) (hn : √c.h * (c.n + 1) * √τ ≤ 1) (hι : PIso ι) (hω : ∀ x, ‖ω x‖ ^ 2 = ‖x‖ ^ 2) (hM : Proj M) (hPl : Proj Pl)
    (hPb : Proj Pb) (k : M * Pl = Pl * M) (lb : Pb * Pl = Pl)
    (e : ω† ∘ₗ ι = Pl * (M - ((κ⁻¹ : ℝ) : ℂ) • (1 - M))) (mk : ∀ t y, ‖Mk t (ω† y)‖ ^ 2 ≤ ‖Mk' t y‖ ^ 2)
    {χ : E} (hχ : Pl χ = χ) :
    ev (c.filt ι Mk' τ τβ) χ ≤ ‖(1 - M) χ‖ ^ 2 + ev (c.filt Pb Mk τ τβ) χ + (5 / κ + 3 * (√c.h * (c.n + 1) * √τ)) * ‖χ‖ ^ 2 := by
  have hg : 0 < (c.n + 1) * τ / τβ := by positivity
  rw [ev_filt, ev_filt]
  generalize (c.n + 1) * τ / τβ = g at *
  have hb : Pb χ = χ := by rw [← hχ, ← Module.End.mul_apply, lb]
  obtain ⟨ξ, hξ⟩ := ridge_attain hτ (c.B (1 - Pb) Mk g)† (c.J χ)
  rw [adjoint_adjoint] at hξ
  have r1 := ridge_le_one (pos_gram' (c.B (1 - Pb) Mk g)) hτ (c.J χ)
  rw [hξ, J_norm] at r1
  rw [Clock.proj_end hPb, hb, X, X, hξ]
  set ρ := c.J χ - (c.B (1 - Pb) Mk g)† ξ with hρ
  set y := (1 - M) χ with hy
  have k0 : 0 < κ⁻¹ := by positivity
  have wc : ∀ x, ‖ω† x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by simpa using adj_bound one_pos.le (fun x => by rw [hω, one_mul]) x
  have Py : Pl y = y := by rw [hy, LinearMap.sub_apply, map_sub, ← Module.End.mul_apply Pl M, ← k]; simp [hχ]
  have My : M y = 0 := by simp [hy, hM.ap]
  have e1 : ω† (ι y) = ((-κ⁻¹ : ℝ) : ℂ) • y := by
    refine (LinearMap.congr_fun e y).trans ?_
    simp [My, Py]
  have e2 : ι† (ω χ) = χ - ((1 + κ⁻¹ : ℝ) : ℂ) • y := by
    have := congrArg LinearMap.adjoint e
    rw [adjoint_comp, adjoint_adjoint, adj_mul, sym_adj hPl.sym, sym_adj (hM.sym.sub (sym_rsmul hM.compl.sym _))] at this
    refine (LinearMap.congr_fun this χ).trans ?_
    rw [Module.End.mul_apply, hχ, LinearMap.sub_apply, LinearMap.smul_apply, ← hy, Complex.ofReal_add, add_smul, hy]
    simp [sub_add_eq_sub_sub]
  have hE := hι.tgt.compl
  have dec : c.J (ι χ) = amp ω ((c.B (1 - Pb) Mk g)† ξ) + c.J (-(1 - ι ∘ₗ ι†) (ω χ))
      + (amp ω ρ + ((1 + κ⁻¹ : ℝ) : ℂ) • c.J (ι y)) := by
    simp only [hρ, map_sub, amp_J, LinearMap.sub_apply, Module.End.one_apply, comp_apply, e2, map_neg, map_smul]
    abel
  have nρ : ‖amp ω ρ‖ ^ 2 = ‖ρ‖ ^ 2 := by simp only [reg_norm, amp_ap, hω]
  have ρ1 : ‖ρ‖ ^ 2 ≤ ‖χ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]
  have y1 : ‖y‖ ^ 2 ≤ ‖χ‖ ^ 2 := hM.compl.le χ
  have nR : ‖amp ω ρ + ((1 + κ⁻¹ : ℝ) : ℂ) • c.J (ι y)‖ ^ 2 ≤ ‖ρ‖ ^ 2 + ‖y‖ ^ 2 + 5 / κ * ‖χ‖ ^ 2 := by
    have t := two_re ρ (-c.J y) one_pos
    rw [inner_neg_right, Complex.neg_re, norm_neg, J_norm] at t
    rw [nadd, nρ, nsmul, J_norm, re_smul_right, ← adjoint_inner_right, adj_amp, amp_J, e1, map_smul, re_smul_right,
      div_eq_mul_inv]
    have k3 : κ⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hκ
    have a1 := mul_le_mul_of_nonneg_left (hι.le y) (sq_nonneg (1 + κ⁻¹))
    have a2 := mul_le_mul_of_nonneg_left (show -(⟪ρ, c.J y⟫_ℂ).re ≤ ‖χ‖ ^ 2 by linarith)
      (show 0 ≤ 2 * ((1 + κ⁻¹) * κ⁻¹) by positivity)
    have a3 := mul_le_mul_of_nonneg_left y1 (show 0 ≤ 2 * κ⁻¹ + κ⁻¹ ^ 2 by positivity)
    have a4 := mul_le_mul_of_nonneg_right k3 (mul_nonneg k0.le (sq_nonneg ‖χ‖))
    nlinarith
  refine ridge_up _ hτ _ fun ψ => ?_
  have dom : ‖c.B (1 - Pb) Mk g (amp ω† ψ)‖ ≤ ‖c.B (1 - ι ∘ₗ ι†) Mk' g ψ‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [c.B_norm hg.le, c.B_norm hg.le]
    simp only [amp_ap, ← map_sub]
    have en : ∀ u, (1 - Pb) (ω† u) = (1 - Pb) (ω† ((1 - ι ∘ₗ ι†) u)) := fun u => by
      have : (1 - Pb) (ω† (ι (ι† u))) = 0 := by
        rw [show ω† (ι (ι† u)) = _ from LinearMap.congr_fun e _, ← Module.End.mul_apply, ← mul_assoc, sub_mul, lb]; simp
      rw [LinearMap.sub_apply 1 (ι ∘ₗ ι†), map_sub, map_sub, comp_apply, this, sub_zero]; rfl
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => wc _) (inv_pos.2 c.h0).le)
      (mul_le_mul_of_nonneg_left (by rw [en]; exact (hPb.compl.le _).trans (wc _)) (inv_pos.2 c.h0).le))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (mk t _) (c.pos t).le) hg.le)
  have s1 : (⟪ψ, amp ω ((c.B (1 - Pb) Mk g)† ξ)⟫_ℂ).re ≤ ‖c.B (1 - ι ∘ₗ ι†) Mk' g ψ‖ * ‖ξ‖ := by
    rw [← adjoint_inner_left, adj_amp, adjoint_inner_right]
    exact (re_le _ _).trans (mul_le_mul_of_nonneg_right dom (norm_nonneg _))
  have s2 := c.J_short (Mk := Mk') hg hE.sym (y := -(1 - ι ∘ₗ ι†) (ω χ)) (by rw [map_neg, hE.ap]) ψ
  have n2 : ‖-(1 - ι ∘ₗ ι†) (ω χ)‖ ≤ ‖χ‖ := by
    rw [norm_neg]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((hE.le _).trans_eq (hω χ))
  have s3 := two_re ψ (amp ω ρ + ((1 + κ⁻¹ : ℝ) : ℂ) • c.J (ι y)) one_pos
  rw [dec, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]
  have s2' := s2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n2 (by positivity)) (norm_nonneg _))
  generalize ‖c.B (1 - ι ∘ₗ ι†) Mk' g ψ‖ = b at *
  have r0 := Real.sqrt_pos.2 hτ
  have r2 := Real.sq_sqrt hτ.le
  have q1 : 2 * (b * (‖ξ‖ + √c.h * (c.n + 1) * ‖χ‖)) - b ^ 2 / τ ≤ τ * (‖ξ‖ + √c.h * (c.n + 1) * ‖χ‖) ^ 2 := by
    have := div_nonneg (sq_nonneg (b - τ * (‖ξ‖ + √c.h * (c.n + 1) * ‖χ‖))) hτ.le
    rw [show (b - τ * (‖ξ‖ + √c.h * (c.n + 1) * ‖χ‖)) ^ 2 / τ = b ^ 2 / τ - 2 * (b * (‖ξ‖ + √c.h * (c.n + 1) * ‖χ‖))
      + τ * (‖ξ‖ + √c.h * (c.n + 1) * ‖χ‖) ^ 2 by field_simp; ring] at this
    linarith
  have q2 : √τ * ‖ξ‖ ≤ ‖χ‖ := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 (by
    rw [mul_pow, r2]; linarith [sq_nonneg ‖ρ‖])
  have q3 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ 2 * √c.h * (c.n + 1) * √τ * ‖χ‖ by positivity)
  have q4 := mul_le_mul_of_nonneg_left hn (show 0 ≤ √c.h * (c.n + 1) * √τ * ‖χ‖ ^ 2 by positivity)
  have q5 : τ * (‖ξ‖ + √c.h * (c.n + 1) * ‖χ‖) ^ 2 = τ * ‖ξ‖ ^ 2 + 2 * √c.h * (c.n + 1) * √τ * ‖χ‖ * (√τ * ‖ξ‖)
      + √c.h * (c.n + 1) * √τ * ‖χ‖ ^ 2 * (√c.h * (c.n + 1) * √τ) := by
    nth_rw 1 [← r2]; nth_rw 2 [← r2]; ring
  linarith
end Line

end QueryEngine
