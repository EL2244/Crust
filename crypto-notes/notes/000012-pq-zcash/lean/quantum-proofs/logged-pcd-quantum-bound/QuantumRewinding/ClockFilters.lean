import QuantumRewinding.FillBoxes
import QuantumRewinding.ReadInequality
/-! The clock operator X_g and the three filter inequalities, for abstract operators. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem ridge_up (B : E →ₗ[ℂ] F) {τ c : ℝ} (hτ : 0 < τ) (χ : E)
    (h : ∀ ψ, 2 * (⟪ψ, χ⟫_ℂ).re - ‖ψ‖ ^ 2 - ‖B ψ‖ ^ 2 / τ ≤ c) : ev (ridge τ (B† ∘ₗ B)) χ ≤ c := by
  rw [ridge_dual_eq (pos_gram' B) hτ, ev_gram']; exact h _
theorem ddag : ∀ (n : ℕ) (a : Fin (n + 1) → ℝ),
    ∑ j, a j = (n + 1) * a (Fin.last n) - ∑ j : Fin n, ((j : ℝ) + 1) * (a j.succ - a j.castSucc)
  | 0, a => by simp
  | n + 1, a => by
    rw [Fin.sum_univ_castSucc, ddag n fun j => a j.castSucc, Fin.sum_univ_castSucc (n := n)]
    simp only [Fin.succ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.succ_last]
    push_cast; ring
theorem fin_tele : ∀ (n : ℕ) (a : Fin (n + 1) → ℝ) (v : Fin (n + 1)),
    a (Fin.last n) = a v + ∑ j : Fin n, if v ≤ j.castSucc then a j.succ - a j.castSucc else 0
  | 0, a, v => by simp [Subsingleton.elim (α := Fin 1) v 0]
  | n + 1, a, v => by
    induction v using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last]
    | cast v =>
      have := fin_tele n (fun j => a j.castSucc) v
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.succ_castSucc, Fin.castSucc_le_castSucc_iff, Fin.le_last, if_true, Fin.succ_last] at this ⊢
      linarith
theorem gauss (n : ℕ) : ∑ j : Fin n, ((j : ℝ) + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, ih, Fin.val_last]; push_cast; ring

/-- n segments, the vertex v t of each time and the weights. -/
structure Clock (T : Type) [Fintype T] where
  n : ℕ
  v : T → Fin (n + 1)
  w : T → ℝ
  pos : ∀ t, 0 < w t
  sum : ∑ t, w t = 1

namespace Clock
variable {T : Type} [Fintype T] (c : Clock T)
/-- S†: hops, end and marks. -/
def B (En : E →ₗ[ℂ] E) (Mk : T → E →ₗ[ℂ] E) (g : ℝ) : Reg (Fin (c.n + 1)) E →ₗ[ℂ] Reg (Fin c.n ⊕ Option T) E :=
  col (Sum.elim (fun j => ((√(1 / 8) : ℝ) : ℂ) • (cmp j.succ - cmp j.castSucc)) fun o =>
    o.elim (((1 / 2 : ℝ) : ℂ) • (En ∘ₗ cmp (Fin.last c.n))) fun t => ((√(g * c.w t) : ℝ) : ℂ) • (Mk t ∘ₗ cmp (c.v t)))
/-- X_g. -/
def X (En : E →ₗ[ℂ] E) (Mk : T → E →ₗ[ℂ] E) (g : ℝ) : Reg (Fin (c.n + 1)) E →ₗ[ℂ] Reg (Fin (c.n + 1)) E :=
  (c.B En Mk g)† ∘ₗ c.B En Mk g
/-- 𝒥χ = (χ, …, χ)/√(n+1). -/
def J : E →ₗ[ℂ] Reg (Fin (c.n + 1)) E := col fun _ => (((√(c.n + 1))⁻¹ : ℝ) : ℂ) • 1
/-- τ ι†𝒥†(X_g + τ)⁻¹𝒥ι with the end 1 − ιι†; for ι = Π_β this is F_β. -/
def filt (ι : E →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) (g τ : ℝ) : E →ₗ[ℂ] E :=
  (c.J ∘ₗ ι)† ∘ₗ ridge τ (c.X (1 - ι ∘ₗ ι†) Mk g) ∘ₗ (c.J ∘ₗ ι)
variable {En : E →ₗ[ℂ] E} {Mk : T → E →ₗ[ℂ] E} {g τ : ℝ}
theorem B_hop (ψ : Reg (Fin (c.n + 1)) E) (j : Fin c.n) :
    c.B En Mk g ψ (.inl j) = ((√(1 / 8) : ℝ) : ℂ) • (ψ j.succ - ψ j.castSucc) := rfl
theorem B_end (ψ : Reg (Fin (c.n + 1)) E) : c.B En Mk g ψ (.inr none) = ((1 / 2 : ℝ) : ℂ) • En (ψ (Fin.last c.n)) := rfl
theorem B_mark (ψ : Reg (Fin (c.n + 1)) E) (t : T) :
    c.B En Mk g ψ (.inr (some t)) = ((√(g * c.w t) : ℝ) : ℂ) • Mk t (ψ (c.v t)) := rfl
theorem B_norm (hg : 0 ≤ g) (ψ : Reg (Fin (c.n + 1)) E) : ‖c.B En Mk g ψ‖ ^ 2
    = 1 / 8 * ∑ j : Fin c.n, ‖ψ j.succ - ψ j.castSucc‖ ^ 2 + 1 / 4 * ‖En (ψ (Fin.last c.n))‖ ^ 2
      + g * ∑ t, c.w t * ‖Mk t (ψ (c.v t))‖ ^ 2 := by
  rw [reg_norm, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [B_hop, B_end, B_mark, nsmul, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 8 by norm_num),
    fun t => Real.sq_sqrt (mul_nonneg hg (c.pos t).le), mul_assoc, ← Finset.mul_sum]
  ring
theorem J_ap (χ : E) (j : Fin (c.n + 1)) : c.J χ j = (((√(c.n + 1))⁻¹ : ℝ) : ℂ) • χ := rfl
theorem isq : ((√(c.n + 1))⁻¹ : ℝ) ^ 2 = ((c.n : ℝ) + 1)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
theorem J_inner (x y : E) : (⟪c.J x, c.J y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  simp only [J_ap, re_smul_left, re_smul_right, ← mul_assoc, ← sq, isq,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp
theorem J_norm (x : E) : ‖c.J x‖ ^ 2 = ‖x‖ ^ 2 := by rw [← nsq, J_inner, nsq]
theorem amp_J (K : E →ₗ[ℂ] F) (x : E) : amp K (c.J x) = c.J (K x) := by
  ext1 j; simp only [amp_ap, J_ap, map_smul]
/-- The inner product with 𝒥χ. -/
theorem inner_J (ψ : Reg (Fin (c.n + 1)) E) (χ : E) : (⟪ψ, c.J χ⟫_ℂ).re = √(c.n + 1) * ((⟪ψ (Fin.last c.n), χ⟫_ℂ).re
    - ∑ j : Fin c.n, ((j : ℝ) + 1) / (c.n + 1) * (⟪ψ j.succ - ψ j.castSucc, χ⟫_ℂ).re) := by
  have s : 0 < √((c.n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  simp only [PiLp.inner_apply, Complex.re_sum, J_ap, re_smul_right, ← Finset.mul_sum, inner_sub_left, Complex.sub_re,
    div_mul_eq_mul_div, ← Finset.sum_div]
  rw [ddag c.n fun j => (⟪ψ j, χ⟫_ℂ).re, inv_mul_eq_iff_eq_mul₀ s.ne', ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  field_simp
theorem pair (hg : 0 < g) (u : Fin c.n → E) (e : E) (m : T → E) : ∃ ξ : Reg (Fin c.n ⊕ Option T) E,
    ‖ξ‖ ^ 2 = 8 * ∑ j, ‖u j‖ ^ 2 + 4 * ‖e‖ ^ 2 + (∑ t, ‖m t‖ ^ 2 / c.w t) / g ∧ ∀ ψ, (⟪c.B En Mk g ψ, ξ⟫_ℂ).re =
      ∑ j : Fin c.n, (⟪ψ j.succ - ψ j.castSucc, u j⟫_ℂ).re + (⟪En (ψ (Fin.last c.n)), e⟫_ℂ).re
        + ∑ t, (⟪Mk t (ψ (c.v t)), m t⟫_ℂ).re := by
  have p := fun t => mul_pos hg (c.pos t)
  refine ⟨WithLp.toLp 2 (Sum.elim (fun j => (((√(1 / 8))⁻¹ : ℝ) : ℂ) • u j) fun o =>
    o.elim (((2 : ℝ) : ℂ) • e) fun t => (((√(g * c.w t))⁻¹ : ℝ) : ℂ) • m t), ?_, fun ψ => ?_⟩
  · rw [reg_norm, Fintype.sum_sum_type, Fintype.sum_option, Finset.sum_div, Finset.mul_sum, add_assoc]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim, nsmul, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 8 by norm_num),
      fun t => Real.sq_sqrt (p t).le]
    congr 2
    · norm_num
    · norm_num
    · exact Finset.sum_congr rfl fun t _ => by ring
  · rw [PiLp.inner_apply, Complex.re_sum, Fintype.sum_sum_type, Fintype.sum_option, add_assoc]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim, B_hop, B_end, B_mark, re_smul_left, re_smul_right,
      inv_mul_cancel_left₀ (Real.sqrt_pos.2 (show (0 : ℝ) < 1 / 8 by norm_num)).ne',
      fun t => inv_mul_cancel_left₀ (Real.sqrt_pos.2 (p t)).ne']
    congr 2; ring
theorem ev_filt (ι : E →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) (χ : E) :
    ev (c.filt ι Mk g τ) χ = ev (ridge τ (c.X (1 - ι ∘ₗ ι†) Mk g)) (c.J (ι χ)) := ev_conj _ _ _
theorem filt_pos (ι : E →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) (hτ : 0 < τ) : Pos (c.filt ι Mk g τ) :=
  (ridge_pos (pos_gram' _) hτ).conj _
theorem proj_end {P : E →ₗ[ℂ] E} (h : Proj P) : 1 - P ∘ₗ P† = 1 - P := by rw [sym_adj h.sym]; exact congrArg _ h.idem
/-- Only marks see 𝒥y if the end kills y. -/
theorem B_J (hg : 0 ≤ g) {y : E} (e : En y = 0) {ε : ℝ} (h : ∀ t, ‖Mk t y‖ ^ 2 ≤ ε * ‖y‖ ^ 2) :
    ‖c.B En Mk g (c.J y)‖ ^ 2 ≤ g / (c.n + 1) * (ε * ‖y‖ ^ 2) := by
  rw [c.B_norm hg]
  simp only [J_ap, sub_self, map_smul, e, smul_zero, norm_zero, nsmul, isq]
  have := Finset.sum_le_sum fun t (_ : t ∈ univ) => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h t) (show 0 ≤ ((c.n : ℝ) + 1)⁻¹ by positivity)) (c.pos t).le
  rw [← Finset.sum_mul _ c.w, c.sum, one_mul] at this
  have := mul_le_mul_of_nonneg_left this hg
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, zero_add]
  rwa [div_eq_mul_inv, mul_assoc]
theorem bad {Pi D : E →ₗ[ℂ] E} (hPi : Proj Pi) (hD : Proj D) (k : D * Pi = Pi * D) {ε τβ : ℝ} (hε : 0 ≤ ε) (hg : 0 < g)
    (hτ : 0 < τβ) (h : ∀ t x, ‖Mk t (D x)‖ ^ 2 ≤ ε * ‖D x‖ ^ 2) :
    D * Pi ≼ ((1 + ε / τβ : ℝ) : ℂ) • c.filt Pi Mk g (g * τβ / (c.n + 1)) := fun φ => by
  have t0 : 0 < g * τβ / (c.n + 1) := by positivity
  have a0 : 0 < 1 + ε / τβ := by positivity
  have d := ridge_dual (pos_gram' (c.B (1 - Pi) Mk g)) t0 (c.J (Pi φ)) ((((1 + ε / τβ)⁻¹ : ℝ) : ℂ) • c.J (D (Pi φ)))
  have b := c.B_J (En := 1 - Pi) hg.le (y := D (Pi φ)) (by
    rw [← Module.End.mul_apply D, k]; simp [hPi.ap]) fun t => h t _
  have b2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg (1 + ε / τβ)⁻¹)) t0.le
  have i : (⟪D (Pi φ), Pi φ⟫_ℂ).re = ‖D (Pi φ)‖ ^ 2 := by rw [re_symm]; exact hD.ev_eq _
  rw [ev_gram', map_smul, nsmul, nsmul, re_smul_left, J_inner, J_norm, i] at d
  rw [(hD.mul hPi k).ev_eq, ev_smul, ev_filt, proj_end hPi, Module.End.mul_apply, ← inv_mul_le_iff₀ a0]
  refine le_trans (le_of_eq ?_) ((sub_le_sub_left b2 _).trans d)
  field_simp; ring
open Classical in
/-- The vector ξ̄ of the fork bound, with the clock. -/
theorem decomp {Pi : E →ₗ[ℂ] E} (hPi : Proj Pi) (hM : ∀ t, (Mk t).IsSymmetric) {τβ : ℝ} (hg : 0 < g) (hτ : 0 < τβ)
    (φ : E) (ξ : T → E) (hξ : ∀ t, Mk t (ξ t) = ξ t) (e : Pi (∑ t, ξ t) = Pi φ) :
    ev (c.filt Pi Mk g (g * τβ / (c.n + 1))) φ ≤ τβ * ∑ t, ‖ξ t‖ ^ 2 / c.w t
      + 8 * g * τβ * ∑ j, (‖∑ t, if c.v t ≤ j then ξ t else 0‖ + ‖Pi φ‖) ^ 2 := by
  have t0 : 0 < g * τβ / (c.n + 1) := by positivity
  obtain ⟨x, nx, hx⟩ := c.pair (En := 1 - Pi) (Mk := Mk) hg (fun j => (∑ t, if c.v t ≤ j.castSucc then ξ t else 0)
    - (((((j : ℝ) + 1) / (c.n + 1) : ℝ)) : ℂ) • Pi φ) (-∑ t, ξ t) ξ
  rw [ev_filt, proj_end hPi]
  refine ridge_up _ t0 _ fun ψ => ?_
  have i : (⟪ψ, c.J (Pi φ)⟫_ℂ).re = (⟪c.B (1 - Pi) Mk g ψ, ((√(c.n + 1) : ℝ) : ℂ) • x⟫_ℂ).re := by
    rw [re_smul_right, hx, inner_J]
    congr 1
    have a : (⟪ψ (Fin.last c.n), ∑ t, ξ t⟫_ℂ).re = ∑ t, (⟪ψ (c.v t), ξ t⟫_ℂ).re
        + ∑ j : Fin c.n, (⟪ψ j.succ - ψ j.castSucc, ∑ t, if c.v t ≤ j.castSucc then ξ t else 0⟫_ℂ).re := by
      simp only [inner_sum, Complex.re_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => (fin_tele c.n (fun j => (⟪ψ j, ξ t⟫_ℂ).re) (c.v t)).trans ?_
      congr 2; funext j; split_ifs <;> simp [inner_sub_left]
    simp only [inner_sub_right, Complex.sub_re, re_smul_right, Finset.sum_sub_distrib, fun t => hM t (ψ (c.v t)), hξ,
      hPi.compl.sym (ψ (Fin.last c.n)), map_neg, inner_neg_right, Complex.neg_re, LinearMap.sub_apply,
      Module.End.one_apply, e]
    rw [inner_sub_left, hPi.sym, e, Complex.sub_re]
    linarith
  have t := two_re (c.B (1 - Pi) Mk g ψ) (((√(c.n + 1) : ℝ) : ℂ) • x) t0
  rw [nsmul, Real.sq_sqrt (by positivity), ← mul_assoc, div_mul_cancel₀ _ (by positivity), nx, norm_neg] at t
  have b : ∑ j : Fin c.n, ‖(∑ t, if c.v t ≤ j.castSucc then ξ t else 0) - (((((j : ℝ) + 1) / (c.n + 1) : ℝ)) : ℂ) • Pi φ‖ ^ 2
      ≤ ∑ j : Fin c.n, (‖∑ t, if c.v t ≤ j.castSucc then ξ t else 0‖ + ‖Pi φ‖) ^ 2 := Finset.sum_le_sum fun j _ => by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) 2
    have : (j : ℝ) ≤ c.n := by exact_mod_cast j.2.le
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).2 (by linarith))
  have b2 : ‖∑ t, ξ t‖ ^ 2 ≤ (‖∑ t, ξ t‖ + ‖Pi φ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) 2
  have g0 := (mul_pos hg hτ).le
  have b3 := mul_le_mul_of_nonneg_left b g0
  have b4 := mul_le_mul_of_nonneg_left b2 g0
  have b5 := mul_nonneg g0 (sq_nonneg ‖∑ t, ξ t‖)
  have e2 : g * τβ * ((∑ t, ‖ξ t‖ ^ 2 / c.w t) / g) = τβ * ∑ t, ‖ξ t‖ ^ 2 / c.w t := by field_simp
  rw [i, Fin.sum_univ_castSucc]
  simp only [Fin.le_last, if_true]
  nlinarith [sq_nonneg ‖ψ‖]
/-- 𝒥χ' is the image of a short vector if the end fixes χ'. -/
theorem J_short (hg : 0 < g) (hE : En.IsSymmetric) {y : E} (e : En y = y) (ψ : Reg (Fin (c.n + 1)) E) :
    (⟪ψ, c.J y⟫_ℂ).re ≤ ‖c.B En Mk g ψ‖ * (2 * (c.n + 1) * ‖y‖) := by
  obtain ⟨x, nx, hx⟩ := c.pair (En := En) (Mk := Mk) hg (fun j => ((-(((j : ℝ) + 1) / (c.n + 1)) : ℝ) : ℂ) • y) y fun _ => 0
  have i : (⟪ψ, c.J y⟫_ℂ).re = (⟪c.B En Mk g ψ, ((√(c.n + 1) : ℝ) : ℂ) • x⟫_ℂ).re := by
    rw [re_smul_right, hx, inner_J, hE, e]
    simp only [re_smul_right, neg_mul, Finset.sum_neg_distrib, inner_zero_right, Complex.zero_re, Finset.sum_const_zero]
    ring
  rw [i]
  refine (re_le _ _).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
    two_ne_zero).1 ?_) (norm_nonneg _))
  have n0 : (0 : ℝ) < c.n + 1 := by positivity
  have a : ∑ j : Fin c.n, (-(((j : ℝ) + 1) / (c.n + 1))) ^ 2 ≤ (c.n : ℝ) / 2 := by
    refine (Finset.sum_le_sum (g := fun j : Fin c.n => ((j : ℝ) + 1) / (c.n + 1)) fun j _ => ?_).trans (le_of_eq ?_)
    · have : (j : ℝ) ≤ c.n := by exact_mod_cast j.2.le
      rw [neg_sq, sq]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one n0).2 (by linarith))
    · rw [← Finset.sum_div, gauss]; field_simp
  rw [nsmul, Real.sq_sqrt n0.le, nx]
  simp only [nsmul, ← Finset.sum_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Finset.sum_const_zero, add_zero]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (sq_nonneg ‖y‖)) n0.le
  nlinarith
/-- The read bound with the clock: the filter. -/
theorem read_filt {ι ω : E →ₗ[ℂ] F} {Mk' : T → F →ₗ[ℂ] F} {M Pl Pb : E →ₗ[ℂ] E} {κ : ℝ} (hκ : 3 ≤ κ) (hg : 0 < g)
    (hτ : 0 < τ) (hn : 4 * (c.n + 1) * √τ ≤ 1) (hι : PIso ι) (hω : ∀ x, ‖ω x‖ ^ 2 = ‖x‖ ^ 2) (hM : Proj M) (hPl : Proj Pl)
    (hPb : Proj Pb) (k : M * Pl = Pl * M) (lb : Pb * Pl = Pl)
    (e : ω† ∘ₗ ι = Pl * (M - ((κ⁻¹ : ℝ) : ℂ) • (1 - M))) (mk : ∀ t y, ‖Mk t (ω† y)‖ ^ 2 ≤ ‖Mk' t y‖ ^ 2)
    {χ : E} (hχ : Pl χ = χ) :
    ev (c.filt ι Mk' g τ) χ ≤ ‖(1 - M) χ‖ ^ 2 + ev (c.filt Pb Mk g τ) χ + (5 / κ + 5 * (c.n + 1) * √τ) * ‖χ‖ ^ 2 := by
  have hb : Pb χ = χ := by rw [← hχ, ← Module.End.mul_apply, lb]
  obtain ⟨ξ, hξ⟩ := ridge_attain hτ (c.B (1 - Pb) Mk g)† (c.J χ)
  rw [adjoint_adjoint] at hξ
  have r1 := ridge_le_one (pos_gram' (c.B (1 - Pb) Mk g)) hτ (c.J χ)
  rw [hξ, J_norm] at r1
  rw [ev_filt, ev_filt, proj_end hPb, hb, X, X, hξ]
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
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => wc _) (by norm_num))
      (mul_le_mul_of_nonneg_left (by rw [en]; exact (hPb.compl.le _).trans (wc _)) (by norm_num)))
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
  have q1 : 2 * (b * (‖ξ‖ + 2 * (c.n + 1) * ‖χ‖)) - b ^ 2 / τ ≤ τ * (‖ξ‖ + 2 * (c.n + 1) * ‖χ‖) ^ 2 := by
    have := div_nonneg (sq_nonneg (b - τ * (‖ξ‖ + 2 * (c.n + 1) * ‖χ‖))) hτ.le
    rw [show (b - τ * (‖ξ‖ + 2 * (c.n + 1) * ‖χ‖)) ^ 2 / τ = b ^ 2 / τ - 2 * (b * (‖ξ‖ + 2 * (c.n + 1) * ‖χ‖))
      + τ * (‖ξ‖ + 2 * (c.n + 1) * ‖χ‖) ^ 2 by field_simp; ring] at this
    linarith
  have q2 : √τ * ‖ξ‖ ≤ ‖χ‖ := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 (by
    rw [mul_pow, r2]; linarith [sq_nonneg ‖ρ‖])
  have q3 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ 4 * (c.n + 1) * √τ * ‖χ‖ by positivity)
  have q4 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (c.n + 1) * √τ * ‖χ‖ ^ 2 by positivity)
  have q5 : τ * (‖ξ‖ + 2 * (c.n + 1) * ‖χ‖) ^ 2 = τ * ‖ξ‖ ^ 2 + 4 * (c.n + 1) * √τ * ‖χ‖ * (√τ * ‖ξ‖)
      + (c.n + 1) * √τ * ‖χ‖ ^ 2 * (4 * (c.n + 1) * √τ) := by
    nth_rw 1 [← r2]; nth_rw 2 [← r2]; ring
  linarith
end Clock

end QuantumRewinding
