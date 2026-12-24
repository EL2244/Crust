import QuantumEngine.RootMeanBound
/-! The cover and the start on the clock, abstractly. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem rnd {c ν s a r w B : ℝ} (c0 : 0 < c) (α1 : 1 < c ^ 2 * ν) (h : c * s ^ 2 ≤ s * a + r * s * w + B) :
    s ^ 2 ≤ ν * a ^ 2 + ν * r ^ 2 / (c ^ 2 * ν - 1) * w ^ 2 + 2 * B / c := by
  have k1 : (c * s) ^ 2 ≤ (a + r * w) ^ 2 + 2 * (c * B) := by
    nlinarith [mul_le_mul_of_nonneg_left h c0.le, sq_nonneg (c * s - (a + r * w))]
  have d0 : 0 < c ^ 2 * ν - 1 := sub_pos.2 α1
  have k2 : 0 ≤ ((c ^ 2 * ν - 1) * a - r * w) ^ 2 / (c ^ 2 * ν - 1) := by positivity
  refine le_of_mul_le_mul_left (a := c ^ 2) ((mul_pow _ _ _).ge.trans (k1.trans ((le_add_of_nonneg_right k2).trans_eq ?_)))
    (by positivity)
  field_simp; ring
theorem le_of_sq {x y : ℝ} (y0 : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := (abs_le_of_sq_le_sq' h y0).2
namespace Line
variable {T : Type} [Fintype T] (c : Line T)
/-- J'χ = √W χ at the last vertex. -/
def Jp : E →ₗ[ℂ] Reg (Fin (c.n + 1)) E := ((√(c.n + 1) : ℝ) : ℂ) • (QuantumRewinding.cmp (Fin.last c.n))†
theorem inner_Jp (ψ : Reg (Fin (c.n + 1)) E) (χ : E) : (⟪ψ, c.Jp χ⟫_ℂ).re = √(c.n + 1) * (⟪ψ (Fin.last c.n), χ⟫_ℂ).re := by
  rw [Jp, LinearMap.smul_apply, re_smul_right, adjoint_inner_right]; rfl
theorem J_Jp (x y : E) : (⟪c.J x, c.Jp y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  rw [inner_Jp, J_ap, re_smul_left, mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.2 (by positivity))]
theorem flat {En : E →ₗ[ℂ] E} {Mk : T → E →ₗ[ℂ] E} {g : ℝ} (g0 : 0 ≤ g) {ψ : Reg (Fin (c.n + 1)) E} {x : E}
    (h : ψ (Fin.last c.n) = c.J x (Fin.last c.n)) : 2 * ‖ψ - c.J x‖ ^ 2 ≤ c.h * (c.n + 1) ^ 2 * ev (c.X En Mk g) ψ := by
  have h0 := c.h0
  have p := c.parts (fun j => j) (fun j => (ψ - c.J x) j) ψ
  have e : ‖ψ - c.J x‖ ^ 2 = ∑ t, (⟪ψ t, (ψ - c.J x) t⟫_ℂ).re - (⟪ψ (Fin.last c.n), ∑ t, (ψ - c.J x) t⟫_ℂ).re := by
    rw [reg_norm, inner_sum, Complex.re_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by rw [← Complex.sub_re, ← inner_sub_left, h, ← nsq]; rfl
  have gs : ∀ n : ℕ, ∑ j : Fin n, ((j : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 / 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; push_cast; linarith
  have one : ∀ j : Fin c.n, -(2 * (⟪ψ j.succ - ψ j.castSucc, ∑ t, if t ≤ j.castSucc then (ψ - c.J x) t else 0⟫_ℂ).re)
      ≤ ((j : ℝ) + 1) * ‖ψ - c.J x‖ ^ 2 / ((c.n + 1) ^ 2 / 2) + (c.n + 1) ^ 2 / 2 * ‖ψ j.succ - ψ j.castSucc‖ ^ 2 := fun j => by
    have t := two_re (∑ t, if t ≤ j.castSucc then (ψ - c.J x) t else 0) (-(ψ j.succ - ψ j.castSucc))
      (c := (c.n + 1) ^ 2 / 2) (by positivity)
    rw [inner_neg_right, Complex.neg_re, norm_neg, re_symm, mul_neg] at t
    refine t.trans (add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl)
    rw [← sum_filter, reg_norm, ← Nat.cast_succ]
    refine (LayerBudget.norm_grp _ _ (k := j + 1) (le_of_eq ?_)).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) (by positivity))
    rw [show (univ.filter fun t => t ≤ j.castSucc) = Finset.Iic j.castSucc by ext; simp, Fin.card_Iic, Fin.val_castSucc]
  have s := sum_le_sum fun j (_ : j ∈ univ) => one j
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_mul] at s
  have u : (∑ j : Fin c.n, ((j : ℝ) + 1)) * ‖ψ - c.J x‖ ^ 2 / ((c.n + 1) ^ 2 / 2) ≤ ‖ψ - c.J x‖ ^ 2 := by
    rw [div_le_iff₀' (by positivity)]; exact mul_le_mul_of_nonneg_right (gs _) (sq_nonneg _)
  have w : ∑ j : Fin c.n, ‖ψ j.succ - ψ j.castSucc‖ ^ 2 ≤ c.h * ev (c.X En Mk g) ψ := by
    rw [X, ev_gram', c.B_norm g0, ← inv_mul_le_iff₀ h0, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (by positivity) (mul_nonneg g0 (sum_nonneg fun t _ =>
      mul_nonneg (c.pos t).le (sq_nonneg _))))
  linarith [mul_le_mul_of_nonneg_left w (sq_nonneg ((c.n : ℝ) + 1))]
theorem startK {κ : Reg (Fin (c.n + 1)) E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} {En : E →ₗ[ℂ] E} {Mk : T → E →ₗ[ℂ] E} {g ν τ cc Gl a : ℝ}
    (hκ : κ† ∘ₗ κ = 1) (hY : Proj Y) (hX : κ† ∘ₗ Y ∘ₗ κ = c.X En Mk g) (g0 : 0 < g) (ν0 : 0 < ν) (t0 : 0 < τ)
    (t1 : τ ≤ 1 / 2 ^ 20) (t2 : 2 * √τ ≤ 1 / (c.n + 1)) (hG : Gl ≤ ν * τ) (a0 : 0 < a) (y : E) :
    ∃ v : F, κ† v = (cc : ℂ) • c.Jp y ∧ ν * ‖(1 - Y) v‖ ^ 2 + Gl * ‖v‖ ^ 2 ≤ cc ^ 2 * ν *
      (1.002 * (1 + a) * ev (ridge τ (c.X En Mk g)) (c.J y) + (1 + 1 / a) * (c.h * τ * (c.n + 1) ^ 2 / 3) * ‖y‖ ^ 2) := by
  have n0 : (0 : ℝ) < c.n + 1 := by positivity
  have h0 := c.h0
  have kn : ∀ x, ‖κ x‖ ^ 2 = ‖x‖ ^ 2 := fun x => by rw [← ev_gram', hκ, ev_one]
  have g2 : (Y ∘ₗ κ)† ∘ₗ (Y ∘ₗ κ)†† = c.X En Mk g := by
    rw [adjoint_adjoint, adjoint_comp, sym_adj hY.sym, ← hX]; ext1 x; simp only [comp_apply, hY.ap]
  obtain ⟨ξ, hξ⟩ := ridge_attain t0 (Y ∘ₗ κ)† (c.Jp y)
  rw [g2, adjoint_comp, sym_adj hY.sym, comp_apply] at hξ
  have up : ev (ridge τ (c.X En Mk g)) (c.Jp y) ≤ (1 + a) * ev (ridge τ (c.X En Mk g)) (c.J y)
      + (1 + 1 / a) * (c.h * τ * (c.n * (c.n + 1)) / 3) * ‖y‖ ^ 2 := by
    obtain ⟨ζ, hζ⟩ := ridge_attain t0 (c.B En Mk g)† (c.J y)
    rw [adjoint_adjoint] at hζ
    obtain ⟨x, nx, hx⟩ := c.pair (En := En) (Mk := Mk) g0 (fun j => (((((j : ℝ) + 1) / (c.n + 1)) : ℝ) : ℂ) • y) 0 fun _ => 0
    simp only [nsmul, ← Finset.sum_mul, norm_zero, zero_pow two_ne_zero, zero_div, Finset.sum_const_zero, add_zero, mul_zero,
      div_pow, ← sum_div] at nx
    have gs : ∀ n : ℕ, ∑ j : Fin n, ((j : ℝ) + 1) ^ 2 ≤ (n : ℝ) * (n + 1) ^ 2 / 3 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [X, hζ]
    refine ridge_up _ t0 _ fun ψ => ?_
    have i : (⟪ψ, c.Jp y⟫_ℂ).re = (⟪ψ, c.J y⟫_ℂ).re + (⟪c.B En Mk g ψ, ((√(c.n + 1) : ℝ) : ℂ) • x⟫_ℂ).re := by
      rw [re_smul_right, hx, inner_J, inner_Jp]
      simp only [re_smul_right, inner_zero_right, Complex.zero_re, Finset.sum_const_zero]
      ring
    have a1 := two_re ψ (c.J y - (c.B En Mk g)† ζ) one_pos
    have a2 := two_re (c.B En Mk g ψ) ζ (show 0 < (1 + a) * τ by positivity)
    have a3 := two_re (c.B En Mk g ψ) (((√(c.n + 1) : ℝ) : ℂ) • x) (show 0 < (1 + 1 / a) * τ by positivity)
    rw [nsmul, Real.sq_sqrt n0.le] at a3
    rw [inner_sub_right, Complex.sub_re, adjoint_inner_right] at a1
    have a5 : ∀ b : ℝ, b / τ = b / ((1 + a) * τ) + b / ((1 + 1 / a) * τ) := fun b => by field_simp; ring
    have a6 : ‖x‖ ^ 2 ≤ c.h * (c.n / 3 * ‖y‖ ^ 2) := by
      rw [nx]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2
        ((gs _).trans_eq (by ring))) (sq_nonneg _)) h0.le
    have a7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a6 n0.le) (show 0 ≤ (1 + 1 / a) * τ by positivity)
    rw [i, a5]
    linarith [mul_nonneg a0.le (sq_nonneg ‖c.J y - (c.B En Mk g)† ζ‖)]
  refine ⟨(cc : ℂ) • (Y ξ + κ (c.Jp y - κ† (Y ξ))), by
    rw [map_smul, map_add, show ∀ x, κ† (κ x) = x from LinearMap.congr_fun hκ, add_sub_cancel], ?_⟩
  have a1 : ‖(1 - Y) (Y ξ + κ (c.Jp y - κ† (Y ξ)))‖ ^ 2 ≤ ‖c.Jp y - κ† (Y ξ)‖ ^ 2 := by
    rw [map_add, show (1 - Y) (Y ξ) = 0 by simp [hY.ap], zero_add]
    exact (hY.compl.le _).trans_eq (kn _)
  have a2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (Y ξ) (κ (c.Jp y - κ† (Y ξ)))).trans
    (add_le_add (hY.le' _) (le_of_sq (norm_nonneg _) (kn _).le))) 2
  have a3 := mul_le_mul hG a2 (sq_nonneg _) (mul_pos ν0 t0).le
  rw [map_smul, nsmul, nsmul, mul_left_comm ν, mul_left_comm Gl, ← mul_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul_of_nonneg_left a1 ν0.le) a3).trans ?_) (sq_nonneg _)
  rw [mul_assoc ν, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ν0.le
  rw [hξ] at up
  have F0 := (ridge_pos (pos_gram' (c.B En Mk g)) t0).nonneg (c.J y)
  have q := Real.sq_sqrt t0.le
  have r0 := Real.sqrt_nonneg τ
  have r1 : √τ ≤ 0.001 := Real.sqrt_le_iff.2 ⟨by norm_num, t1.trans (by norm_num)⟩
  rw [le_div_iff₀ n0] at t2
  generalize ‖c.Jp y - κ† (Y ξ)‖ = z at *
  have b1 : z ^ 2 + τ * (‖ξ‖ + z) ^ 2 ≤ (1 + 2 * √τ) * (z ^ 2 + τ * ‖ξ‖ ^ 2) := by
    generalize √τ = r at *
    subst q
    nlinarith [mul_nonneg r0 (sq_nonneg (r * ‖ξ‖ - z)), mul_nonneg r0 (sq_nonneg (r * ‖ξ‖)),
      mul_nonneg (mul_nonneg r0 (show 0 ≤ 1 - r by linarith)) (sq_nonneg z)]
  refine (b1.trans (mul_le_mul_of_nonneg_left up (by positivity))).trans ?_
  rw [mul_add (1 + 2 * √τ), mul_assoc 1.002]
  refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) F0)) ?_
  exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right (show (1 + 2 * √τ) * c.n ≤ c.n + 1 by linarith)
    (show 0 ≤ (1 + 1 / a) * (c.h * τ * (c.n + 1) / 3) * ‖y‖ ^ 2 by positivity)).trans_eq (by ring))
set_option maxHeartbeats 800000 in
theorem coverK {I : Type} [Fintype I] [DecidableEq I] {E' F' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [FiniteDimensional ℂ E'] [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    {b : I → E →ₗ[ℂ] E'} {κ : I → Reg (Fin (c.n + 1)) E' →ₗ[ℂ] F} {Y : I → F →ₗ[ℂ] F} {En : I → E' →ₗ[ℂ] E'}
    {Mk : I → T → E' →ₗ[ℂ] E'} {D : I → E →ₗ[ℂ] E} {s ε cc G : I → ℝ} {ν e0 ϰ : ℝ} {i0 : I} {ι : E →ₗ[ℂ] F'}
    {ω : E' →ₗ[ℂ] F'} {En' : F' →ₗ[ℂ] F'} {Mk' : T → F' →ₗ[ℂ] F'} {Tr : E →ₗ[ℂ] E}
    (hb : ∀ i y, ‖b i y‖ ≤ ‖y‖) (hκ : ∀ i, (κ i)† ∘ₗ κ i = 1) (hY : ∀ i, Proj (Y i))
    (hX : ∀ i, (κ i)† ∘ₗ Y i ∘ₗ κ i = c.X (En i) (Mk i) ((c.n + 1) * s i)) (hD : ∀ i, Proj (D i))
    (bad : ∀ i y, En i (b i (D i y)) = 0 ∧ ∑ t, c.w t * ‖Mk i t (b i (D i y))‖ ^ 2 ≤ ε i * ‖D i y‖ ^ 2)
    (s0 : ∀ i, 0 ≤ s i) (ε0 : ∀ i, 0 ≤ ε i) (c0 : ∀ i, 0 < cc i) (ν0 : 0 < ν) (α1 : ∀ i, 1 < cc i ^ 2 * ν)
    (hG : ∀ i, 1 + ν * (s i * ε i) / (cc i ^ 2 * ν - 1) + (if i = i0 then 2 / (cc i ^ 2 * ν) else 0) ≤ G i)
    (ϰ0 : 0 < ϰ) (he : 7 / ϰ + 4 * √(c.h * (c.n + 1) ^ 2 / ν) ≤ e0) (hT : Proj Tr) (cm : Commute Tr (D i0))
    (blockCl : ∀ y, ‖ω† y‖ ^ 2 ≤ ‖y‖ ^ 2 ∧ ‖En i0 (ω† y)‖ ^ 2 ≤ ‖En' y‖ ^ 2 ∧ ∀ t, ‖Mk i0 t (ω† y)‖ ^ 2 ≤ ‖Mk' t y‖ ^ 2)
    {χ : E} {ψ : Reg (Fin (c.n + 1)) F'} {v : I → F} (on : ∀ i, (b i)† (b i χ) = χ) (hι : ‖ι χ‖ = ‖χ‖)
    (rd : ω† (ι χ) = b i0 (Tr χ - ((ϰ⁻¹ : ℝ) : ℂ) • (1 - Tr) χ)) (tψ : ψ (Fin.last c.n) = c.J (ι χ) (Fin.last c.n))
    (tv : ∀ i, (κ i)† (v i) = (cc i : ℂ) • c.Jp (b i (((√2 : ℝ) : ℂ) • χ)))
    (low : ν * ev (c.X En' Mk' ((c.n + 1) * s i0)) ψ + ∑ i, ν * ‖(1 - Y i) (v i)‖ ^ 2 ≤ ‖χ‖ ^ 2 + ‖ψ‖ ^ 2 + ∑ i, ‖v i‖ ^ 2) :
    ‖χ‖ ^ 2 + ‖ψ‖ ^ 2 + ∑ i, ‖v i‖ ^ 2 + 2 * ∑ i, ‖(if i = i0 then Tr + D i * (1 - Tr) else D i) χ‖ ^ 2
      ≤ ν * ev (c.X En' Mk' ((c.n + 1) * s i0)) ψ + ∑ i, (ν * ‖(1 - Y i) (v i)‖ ^ 2 + G i * ‖v i‖ ^ 2)
        + e0 * (‖χ‖ ^ 2 + ‖ψ‖ ^ 2 + ∑ i, ‖v i‖ ^ 2) + 2 * ‖χ‖ ^ 2 := by
  have n0 : (0 : ℝ) < c.n + 1 := by positivity
  have h0 := c.h0
  have g0 : ∀ i, 0 ≤ (c.n + 1) * s i := fun i => mul_nonneg n0.le (s0 i)
  have x0 : 0 ≤ ev (c.X En' Mk' ((c.n + 1) * s i0)) ψ := (pos_gram' _).nonneg _
  have q2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  set z := ((√2 : ℝ) : ℂ) • χ with hz
  clear_value z
  have pair : ∀ i g, cc i * (⟪g, c.Jp (b i z)⟫_ℂ).re ≤ ‖g‖ * ‖(1 - Y i) (v i)‖
      + ‖c.B (En i) (Mk i) ((c.n + 1) * s i) g‖ * ‖v i‖ := fun i g => by
    rw [← re_smul_right, ← tv, adjoint_inner_right, show ⟪κ i g, v i⟫_ℂ = ⟪κ i g, (1 - Y i) (v i)⟫_ℂ + ⟪Y i (κ i g), v i⟫_ℂ by
      rw [(hY i).sym, ← inner_add_right]; simp, Complex.add_re]
    refine add_le_add ((re_le _ _).trans (mul_le_mul_of_nonneg_right (le_of_sq (norm_nonneg _) (le_of_eq ?_)) (norm_nonneg _)))
      ((re_le _ _).trans (mul_le_mul_of_nonneg_right (le_of_sq (norm_nonneg _) (le_of_eq ?_)) (norm_nonneg _)))
    · rw [← ev_gram', hκ, ev_one]
    · rw [← (hY i).ev_eq, ← ev_conj, hX, X, ev_gram']
  have jn : ∀ i y, ‖c.J (b i y)‖ ≤ ‖y‖ := fun i y => (le_of_sq (norm_nonneg _) (c.J_norm _).le).trans (hb i y)
  have ji : ∀ i y, (⟪c.J (b i y), c.Jp (b i z)⟫_ℂ).re = (⟪y, z⟫_ℂ).re := fun i y => by
    rw [J_Jp, ← adjoint_inner_right, hz, map_smul, map_smul, on]
  have jb : ∀ i y, ‖c.B (En i) (Mk i) ((c.n + 1) * s i) (c.J (b i (D i y)))‖ ≤ √(s i * ε i) * ‖D i y‖ := fun i y =>
    le_of_sq (by positivity) (by
      rw [c.B_J (g0 i) (bad i y).1, mul_pow, Real.sq_sqrt (mul_nonneg (s0 i) (ε0 i)), mul_div_cancel_left₀ _ n0.ne', mul_assoc]
      exact mul_le_mul_of_nonneg_left (bad i y).2 (s0 i))
  have pe : ∀ {R : E →ₗ[ℂ] E}, Proj R → (⟪R z, z⟫_ℂ).re = ‖R z‖ ^ 2 := fun h => by rw [← h.ev_eq, ev, h.sym]
  have fl := c.flat (En := En') (Mk := Mk') (g0 i0) tψ
  have sa : 0 ≤ ∑ i, ν * ‖(1 - Y i) (v i)‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have sv : 0 ≤ ∑ i, ‖v i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have a0 := single_le_sum (f := fun i => ν * ‖(1 - Y i) (v i)‖ ^ 2) (fun _ _ => by positivity) (mem_univ i0)
  have ψ1 : ‖ψ‖ ≤ ‖χ‖ + ‖ψ - c.J (ι χ)‖ := by
    refine le_trans (le_of_eq (by rw [add_sub_cancel])) ((norm_add_le (c.J (ι χ)) _).trans (add_le_add ?_ le_rfl))
    exact (le_of_sq (norm_nonneg _) (c.J_norm _).le).trans_eq hι
  obtain ⟨N, N0, hN⟩ : ∃ N, 0 ≤ N ∧ ‖χ‖ ^ 2 + ‖ψ‖ ^ 2 + ∑ i, ‖v i‖ ^ 2 = N ^ 2 :=
    ⟨√_, Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).symm⟩
  set r := √(c.h * (c.n + 1) ^ 2 / ν) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  clear_value r
  have d1 : √2 * ‖ψ - c.J (ι χ)‖ ≤ r * N := le_of_sq (by positivity) (by
    rw [mul_pow, mul_pow, q2, hr, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, mul_div_assoc]
    refine fl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [le_div_iff₀' ν0]; linarith)
  have s1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have χN : ‖χ‖ ≤ N := le_of_sq N0 (by linarith [sq_nonneg ‖ψ‖])
  have ψN : ‖ψ‖ ≤ N := le_of_sq N0 (by linarith [sq_nonneg ‖χ‖])
  have ψ2 : ‖ψ‖ ^ 2 ≤ ‖χ‖ ^ 2 + 2 * r * N ^ 2 := by
    have := mul_le_mul (show ‖ψ‖ - ‖χ‖ ≤ r * N by linarith [le_mul_of_one_le_left (norm_nonneg (ψ - c.J (ι χ))) s1])
      (add_le_add ψN χN) (by positivity) (by positivity)
    linarith
  have zn : ‖z‖ ^ 2 = 2 * ‖χ‖ ^ 2 := by rw [hz, nsmul, q2]
  have one : ∀ i, 2 * ‖(if i = i0 then Tr + D i * (1 - Tr) else D i) χ‖ ^ 2 + ‖v i‖ ^ 2
      ≤ (ν * ‖(1 - Y i) (v i)‖ ^ 2 + G i * ‖v i‖ ^ 2)
        + if i = i0 then ν * ev (c.X En' Mk' ((c.n + 1) * s i0)) ψ + (7 / ϰ + 2 * r) * N ^ 2 else 0 := fun i => by
    have g := mul_le_mul_of_nonneg_right (hG i) (sq_nonneg ‖v i‖)
    rw [show ∀ R : E →ₗ[ℂ] E, 2 * ‖R χ‖ ^ 2 = ‖R z‖ ^ 2 from fun R => by rw [hz, map_smul, nsmul, q2]]
    split_ifs at g ⊢ with e
    swap
    · have p := pair i (c.J (b i (D i z)))
      rw [ji, pe (hD i)] at p
      have k := rnd (B := 0) (c0 i) (α1 i) ((p.trans (add_le_add (mul_le_mul_of_nonneg_right (jn i _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (jb i z) (norm_nonneg _)))).trans_eq (add_zero _).symm)
      rw [Real.sq_sqrt (mul_nonneg (s0 i) (ε0 i)), mul_zero, zero_div] at k
      linarith
    subst e
    have c1 := c0 i
    have P1 := (hD i).mul hT.compl ((Commute.one_right _).sub_right cm.symm)
    have P2 : Proj (Tr + D i * (1 - Tr)) := by
      rw [show Tr + D i * (1 - Tr) = 1 - (1 - D i) * (1 - Tr) by noncomm_ring]
      exact ((hD i).compl.mul hT.compl ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right cm.symm))).compl
    have le : ‖D i ((1 - Tr) z)‖ ≤ ‖(Tr + D i * (1 - Tr)) z‖ := le_of_sq (norm_nonneg _) (P1.le_of P2 (by
      rw [add_mul, P1.idem, ← mul_assoc, cm.eq, mul_assoc, mul_sub, mul_one, hT.idem, sub_self, mul_zero, zero_add]) z)
    have e : ((√2 : ℝ) : ℂ) • amp ω† ψ + c.J (b i (D i ((1 - Tr) z))) = c.J (b i ((Tr + D i * (1 - Tr)) z
        - ((ϰ⁻¹ : ℝ) : ℂ) • (1 - Tr) z)) + ((√2 : ℝ) : ℂ) • amp ω† (ψ - c.J (ι χ)) := by
      rw [map_sub (amp ω†), amp_J, rd, hz]
      simp only [LinearMap.add_apply, Module.End.mul_apply, map_add, map_sub, map_smul]
      module
    have p := pair i (((√2 : ℝ) : ℂ) • amp ω† ψ + c.J (b i (D i ((1 - Tr) z))))
    have p1 : ‖c.B (En i) (Mk i) ((c.n + 1) * s i) (((√2 : ℝ) : ℂ) • amp ω† ψ + c.J (b i (D i ((1 - Tr) z))))‖
        ≤ √2 * √(ev (c.X En' Mk' ((c.n + 1) * s i)) ψ) + √(s i * ε i) * ‖(Tr + D i * (1 - Tr)) z‖ := by
      rw [map_add, map_smul]
      refine (norm_add_le _ _).trans (add_le_add (le_of_sq (by positivity) ?_)
        ((jb i _).trans (mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg _))))
      rw [nsmul, mul_pow, Real.sq_sqrt x0, X, ev_gram', c.B_norm (g0 i), c.B_norm (g0 i)]
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_)
        (by positivity)) (mul_le_mul_of_nonneg_left (blockCl _).2.1 (by positivity))) (mul_le_mul_of_nonneg_left
        (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ((blockCl _).2.2 t) (c.pos t).le) (g0 i))) (sq_nonneg _)
      rw [amp_ap, amp_ap, ← map_sub]; exact (blockCl _).1
    have zN : ‖(1 - Tr) z‖ ≤ 1.5 * N := (hT.compl.le' z).trans (le_of_sq (by positivity) (by nlinarith [sq_nonneg ‖ψ‖]))
    have zN2 : ‖(1 - Tr) z‖ ^ 2 ≤ 2 * N ^ 2 := (hT.compl.le z).trans (by linarith [sq_nonneg ‖ψ‖])
    have i0 : 0 ≤ ϰ⁻¹ := by positivity
    have p2 : ‖((√2 : ℝ) : ℂ) • amp ω† ψ + c.J (b i (D i ((1 - Tr) z)))‖
        ≤ ‖(Tr + D i * (1 - Tr)) z‖ + (ϰ⁻¹ * (1.5 * N) + r * N) := by
      rw [e, ← add_assoc]
      refine (norm_add_le _ _).trans (add_le_add ((jn i _).trans ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)))
        (le_trans (le_of_sq (by positivity) ?_) d1))
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg i0]; exact mul_le_mul_of_nonneg_left zN i0
      · rw [nsmul, mul_pow]; exact mul_le_mul_of_nonneg_left (amp_le (fun y => (blockCl y).1) _) (sq_nonneg _)
    have p3 := p.trans (add_le_add (mul_le_mul_of_nonneg_right p2 (norm_nonneg _)) (mul_le_mul_of_nonneg_right p1 (norm_nonneg _)))
    rw [e, inner_add_left, Complex.add_re, ji, re_smul_left, inner_Jp, amp_ap, PiLp.sub_apply, tψ, sub_self, map_zero,
      inner_zero_left, Complex.zero_re, mul_zero, mul_zero, add_zero, inner_sub_left, Complex.sub_re, re_smul_left, pe P2,
      pe hT.compl] at p3
    have aN : ‖(1 - Y i) (v i)‖ ≤ cc i * N := le_of_sq (by positivity) (le_of_mul_le_mul_left (a := ν) (by
      nlinarith [mul_le_mul_of_nonneg_right (α1 i).le (sq_nonneg N), mul_nonneg ν0.le x0]) ν0)
    have k := rnd (s := ‖(Tr + D i * (1 - Tr)) z‖) (a := ‖(1 - Y i) (v i)‖) (r := √(s i * ε i)) (w := ‖v i‖)
      (B := √2 * √(ev (c.X En' Mk' ((c.n + 1) * s i)) ψ) * ‖v i‖ + cc i * ((3.5 * ϰ⁻¹ + r) * N ^ 2)) c1 (α1 i) (by
        linarith [mul_le_mul_of_nonneg_left aN (show 0 ≤ ϰ⁻¹ * (1.5 * N) + r * N by positivity),
          mul_le_mul_of_nonneg_left zN2 (mul_nonneg c1.le i0)])
    rw [Real.sq_sqrt (mul_nonneg (s0 i) (ε0 i))] at k
    have xq := Real.sq_sqrt x0
    generalize √(ev (c.X En' Mk' ((c.n + 1) * s i)) ψ) = x at k xq
    have t1 : 0 ≤ (cc i * ν * x - √2 * ‖v i‖) ^ 2 / (cc i ^ 2 * ν) := by positivity
    rw [show (cc i * ν * x - √2 * ‖v i‖) ^ 2 / (cc i ^ 2 * ν) = ν * x ^ 2 + √2 ^ 2 / (cc i ^ 2 * ν) * ‖v i‖ ^ 2
      + (7 / ϰ + 2 * r) * N ^ 2 - 2 * (√2 * x * ‖v i‖ + cc i * ((3.5 * ϰ⁻¹ + r) * N ^ 2)) / cc i by field_simp; ring, q2, xq] at t1
    linarith
  have t := sum_le_sum fun i (_ : i ∈ univ) => one i
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos (mem_univ _)] at t
  have u := mul_le_mul_of_nonneg_right he (sq_nonneg N)
  nth_rw 2 [hN]
  linarith
end Line

end QueryEngine
