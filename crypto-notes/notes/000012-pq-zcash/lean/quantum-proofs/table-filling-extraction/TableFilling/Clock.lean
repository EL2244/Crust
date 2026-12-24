import TableFilling.Polynomial
/-! The clock operator: its form, Lemma 4 for abstract projectors, and Lemma 1(b). -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T T0 : ℕ} {g : ℝ}
  {Pi : E →ₗ[ℂ] E} {P : ℕ → E →ₗ[ℂ] E}

theorem ev_clock (ψ : Reg (Fin (T + 1)) E) : ev (clock T T0 g Pi P) ψ
    = 0.499 / 2 * ∑ t ∈ range T, ‖bra T (t + 1) ψ - bra T t ψ‖ ^ 2 + 0.499 * ‖bra T T ψ - Pi (bra T T ψ)‖ ^ 2
      + g * ∑ t ∈ range (T0 + 1), ‖P t (bra T t ψ)‖ ^ 2 := by
  have s : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
  simp only [clock, edges, marks, ev_add, ev_smul, ev_sum, ev_gram']
  rw [show (range (T + 1)).filter (· % 2 = 1) = (range (T + 1)).filter (¬ · % 2 = 0) from
      filter_congr fun _ _ => by omega, sum_filter_add_sum_filter_not, sum_range_succ,
    sum_congr rfl (g := fun t => 1 / 2 * ‖bra T (t + 1) ψ - bra T t ψ‖ ^ 2) fun t ht => by
      rw [edge, if_pos (mem_range.1 ht), LinearMap.smul_apply, nsmul, s]; rfl, ← mul_sum, edge, if_neg (lt_irrefl T)]
  simp only [comp_apply, LinearMap.sub_apply, Module.End.one_apply]
  ring
theorem clock_pos (g0 : 0 ≤ g) : Pos (clock T T0 g Pi P) :=
  (((Pos.sum _ fun _ _ => pos_gram' _).add (Pos.sum _ fun _ _ => pos_gram' _)).smul (by norm_num)).add
    ((Pos.sum _ fun _ _ => pos_gram' _).smul g0)
theorem bra_hist (t : ℕ) (x : E) : bra T t (hist T x) = (((√(T + 1))⁻¹ : ℝ) : ℂ) • x := rfl
theorem hist_sq : ((√((T : ℝ) + 1))⁻¹) ^ 2 = ((T : ℝ) + 1)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
theorem hist_norm (x : E) : ‖hist T x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [hist, col_norm]
  simp only [LinearMap.smul_apply, nsmul, Module.End.one_apply, hist_sq, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; field_simp
theorem sum_bra (f : E → ℕ → ℝ) (ψ : Reg (Fin (T + 1)) E) :
    ∑ t ∈ range (T + 1), f (bra T t ψ) t = ∑ i : Fin (T + 1), f (ψ i) i := by
  rw [sum_range]
  exact sum_congr rfl fun i _ => by simp [bra, cmp_apply]
/-- Lemma 4(b). -/
theorem clock_confined (hT : T0 ≤ T) (g0 : 0 ≤ g) {e : ℝ} (e0 : 0 ≤ e) (x : E) (hx : Pi x = x)
    (h : ∀ t, ‖P t x‖ ^ 2 ≤ e * ‖x‖ ^ 2) : ev (clock T T0 g Pi P) (hist T x) ≤ g * e * ‖x‖ ^ 2 := by
  rw [ev_clock]
  simp only [bra_hist, map_smul, hx, sub_self, norm_zero, nsmul, hist_sq, ← mul_sum]
  have s := sum_le_card_nsmul (range (T0 + 1)) _ _ fun t _ => h t
  rw [card_range, nsmul_eq_mul] at s
  have t : ((T0 + 1 : ℕ) : ℝ) ≤ T + 1 := by exact_mod_cast Nat.succ_le_succ hT
  have : ((T : ℝ) + 1)⁻¹ * ∑ t ∈ range (T0 + 1), ‖P t x‖ ^ 2 ≤ e * ‖x‖ ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact s.trans (mul_le_mul_of_nonneg_right t (by positivity))
  have := mul_le_mul_of_nonneg_left this g0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero]
  linarith

theorem gram_comm {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] {N : E →ₗ[ℂ] G}
    {D : E →ₗ[ℂ] E} {C : G →ₗ[ℂ] G} (hD : D.IsSymmetric) (hC : C.IsSymmetric) (h : N ∘ₗ D = C ∘ₗ N) :
    Commute D (N† ∘ₗ N) := by
  have a := congrArg adjoint h
  rw [adjoint_comp, adjoint_comp, sym_adj hD, sym_adj hC] at a
  show D ∘ₗ N† ∘ₗ N = (N† ∘ₗ N) ∘ₗ D
  rw [← comp_assoc, a, comp_assoc, ← h, comp_assoc]
theorem reject_comm {D : E →ₗ[ℂ] E} (hD : D.IsSymmetric) (c1 : D * Pi = Pi * D) (c2 : ∀ t, D * P t = P t * D) (L : ℕ) (A : ℝ) :
    (reject L A (clock T T0 g Pi P) ∘ₗ hist T) ∘ₗ D = amp D ∘ₗ reject L A (clock T T0 g Pi P) ∘ₗ hist T := by
  have s : (amp D : Reg (Fin (T + 1)) E →ₗ[ℂ] _).IsSymmetric := sym_of_adj (by rw [adj_amp, sym_adj hD])
  have b : ∀ t x, bra T t (amp D x) = D (bra T t x) := fun _ _ => rfl
  have e : ∀ c, Commute (amp D) (edges T Pi c) := fun c => Commute.sum_right _ _ _ fun t _ =>
    gram_comm s hD (by
      ext1 x
      have := LinearMap.congr_fun c1 (bra T T x)
      rw [edge]; split_ifs
      · simp only [comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, b, map_smul, map_sub]
      · simp only [comp_apply, LinearMap.sub_apply, b, map_sub, Module.End.one_apply]
        exact congrArg _ this.symm)
  have m : Commute (amp D) (marks T T0 P) := Commute.sum_right _ _ _ fun t _ =>
    gram_comm s hD (LinearMap.ext fun x => (LinearMap.congr_fun (c2 t) (bra T t x)).symm)
  have c : Commute (amp D) (clock T T0 g Pi P) := (((e 0).add_right (e 1)).smul_right _).add_right (m.smul_right _)
  have r : Commute (amp D) (reject L A (clock T T0 g Pi P)) := by
    refine Commute.smul_right ?_ _
    rw [Polynomial.aeval_eq_sum_range]
    exact Commute.sum_right _ _ _ fun i _ => ((((Commute.one_right _).sub_right
      ((Commute.ofNat_right _ 2).mul_right c)).smul_right _).pow_right i).smul_right _
  have h : hist T ∘ₗ D = amp D ∘ₗ hist T := by
    ext1 x; ext1 i; simp only [hist, comp_apply, col_ap, amp_ap, LinearMap.smul_apply, map_smul, Module.End.one_apply]
  rw [comp_assoc, h, ← comp_assoc, ← comp_assoc]
  exact congrArg (· ∘ₗ hist T) r.symm.eq

/-- Lemma 1(b), for the test that rejects with the Kraus operator K. -/
theorem passes_rarely {K : E →ₗ[ℂ] E} (hK : ∀ x, ‖K x‖ ^ 2 ≤ ‖x‖ ^ 2) {a x : E} (h : (⟪a, x⟫_ℂ).re = ‖a‖ ^ 2) {e χ : ℝ}
    (e0 : 0 ≤ e) (χ0 : 0 < χ) (ha : ‖a‖ ^ 2 - ‖K a‖ ^ 2 ≤ e * ‖a‖ ^ 2) :
    ‖a‖ ^ 2 ≤ (1 + χ) * ‖K x‖ ^ 2 + (1 + 1 / χ) * e * ‖x‖ ^ 2 := by
  have d := discrim_le_zero (a := ‖a‖ ^ 2 - ‖K a‖ ^ 2) (b := 2 * (‖a‖ ^ 2 - (⟪K a, K x⟫_ℂ).re))
    (c := ‖x‖ ^ 2 - ‖K x‖ ^ 2) fun t => by
      have := hK ((t : ℂ) • a + x)
      rw [map_add, map_smul, nadd, nadd, nsmul, nsmul, re_smul_left, re_smul_left, h] at this
      nlinarith
  have p := two_re (K a) (K x) (c := 1 + χ) (by linarith)
  have s := Real.sq_sqrt e0
  have B : ‖a‖ ^ 2 - (⟪K a, K x⟫_ℂ).re ≤ ‖a‖ * (√e * ‖x‖) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_le_mul ha (sub_le_self (‖x‖ ^ 2) (sq_nonneg ‖K x‖)) (sub_nonneg.2 (hK x)) (by positivity)
    unfold discrim at d
    rw [mul_pow, mul_pow, s]; nlinarith
  have q : ‖K a‖ ^ 2 / (1 + χ) ≤ ‖a‖ ^ 2 / (1 + χ) := div_le_div_of_nonneg_right (hK a) (by linarith)
  have r : 2 * (‖a‖ * (√e * ‖x‖)) ≤ (‖a‖ ^ 2 - ‖a‖ ^ 2 / (1 + χ)) + (1 + 1 / χ) * (√e * ‖x‖) ^ 2 := by
    generalize √e * ‖x‖ = y
    have : (‖a‖ ^ 2 - ‖a‖ ^ 2 / (1 + χ)) + (1 + 1 / χ) * y ^ 2 - 2 * (‖a‖ * y)
      = ((1 + χ) * y - χ * ‖a‖) ^ 2 / (χ * (1 + χ)) := by field_simp; ring
    have : 0 ≤ ((1 + χ) * y - χ * ‖a‖) ^ 2 / (χ * (1 + χ)) := by positivity
    linarith
  rw [mul_pow, s] at r
  linarith

/-- The relations among the projectors of one pair b, in the frame of time T₀. -/
structure Block (T0 : ℕ) (v : ℝ) (V Pi : E →ₗ[ℂ] E) (P P' X : ℕ → E →ₗ[ℂ] E) : Prop where
  hV : Proj V
  hPi : Proj Pi
  hP : ∀ t, Proj (P t)
  hP' : ∀ t, Proj (P' t)
  hX : ∀ t, Proj (X t)
  dens : ∀ t, P t * V * P t = (v : ℂ) • P t
  P'V : ∀ t, P' t * (V * P t) = V * P t
  XV : ∀ t, X t * V = V * X t
  XP : ∀ t, X t * P t = P t * X t
  XP1 : ∀ t < T0, X t * P (t + 1) = P (t + 1) * X t
  off : ∀ t < T0, ∀ x, X t x = 0 → P (t + 1) x = P t x
  XX : ∀ t < T0, X t * X (t + 1) = X (t + 1) * X t
  PiV : Pi * V = Pi
  PiX : Pi * X T0 = Pi

section real
attribute [local instance] InnerProductSpace.complexToReal
/-- A complex operator as a real one. -/
def toR (X : E →ₗ[ℂ] E) : E →ₗ[ℝ] E where
  toFun := X
  map_add' := X.map_add
  map_smul' c x := X.map_smul (c : ℂ) x
theorem toR_proj {X : E →ₗ[ℂ] E} (h : Proj X) : RealClock.Proj (toR X) :=
  ⟨fun x y => congrArg Complex.re (h.sym x y), h.ap⟩
theorem H_eq (ψ : Reg (Fin (T + 1)) E) : RealClock.H (range (T0 + 1)) T g (toR Pi) (fun t => toR (P t)) (fun t => bra T t ψ)
    = ev (clock T T0 g Pi P) ψ := by rw [ev_clock]; rfl
theorem clock_le (hPi : Proj Pi) (hP : ∀ t, Proj (P t)) (hT : T0 ≤ T) (g0 : 0 ≤ g) (g1 : g ≤ 0.001)
    (ψ : Reg (Fin (T + 1)) E) : ev (clock T T0 g Pi P) ψ ≤ 0.999 * ‖ψ‖ ^ 2 := by
  have := RealClock.H_le (toR_proj hPi) (fun t => toR_proj (hP t)) (range_mono (Nat.succ_le_succ hT)) g0 g1
    fun t => bra T t ψ
  rwa [H_eq, RealClock.ip_self, sum_bra (fun x _ => ‖x‖ ^ 2), ← reg_norm] at this
/-- 0 ≤ H ≤ 0.999. -/
def Rng (H : E →ₗ[ℂ] E) : Prop := Pos H ∧ ∀ x, ev H x ≤ 0.999 * ‖x‖ ^ 2
theorem clock_rng (hPi : Proj Pi) (hP : ∀ t, Proj (P t)) (hT : T0 ≤ T) (g0 : 0 ≤ g) (g1 : g ≤ 0.001) :
    Rng (clock T T0 g Pi P) := ⟨clock_pos g0, clock_le hPi hP hT g0 g1⟩
/-- Lemma 4(a). -/
theorem potential {ι : Type} [Fintype ι] {q r v b : ℝ} {V Pi : ι → E →ₗ[ℂ] E} {P P' X : ι → ℕ → E →ₗ[ℂ] E} {φ : ι → E}
    (blk : ∀ i, Block T0 v (V i) (Pi i) (P i) (P' i) (X i)) (init : ∀ i, P i 0 (φ i) = φ i) (hT : T0 ≤ T) (q0 : 0 ≤ q)
    (qT : q ≤ T) (r1 : 1 ≤ r) (v0 : 0 < v) (v1 : v ≤ 1) (b0 : 0 < b) (one : ∀ t < T0, ∑ i, ‖X i t (φ i)‖ ^ 2 ≤ 1)
    (hq : ∑ t ∈ range T0, ∑ i, ‖X i t (φ i)‖ ^ 2 ≤ q) (out : ∑ i, ‖X i T0 (φ i)‖ ^ 2 ≤ r)
    (hb : ∑ i, ‖Pi i (φ i)‖ ^ 2 ≤ r * b) : ∃ R : ι → ℝ, (∀ i, 0 ≤ R i) ∧ ∑ i, R i ≤ RealClock.Phi0 T q r v b * b ∧
      ∀ i ψ, (⟪ψ, hist T (Pi i (φ i))⟫_ℂ).re ^ 2 ≤ R i * ev (clock T T0 (RealClock.pg T q r v) (Pi i) (P' i)) ψ := by
  have h : RealClock.Adv T0 T (range (T0 + 1)) q r v b (fun i => toR (V i)) (fun i => toR (Pi i))
      (fun i t => toR (P i t)) (fun i t => toR (P' i t)) (fun i t => toR (X i t)) φ :=
    { blk := fun i =>
        { hV := toR_proj (blk i).hV, hPi := toR_proj (blk i).hPi, hP := fun t => toR_proj ((blk i).hP t)
          hP' := fun t => toR_proj ((blk i).hP' t), hX := fun t => toR_proj ((blk i).hX t)
          dens := ⟨v, v0.le, le_rfl, fun t => LinearMap.congr_fun ((blk i).dens t)⟩
          P'V := fun t => LinearMap.congr_fun ((blk i).P'V t), XV := fun t => LinearMap.congr_fun ((blk i).XV t)
          XP := fun t => LinearMap.congr_fun ((blk i).XP t), XP1 := fun t ht => LinearMap.congr_fun ((blk i).XP1 t ht)
          off := (blk i).off, XX := fun t ht => LinearMap.congr_fun ((blk i).XX t ht)
          PiV := LinearMap.congr_fun (blk i).PiV, PiX := LinearMap.congr_fun (blk i).PiX }
      mk' := fun i => ⟨Subset.refl _, fun t ht n => absurd (mem_range.2 (Nat.lt_succ_of_le ht)) n⟩
      init := init, hT := hT, q0 := q0, qT := qT, r1 := r1, v0 := v0, v1 := v1, b0 := b0, one := one, hq := hq
      out := out, hb := hb }
  obtain ⟨R, a, c, d⟩ := h.clock_potential_bound
  refine ⟨R, a, c, fun i ψ => ?_⟩
  have := d i fun t => bra T t ψ
  rw [H_eq] at this
  refine le_of_eq_of_le (congrArg (· ^ 2) ?_) this
  rw [RealClock.ip, PiLp.inner_apply, Complex.re_sum,
    sum_bra (fun x t => inner ℝ x (RealClock.J T (toR (Pi i) (φ i)) t))]
  refine sum_congr rfl fun t _ => ?_
  rw [RealClock.J, one_div]
  rfl
end real

end TableFilling
