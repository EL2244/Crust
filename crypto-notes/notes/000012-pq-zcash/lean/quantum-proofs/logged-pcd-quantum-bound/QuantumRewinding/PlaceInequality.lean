import QuantumRewinding.FillBoxes
/-! Dephase as an interface, and the inequality at one place. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- The specification of Dephase for a program p that lists the returning histories. -/
structure Deph (X : E →ₗ[ℂ] E) (δ ε : ℝ) (p : Prog E E ℝ) : Prop where
  ex : ∃ g : p.H → ℝ → ℂ, (∀ h, IsFn X (g h) (p.K h)) ∧ ∀ σ, 1 / 4 ≤ σ → σ ≤ 3 / 4 →
    1 - δ ≤ ∑ h, ‖g h σ‖ ^ 2 ∧ ∑ h, ‖g h σ‖ ^ 2 ≤ 1 ∧ ∑ h, ‖g h σ‖ ^ 2 * (p.out h - σ) ^ 2 ≤ ε ^ 2

/-- 1/4 + H'/2ν'. -/
def scale (ν' : ℝ) (H' : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := ((1 / 4 : ℝ) : ℂ) • 1 + ((1 / (2 * ν') : ℝ) : ℂ) • H'
/-- e' = 2ν'(e − 1/4) clipped to [0, ν']. -/
def clip (ν' e : ℝ) : ℝ := max 0 (min ν' (2 * ν' * (e - 1 / 4)))

theorem clip_sq {ν' e l : ℝ} (hν : 0 < ν') (l0 : 0 ≤ l) (l1 : l ≤ ν') :
    (clip ν' e - l) ^ 2 ≤ (2 * ν') ^ 2 * (e - (1 / 4 + l / (2 * ν'))) ^ 2 := by
  have : (2 * ν') ^ 2 * (e - (1 / 4 + l / (2 * ν'))) ^ 2 = (2 * ν' * (e - 1 / 4) - l) ^ 2 := by
    field_simp; ring
  rw [this, clip, max_def, min_def]
  split_ifs <;> nlinarith

structure DephH (H' : E →ₗ[ℂ] E) (ν' δ ε' : ℝ) (p : Prog E E ℝ) : Prop where
  wt_le : ∀ x, p.wt x ≤ ‖x‖ ^ 2
  stop : ∀ x, ‖x‖ ^ 2 - p.wt x ≤ δ * ‖x‖ ^ 2
  energy : ∀ x, p.ex (fun _ y => ev H' y) x ≤ ev H' x
  res : ∀ x, p.ex (fun e y => ‖(clip ν' e : ℂ) • y - H' y‖ ^ 2) x ≤ ε' ^ 2 * ‖x‖ ^ 2
  inv : ∀ 𝒦 : Submodule ℂ E, (∀ v ∈ 𝒦, H' v ∈ 𝒦) → ∀ h, ∀ v ∈ 𝒦, p.K h v ∈ 𝒦

theorem scale_range {H' : E →ₗ[ℂ] E} {ν' : ℝ} (hν : 0 < ν') (hH : Pos H') (hle : ∀ x, ev H' x ≤ ν' * ‖x‖ ^ 2) :
    (scale ν' H').IsSymmetric ∧ ∀ x, 1 / 4 * ‖x‖ ^ 2 ≤ ev (scale ν' H') x ∧ ev (scale ν' H') x ≤ 3 / 4 * ‖x‖ ^ 2 := by
  refine ⟨(sym_rsmul sym_one _).add (sym_rsmul hH.sym _), fun x => ?_⟩
  rw [scale, ev_add, ev_smul, ev_smul, ev_one]
  have a := hH.nonneg x
  have b : 1 / (2 * ν') * ev H' x ≤ 1 / (2 * ν') * (ν' * ‖x‖ ^ 2) := by gcongr; exact hle x
  have c : 1 / (2 * ν') * (ν' * ‖x‖ ^ 2) = 1 / 2 * ‖x‖ ^ 2 := by field_simp
  have d : 0 ≤ 1 / (2 * ν') * ev H' x := by positivity
  constructor <;> linarith

theorem Deph.toH {H' : E →ₗ[ℂ] E} {ν' δ ε : ℝ} {p : Prog E E ℝ} (hν : 0 < ν') (hH : Pos H')
    (hle : ∀ x, ev H' x ≤ ν' * ‖x‖ ^ 2) (h : Deph (scale ν' H') δ ε p) : DephH H' ν' δ (2 * ν' * ε) p := by
  obtain ⟨g, hg, hb⟩ := h.ex
  have fn : ∀ h, IsFn H' (fun l => g h (1 / 4 + l / (2 * ν'))) (p.K h) := fun h l v hv => hg h _ v (by
    simp only [scale, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, hv, smul_smul, ← add_smul]
    congr 1; push_cast; ring)
  set hX := hH.sym
  have l0 : ∀ i, 0 ≤ el hX i := fun i => by rw [el_eq]; exact hH.nonneg _
  have l1 : ∀ i, el hX i ≤ ν' := fun i => by rw [el_eq]; simpa [eb_norm] using hle (eb hX i)
  have b := fun i => hb (1 / 4 + el hX i / (2 * ν')) (by have := l0 i; simp; positivity) (by
    have : el hX i / (2 * ν') ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [l1 i]
    linarith)
  have gen : ∀ (c : ℝ → ℝ → ℝ) (f : ℝ → E → ℝ) (_ : ∀ e y, f e y = ∑ i, c e (el hX i) * co hX y i) (x : E),
      p.ex f x = ∑ i, (∑ h, ‖g h (1 / 4 + el hX i / (2 * ν'))‖ ^ 2 * c (p.out h) (el hX i)) * co hX x i := by
    intro c f hf x
    simp only [Prog.ex, hf, fun h => (fn h).co hX x, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => by ring
  have w := gen (fun _ _ => 1) (fun _ y => ‖y‖ ^ 2) fun _ y => by simp [sum_co]
  simp only [mul_one] at w
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun 𝒦 hK h => (fn h).inv hX 𝒦 hK⟩
  · rw [Prog.wt, w, ← sum_co hX]
    exact Finset.sum_le_sum fun i _ => by nlinarith [(b i).2.1, co_nonneg hX x i]
  · rw [Prog.wt, w, ← sum_co hX, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [(b i).1, co_nonneg hX x i]
  · rw [gen (fun _ l => l) _ fun _ y => IsFn.ev hX (g := fun σ => σ) isFn_self y,
      IsFn.ev hX (g := fun σ => σ) isFn_self x]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (co_nonneg _ _ _)
    rw [← Finset.sum_mul]; nlinarith [(b i).2.1, l0 i]
  · rw [gen (fun e l => (clip ν' e - l) ^ 2) _ fun e y => ?_, ← sum_co hX, Finset.mul_sum]
    · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (co_nonneg _ _ _)
      calc _ ≤ ∑ h, (2 * ν') ^ 2 * (‖g h (1 / 4 + el hX i / (2 * ν'))‖ ^ 2
            * (p.out h - (1 / 4 + el hX i / (2 * ν'))) ^ 2) := Finset.sum_le_sum fun h _ => by
            rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (clip_sq hν (l0 i) (l1 i)) (by positivity)
        _ ≤ (2 * ν') ^ 2 * ε ^ 2 := by rw [← Finset.mul_sum]; gcongr; exact (b i).2.2
        _ = _ := by ring
    · have : IsFn H' (fun l => ((clip ν' e - l : ℝ) : ℂ)) ((clip ν' e : ℂ) • 1 - H') := fun l v hv => by
        simp [hv, sub_smul]
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply] using this.norm hX y

section place
variable {Pl Vv : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv]
/-- Contents of the boxes; none is ⊥.  Tables have the same type. -/
abbrev Bx (Pl Vv : Type) := Pl → Option Vv
variable (p : Pl) (J : E →ₗ[ℂ] F) (Θ : Vv → F →ₗ[ℂ] F)
/-- The coupling Σ_m Θ̌_m ⊗ (|m⟩⟨⊥| + |⊥⟩⟨m|)_p. -/
def cpl : Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E :=
  ∑ m, amp (J† ∘ₗ Θ m ∘ₗ J) * (mv p (some m) none + mv p none (some m))
/-- ψ = Θ ι χ_⊥. -/
def psi (Ξ : Reg (Bx Pl Vv) E) : Reg (Bx Pl Vv) F := amp (∑ m, Θ m) (amp J (mv p none none Ξ))
/-- ψ' = Σ Θ_m ι χ_m. -/
def psi' (Ξ : Reg (Bx Pl Vv) E) : Reg (Bx Pl Vv) F := ∑ m, amp (Θ m) (amp J (mv p none (some m) Ξ))
variable {J Θ}
theorem cpl_sym (h : Orth Θ) : (cpl p J Θ).IsSymmetric := fun x y => by
  simp only [cpl, LinearMap.sum_apply, Module.End.mul_apply, LinearMap.add_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [amp_sym (sym_conj J (h.proj m).sym), inner_add_left, mv_inner, mv_inner, mv_amp, mv_amp, map_add,
    inner_add_right, add_comm]
theorem cpl_comm {p' : Pl} (ne : p' ≠ p) (a b : Option Vv) : mv p' a b * cpl p J Θ = cpl p J Θ * mv p' a b :=
  Commute.sum_right _ _ _ fun _ _ => Commute.mul_right (LinearMap.ext fun ξ => mv_amp p' a b _ ξ)
    (Commute.add_right (mv_comm ne _ _ _ _) (mv_comm ne _ _ _ _))
theorem amp_psi (h : Orth Θ) (Ξ : Reg (Bx Pl Vv) E) (m : Vv) :
    amp (Θ m) (psi p J Θ Ξ) = amp (Θ m) (amp J (mv p none none Ξ)) := by
  have : Θ m * ∑ j, Θ j = Θ m := by simpa using h.mul_sum {m} univ
  ext1 β; exact LinearMap.congr_fun this _
theorem amp_absorb {ι : Type} [Fintype ι] (h : Orth Θ) (m : Vv) (y : Reg ι F) :
    amp (∑ j, Θ j) (amp (Θ m) y) = amp (Θ m) y := by
  ext1 β; exact LinearMap.congr_fun (h.absorb m) _
theorem row_bot (Ξ : Reg (Bx Pl Vv) E) : mv p none none (cpl p J Θ Ξ) = (amp J)† (psi' p J Θ Ξ) := by
  simp only [cpl, psi', LinearMap.sum_apply, Module.End.mul_apply, LinearMap.add_apply, map_sum, mv_amp, map_add,
    mv_mv, adj_amp]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [reduceCtorEq, if_false, if_true, map_zero, zero_add]; rfl
theorem row_val (h : Orth Θ) (Ξ : Reg (Bx Pl Vv) E) (m : Vv) :
    mv p none (some m) (cpl p J Θ Ξ) = (amp J)† (amp (Θ m) (psi p J Θ Ξ)) := by
  simp only [cpl, LinearMap.sum_apply, Module.End.mul_apply, LinearMap.add_apply, map_sum, mv_amp, map_add,
    mv_mv, adj_amp, amp_psi p h]
  rw [Finset.sum_eq_single m (fun j _ ne => by simp [ne.symm]) (by simp)]
  simp only [reduceCtorEq, if_false, if_true, map_zero, add_zero]; rfl
theorem mv_parse {O : Type} [Fintype O] [DecidableEq O] (a : O) (x y : Reg (Pl → O) E) : ⟪x, y⟫_ℂ = ∑ b, ⟪mv p a b x, mv p a b y⟫_ℂ := by
  have e : ∑ b, mv p b b y = y := by ext β; simp [mv_ap]
  simp only [mv_inner, mv_mv, if_true]
  rw [← inner_sum, e]
theorem tot_proj {ι : Type} [Fintype ι] (h : Orth Θ) : Proj (amp (∑ m, Θ m) : Reg ι F →ₗ[ℂ] _) :=
  blk_proj (X := fun _ => ∑ m, Θ m) fun _ => h.sum univ
theorem psi'_fix (h : Orth Θ) (Ξ : Reg (Bx Pl Vv) E) : amp (∑ m, Θ m) (psi' p J Θ Ξ) = psi' p J Θ Ξ := by
  simp only [psi', map_sum, amp_absorb h]
theorem ev_cpl (h : Orth Θ) (Ξ : Reg (Bx Pl Vv) E) :
    ev (cpl p J Θ) Ξ = 2 * (⟪psi p J Θ Ξ, psi' p J Θ Ξ⟫_ℂ).re := by
  rw [ev, mv_parse p none, Fintype.sum_option, row_bot, Complex.add_re, two_mul]
  congr 1
  · rw [adjoint_inner_right, psi, (tot_proj h).sym, psi'_fix p h]
  · rw [re_symm, psi', sum_inner]; congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [row_val p h, adjoint_inner_right, amp_sym (h.proj m).sym]
theorem ev_tot (h : Orth Θ) (Ξ : Reg (Bx Pl Vv) E) : ev (amp (J† ∘ₗ (∑ m, Θ m) ∘ₗ J)) Ξ
    = ‖psi p J Θ Ξ‖ ^ 2 + ∑ m, ‖amp (∑ j, Θ j) (amp J (mv p none (some m) Ξ))‖ ^ 2 := by
  have : ev (amp (J† ∘ₗ (∑ m, Θ m) ∘ₗ J)) Ξ = ‖amp (∑ m, Θ m) (amp J Ξ)‖ ^ 2 := by
    rw [ev_amp, reg_norm]; simp only [ev_conj, (h.sum univ).ev_eq, amp_ap]
  rw [this, ← mv_norm p none, Fintype.sum_option]; simp only [mv_amp, psi]
theorem psi'_le (h : Orth Θ) (Ξ : Reg (Bx Pl Vv) E) :
    ‖psi' p J Θ Ξ‖ ^ 2 ≤ ∑ m, ‖amp (∑ j, Θ j) (amp J (mv p none (some m) Ξ))‖ ^ 2 := by
  rw [psi', (amp_orth h).norm_mix]
  exact Finset.sum_le_sum fun m _ => ((amp_orth h).proj m).le_of (tot_proj h) (LinearMap.ext (amp_absorb h m)) _
theorem cpl_abs (h : Orth Θ) (Ξ : Reg (Bx Pl Vv) E) :
    -(‖psi p J Θ Ξ‖ ^ 2 + ‖psi' p J Θ Ξ‖ ^ 2) ≤ ev (cpl p J Θ) Ξ ∧
      ev (cpl p J Θ) Ξ ≤ ‖psi p J Θ Ξ‖ ^ 2 + ‖psi' p J Θ Ξ‖ ^ 2 := by
  rw [ev_cpl p h]
  constructor
  · nlinarith [nadd (psi p J Θ Ξ) (psi' p J Θ Ξ), sq_nonneg ‖psi p J Θ Ξ + psi' p J Θ Ξ‖]
  · nlinarith [nsub (psi p J Θ Ξ) (psi' p J Θ Ξ), sq_nonneg ‖psi p J Θ Ξ - psi' p J Θ Ξ‖]
end place

end QuantumRewinding
