import QuantumRewinding.ClassicalQueries
/-! Families of projectors that nearly commute with a step. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Σ_l ‖[M_l, U] v‖² ≤ c² ‖v‖². -/
def Near {ι : Type} [Fintype ι] (M : ι → E →ₗ[ℂ] E) (U : E →ₗ[ℂ] E) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ v, ∑ l, ‖M l (U v) - U (M l v)‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2

theorem tri {T ι : Type} [Fintype ι] (s : Finset T) (x : T → ι → E) (a : T → ℝ) (a0 : ∀ t ∈ s, 0 ≤ a t)
    (h : ∀ t ∈ s, ∑ i, ‖x t i‖ ^ 2 ≤ a t ^ 2) : ∑ i, ‖∑ t ∈ s, x t i‖ ^ 2 ≤ (∑ t ∈ s, a t) ^ 2 := by
  let X : T → Reg ι E := fun t => WithLp.toLp 2 (x t)
  have e : ∑ i, ‖∑ t ∈ s, x t i‖ ^ 2 = ‖∑ t ∈ s, X t‖ ^ 2 := by
    rw [reg_norm]; simp [X]
  rw [e]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)) 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (a0 t ht) two_ne_zero).1 ?_
  rw [reg_norm]; exact h t ht

namespace Near
variable {ι : Type} [Fintype ι] {M : ι → E →ₗ[ℂ] E} {U W : E →ₗ[ℂ] E} {c d : ℝ}
theorem of_comm (h : ∀ l, Commute (M l) U) : Near M U 0 :=
  ⟨le_rfl, fun v => by
    have : ∀ l, M l (U v) = U (M l v) := fun l => LinearMap.congr_fun (h l) v
    simp [this]⟩
theorem mono (h : Near M U c) (k : c ≤ d) : Near M U d :=
  ⟨h.1.trans k, fun v => (h.2 v).trans (by have := h.1; gcongr)⟩
/-- The constants add along a product of unitaries. -/
theorem mul (h : Near M U c) (k : Near M W d) (u : Uni U) (w : Uni W) : Near M (U * W) (c + d) := by
  refine ⟨add_nonneg h.1 k.1, fun v => ?_⟩
  have := tri (univ : Finset Bool) (fun b l => if b then M l (U (W v)) - U (M l (W v)) else U (M l (W v) - W (M l v)))
    (fun b => if b then c * ‖v‖ else d * ‖v‖)
    (fun b _ => by have := h.1; have := k.1; split_ifs <;> positivity) (fun b _ => by
      cases b
      · simpa only [Bool.false_eq_true, if_false, u.norm, mul_pow] using k.2 v
      · simpa only [if_true, w.norm, mul_pow] using h.2 (W v))
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, map_sub, sub_add_sub_cancel] at this
  exact this.trans_eq (by ring)
end Near

/-- A decomposition of Π φ over the frames, up to a rest ρ, bounds the filter. -/
theorem decomp_res {T : Type} [Fintype T] (f : Frames T E) {Pi Pb P Z : E →ₗ[ℂ] E} {τ : ℝ}
    (hPi : Proj Pi) (hPb : Proj Pb) (hτ : 0 < τ) {p : ℝ}
    (hZ : Pi * Z = Pi) (cZ : ∀ t, Z * f.A t = f.A t * Z) (hZP : Pb * (Z * P) = Z * P)
    (hp : ∀ x, ‖Z (P x)‖ ^ 2 ≤ p * ‖x‖ ^ 2) (φ ρ : E) (v : T → E)
    (hv : Pi φ = Pi (∑ t, fr (f.A t) P (v t)) + ρ) :
    ev (f.filt Pi Pb τ) φ ≤ τ * p * ∑ t, ‖v t‖ ^ 2 / f.w t + ‖ρ‖ ^ 2 := by
  set ξ : Reg T E := WithLp.toLp 2 fun t => (((√(f.w t))⁻¹ : ℝ) : ℂ) • fr (f.A t) (Z * P) (v t) with hξ
  have e : f.S Pi Pb ξ = Pi (∑ t, fr (f.A t) P (v t)) := by
    rw [Frames.S, comp_apply, row_ap]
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
  rw [← f.ev_filt hPi hPb hτ, e, hv, add_sub_cancel_left] at h
  have h2 : ‖ξ‖ ^ 2 ≤ p * ∑ t, ‖v t‖ ^ 2 / f.w t := by
    rw [reg_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    simp only [hξ]
    rw [nsmul, inv_pow, Real.sq_sqrt (f.pos t).le, fr_norm (f.uni t), ← (f.uni t).adj.norm (v t)]
    have := hp ((f.A t)† (v t))
    have w0 := f.pos t
    calc _ ≤ (f.w t)⁻¹ * (p * ‖(f.A t)† (v t)‖ ^ 2) := by gcongr; exact this
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_left h2 hτ.le
  linarith

theorem fr_orth {ι : Type} {M : ι → E →ₗ[ℂ] E} {A : E →ₗ[ℂ] E} (u : Uni A) (o : Orth M) : Orth fun l => fr A (M l) :=
  ⟨fun l => fr_proj u (o.proj l), fun i j ne => by rw [fr_mul u, o.orth i j ne]; simp [fr]⟩
theorem fr_comm2 {A X Y : E →ₗ[ℂ] E} (u : Uni A) (c : Commute X Y) : Commute (fr A X) (fr A Y) := by
  show _ = _; rw [fr_mul u, fr_mul u, c.eq]
theorem fr_fr (A B X : E →ₗ[ℂ] E) : fr (A * B) X = fr A (fr B X) := by
  unfold fr; rw [adj_mul]; noncomm_ring
/-- Blocks N_i, each cut by its own family M_i. -/
theorem mix_lab {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → E →ₗ[ℂ] E} (o : Orth N) {M : ι → κ → E →ₗ[ℂ] E}
    (m : ∀ i, Orth (M i)) (c : ∀ i l, Commute (N i) (M i l)) (x : ι → E) :
    ∑ l, ‖∑ i, N i (M i l (x i))‖ ^ 2 ≤ ∑ i, ‖N i (x i)‖ ^ 2 := by
  simp only [o.norm_mix]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) ((m i).sum_le univ _)
  rw [show N i (M i l (x i)) = M i l (N i (x i)) from LinearMap.congr_fun (c i l) _]
/-- The jump of the label over one step. -/
theorem Near.jump {ι : Type} [Fintype ι] {M : ι → E →ₗ[ℂ] E} {A U O : E →ₗ[ℂ] E} {c : ℝ} (h : Near M U c)
    (a : Uni A) (u : Uni U) (o : Uni O) (k : ∀ l, Commute (M l) O) (x : E) :
    ∑ l, ‖fr A (M l) x - fr (A * (U * O)) (M l) x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
  have := h.2 (U† (A† x))
  rw [u.adj.norm, a.adj.norm] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) this
  rw [fr_fr, fr_fr, fr_fix o (k l), ← a.norm (_ - U _), map_sub,
    show U (U† (A† x)) = A† x from LinearMap.congr_fun u.right _]
  rfl

end QueryEngine
