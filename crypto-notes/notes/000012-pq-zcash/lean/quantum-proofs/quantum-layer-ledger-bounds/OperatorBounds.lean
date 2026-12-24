import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open Finset
open scoped InnerProductSpace

namespace Kit
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An orthogonal projector: linear, self-adjoint, idempotent. -/
structure IsProj (P : V →ₗ[ℂ] V) : Prop where
  symm : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ
  idem : ∀ x, P (P x) = P x

theorem pyth {x y : V} (h : ⟪x, y⟫_ℂ = 0) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [@norm_add_sq ℂ, h]; simp

namespace IsProj
variable {P : V →ₗ[ℂ] V}

theorem orth (h : IsProj P) (x y : V) : ⟪P x, y - P y⟫_ℂ = 0 := by
  rw [h.symm, map_sub, h.idem]; simp

theorem orth' (h : IsProj P) (x y : V) : ⟪x - P x, P y⟫_ℂ = 0 := by
  rw [← h.symm, map_sub, h.idem]; simp

theorem split (h : IsProj P) (x : V) : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  rw [← pyth (h.orth x x)]; simp

theorem norm_le (h : IsProj P) (x : V) : ‖P x‖ ≤ ‖x‖ := by
  have := h.split x
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖x - P x‖]) (norm_nonneg _) |>.2

theorem norm_compl_le (h : IsProj P) (x : V) : ‖x - P x‖ ≤ ‖x‖ := by
  have := h.split x
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖P x‖]) (norm_nonneg _) |>.2
end IsProj

/-! ## Recursions -/
theorem step_sq {x u v b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (h : x ^ 2 ≤ (u + √v) ^ 2 + b) : x ≤ u + √(v + b) := by
  have h1 : √v ≤ √(v + b) := Real.sqrt_le_sqrt (by linarith)
  have h2 := Real.sq_sqrt hv
  have h3 := Real.sq_sqrt (add_nonneg hv hb)
  have h4 := Real.sqrt_nonneg (v + b)
  exact (abs_le_of_sq_le_sq' (by nlinarith [mul_le_mul_of_nonneg_left h1 hu]) (by positivity)).2

/-- Linear steps (b t = 0) add to u, quadratic steps (e t = 0) add to v. -/
theorem recursion (x e b : ℕ → ℝ) (hx : ∀ t, 0 ≤ x t) (he : ∀ t, 0 ≤ e t) (hb : ∀ t, 0 ≤ b t)
    (h0 : x 0 = 0) (hs : ∀ t, x (t + 1) ^ 2 ≤ (x t + e t) ^ 2 + b t) (n : ℕ) :
    x n ≤ ∑ t ∈ range n, e t + √(∑ t ∈ range n, b t) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    apply step_sq (add_nonneg (sum_nonneg fun t _ => he t) (he n)) (sum_nonneg fun t _ => hb t) (hb n)
    refine (hs n).trans ?_
    have : (x n + e n) ^ 2 ≤ (∑ t ∈ range n, e t + e n + √(∑ t ∈ range n, b t)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (hx n) (he n)) (by linarith) 2
    linarith

/-! ## cell_leak_bound (one cell) -/
/-- S = 1 - |a><a|. -/
noncomputable def S (a v : V) : V := v - ⟪a, v⟫_ℂ • a

theorem S_symm (a x y : V) : ⟪S a x, y⟫_ℂ = ⟪x, S a y⟫_ℂ := by
  simp only [S, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

/-- One cell: φ uniform, bot, O a nontrivial character (1 on bot), L a set of values. -/
structure Cell (φ bot : V) (O : V ≃ₗᵢ[ℂ] V) (L : V →ₗ[ℂ] V) : Prop where
  nφ : ‖φ‖ = 1
  nb : ‖bot‖ = 1
  φb : ⟪φ, bot⟫_ℂ = 0
  Ob : O bot = bot
  φOφ : ⟪φ, O φ⟫_ℂ = 0
  proj : IsProj L
  Lb : L bot = 0
  comm : ∀ x, L (O x) = O (L x)

namespace Cell
variable {φ bot : V} {O : V ≃ₗᵢ[ℂ] V} {L : V →ₗ[ℂ] V}

theorem adj (O : V ≃ₗᵢ[ℂ] V) (x y : V) : ⟪x, O y⟫_ℂ = ⟪O.symm x, y⟫_ℂ := by
  rw [← O.inner_map_map (O.symm x) y, O.apply_symm_apply]

theorem symm (h : Cell φ bot O L) : Cell φ bot O.symm L where
  nφ := h.nφ
  nb := h.nb
  φb := h.φb
  Ob := by conv_lhs => rw [← h.Ob]
           exact O.symm_apply_apply _
  φOφ := by rw [inner_eq_zero_symm, ← adj]; exact h.φOφ
  proj := h.proj
  Lb := h.Lb
  comm x := by
    apply O.injective; rw [← h.comm]; simp

theorem S_phi (h : Cell φ bot O L) : S (φ - bot) φ = bot := by
  have : ⟪bot, φ⟫_ℂ = 0 := inner_eq_zero_symm.mp h.φb
  simp [S, inner_sub_left, this, h.nφ]

theorem aOa (h : Cell φ bot O L) : ⟪φ - bot, O (φ - bot)⟫_ℂ = 1 := by
  have h1 : ⟪bot, O φ⟫_ℂ = 0 := by
    rw [adj, h.symm.Ob]; exact inner_eq_zero_symm.mp h.φb
  rw [map_sub, h.Ob, inner_sub_left, inner_sub_right, inner_sub_right, h.φOφ, h.φb, h1]
  simp [h.nb]

theorem expand (h : Cell φ bot O L) (w : V) :
    L (S (φ - bot) (O (S (φ - bot) w))) = O (L w) - ⟪φ - bot, w⟫_ℂ • O (L φ)
      - (⟪φ - bot, O w⟫_ℂ - ⟪φ - bot, w⟫_ℂ) • L φ := by
  have hLa : L (φ - bot) = L φ := by rw [map_sub, h.Lb, sub_zero]
  have := h.aOa
  generalize φ - bot = a at *
  simp only [S, map_sub, map_smul, inner_sub_right, inner_smul_right, this, h.comm, hLa, mul_one]

theorem bessel (h : Cell φ bot O L) (w : V) :
    ‖⟪O.symm φ, w⟫_ℂ‖ ^ 2 + ‖⟪φ, w⟫_ℂ‖ ^ 2 + ‖⟪bot, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have a1 : ⟪φ, O.symm φ⟫_ℂ = 0 := h.symm.φOφ
  have a2 : ⟪O.symm φ, bot⟫_ℂ = 0 := by rw [← adj, h.Ob, h.φb]
  have a3 := h.φb
  have b1 := inner_eq_zero_symm.mp a1
  have b2 := inner_eq_zero_symm.mp a2
  have b3 := inner_eq_zero_symm.mp a3
  have ho : Orthonormal ℂ ![O.symm φ, φ, bot] := by
    constructor
    · intro i; fin_cases i <;> simp [h.nφ, h.nb]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have := ho.sum_inner_products_le w (s := univ)
  simpa [Fin.sum_univ_three] using this

/-- ‖L U (1-L)‖² ≤ 6 q with q = ‖L φ‖², U = S O S. (For U* use h.symm.) -/
theorem cell_leak_bound (h : Cell φ bot O L) (v : V) :
    ‖L (S (φ - bot) (O (S (φ - bot) (v - L v))))‖ ^ 2 ≤ 6 * ‖L φ‖ ^ 2 * ‖v‖ ^ 2 := by
  have hw : L (v - L v) = 0 := by rw [map_sub, h.proj.idem, sub_self]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (h.proj.norm_compl_le v) 2
  generalize v - L v = w at *
  have hb := h.bessel w
  have e : ⟪φ - bot, O w⟫_ℂ - ⟪φ - bot, w⟫_ℂ = ⟪O.symm φ, w⟫_ℂ - ⟪φ, w⟫_ℂ := by
    rw [adj, map_sub, h.symm.Ob, inner_sub_left, inner_sub_left]; ring
  rw [h.expand, hw, map_zero, e, inner_sub_left, zero_sub]
  have n1 := norm_sub_le (-((⟪φ, w⟫_ℂ - ⟪bot, w⟫_ℂ) • O (L φ))) ((⟪O.symm φ, w⟫_ℂ - ⟪φ, w⟫_ℂ) • L φ)
  rw [norm_neg, norm_smul, norm_smul, O.norm_map] at n1
  have n2 := norm_sub_le ⟪φ, w⟫_ℂ ⟪bot, w⟫_ℂ
  have n3 := norm_sub_le ⟪O.symm φ, w⟫_ℂ ⟪φ, w⟫_ℂ
  have q0 := norm_nonneg (L φ)
  have n4 := n1.trans (add_le_add (mul_le_mul_of_nonneg_right n2 q0) (mul_le_mul_of_nonneg_right n3 q0))
  refine (pow_le_pow_left₀ (norm_nonneg _) n4 2).trans ?_
  generalize ‖⟪O.symm φ, w⟫_ℂ‖ = x at *
  generalize ‖⟪φ, w⟫_ℂ‖ = y at *
  generalize ‖⟪bot, w⟫_ℂ‖ = z at *
  have : (x + 2 * y + z) ^ 2 ≤ 6 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (2 * x - y), sq_nonneg (2 * z - y), sq_nonneg (x - z)]
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖L φ‖)]

/-- ‖(1-L) U L‖² ≤ 6 q. -/
theorem cell_leak_leave (h : Cell φ bot O L) (v : V) :
    ‖S (φ - bot) (O (S (φ - bot) (L v))) - L (S (φ - bot) (O (S (φ - bot) (L v))))‖ ^ 2
      ≤ 6 * ‖L φ‖ ^ 2 * ‖v‖ ^ 2 := by
  set x := S (φ - bot) (O (S (φ - bot) (L v))) with hx
  set u := x - L x with hu
  have hLu : u - L u = u := by rw [hu, map_sub, h.proj.idem]; simp
  have h1 := h.symm.cell_leak_bound u
  rw [hLu] at h1
  have h2 : ⟪u, u⟫_ℂ = ⟪L (S (φ - bot) (O.symm (S (φ - bot) u))), v⟫_ℂ := by
    rw [h.proj.symm, S_symm, ← adj, S_symm, ← hx]
    conv_lhs => rw [hu, inner_sub_right, h.proj.orth', sub_zero]
  have h3 : ‖u‖ ^ 2 ≤ ‖L (S (φ - bot) (O.symm (S (φ - bot) u)))‖ * ‖v‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (L (S (φ - bot) (O.symm (S (φ - bot) u)))) v
    rw [← h2] at this; simpa using this
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h3 2
  rw [mul_pow] at h4
  have h5 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
  rcases (sq_nonneg ‖u‖).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by nlinarith) h0

/-- ‖L S (1-L)‖² ≤ 2 q. -/
theorem cell_leak_reflect (h : Cell φ bot O L) (v : V) :
    ‖L (S (φ - bot) (v - L v))‖ ^ 2 ≤ 2 * ‖L φ‖ ^ 2 * ‖v‖ ^ 2 := by
  have hw : L (v - L v) = 0 := by rw [map_sub, h.proj.idem, sub_self]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (h.proj.norm_compl_le v) 2
  generalize v - L v = w at *
  have hb := h.bessel w
  have n2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ⟪φ, w⟫_ℂ ⟪bot, w⟫_ℂ) 2
  rw [S, map_sub, map_smul, map_sub, hw, h.Lb, zero_sub, sub_zero, norm_neg, norm_smul, mul_pow,
    inner_sub_left]
  have : ‖⟪φ, w⟫_ℂ - ⟪bot, w⟫_ℂ‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖⟪φ, w⟫_ℂ‖ - ‖⟪bot, w⟫_ℂ‖), sq_nonneg ‖⟪O.symm φ, w⟫_ℂ‖]
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖L φ‖)]

/-- ‖L (U - O) L‖ ≤ 3 q. -/
theorem cell_leak_stay (h : Cell φ bot O L) (v : V) :
    ‖L (S (φ - bot) (O (S (φ - bot) (L v)))) - O (L v)‖ ≤ 3 * ‖L φ‖ ^ 2 * ‖v‖ := by
  have hLa : L (φ - bot) = L φ := by rw [map_sub, h.Lb, sub_zero]
  have a1 : ‖⟪φ - bot, L v⟫_ℂ‖ ≤ ‖L φ‖ * ‖v‖ := by
    rw [← h.proj.symm, hLa]; exact norm_inner_le_norm _ _
  have a2 : ‖⟪φ - bot, O (L v)⟫_ℂ‖ ≤ ‖L φ‖ * ‖v‖ := by
    rw [← h.comm, ← h.proj.symm, hLa, ← O.norm_map v]; exact norm_inner_le_norm _ _
  rw [h.expand, h.proj.idem]
  generalize ⟪φ - bot, L v⟫_ℂ = α at *
  generalize ⟪φ - bot, O (L v)⟫_ℂ = β at *
  have e : O (L v) - α • O (L φ) - (β - α) • L φ - O (L v) = -(α • O (L φ)) - (β - α) • L φ := by abel
  have n1 := norm_sub_le (-(α • O (L φ))) ((β - α) • L φ)
  rw [norm_neg, norm_smul, norm_smul, O.norm_map] at n1
  have n2 := norm_sub_le β α
  have q0 := norm_nonneg (L φ)
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right n2 q0, mul_le_mul_of_nonneg_right a1 q0,
    mul_le_mul_of_nonneg_right a2 q0]
/-! Physical vectors: ⟪φ, v⟫ = 0. -/
theorem expand' (h : Cell φ bot O L) {w : V} (hw : L w = 0) :
    L (S (φ - bot) (O (S (φ - bot) w))) = -((⟪φ, w⟫_ℂ - ⟪bot, w⟫_ℂ) • O (L φ)) - (⟪O.symm φ, w⟫_ℂ - ⟪φ, w⟫_ℂ) • L φ := by
  have e : ⟪φ - bot, O w⟫_ℂ - ⟪φ - bot, w⟫_ℂ = ⟪O.symm φ, w⟫_ℂ - ⟪φ, w⟫_ℂ := by
    rw [adj, map_sub, h.symm.Ob, inner_sub_left, inner_sub_left]; ring
  rw [h.expand, hw, map_zero, e, inner_sub_left, zero_sub]

/-- A query keeps a vector physical. -/
theorem phys_keep (h : Cell φ bot O L) {v : V} (hv : ⟪φ, v⟫_ℂ = 0) : ⟪φ, S (φ - bot) (O (S (φ - bot) v))⟫_ℂ = 0 := by
  have : S (φ - bot) bot = φ := by simp [S, inner_sub_left, h.φb, h.nb]
  rw [← S_symm, h.S_phi, adj, h.symm.Ob, ← S_symm, this, hv]

/-- Lemma 1(b), second part: ‖L (Û - O) L‖ ≤ 2 q, where Û = U - φφ*. By offdiag, the off-diagonal part has norm at most 4 q. -/
theorem hat_stay (h : Cell φ bot O L) (v : V) :
    ‖L (S (φ - bot) (O (S (φ - bot) (L v))) - ⟪φ, L v⟫_ℂ • φ) - O (L v)‖ ≤ 2 * ‖L φ‖ ^ 2 * ‖v‖ := by
  have hLa : L (φ - bot) = L φ := by rw [map_sub, h.Lb, sub_zero]
  have a0 : ⟪φ, L v⟫_ℂ = ⟪φ - bot, L v⟫_ℂ := by rw [← h.proj.symm, ← h.proj.symm, hLa]
  have a1 : ‖⟪φ - bot, L v⟫_ℂ‖ ≤ ‖L φ‖ * ‖v‖ := by
    rw [← h.proj.symm, hLa]; exact norm_inner_le_norm _ _
  have a2 : ‖⟪φ - bot, O (L v)⟫_ℂ‖ ≤ ‖L φ‖ * ‖v‖ := by
    rw [← h.comm, ← h.proj.symm, hLa, ← O.norm_map v]; exact norm_inner_le_norm _ _
  rw [map_sub L, map_smul, h.expand, h.proj.idem, a0]
  generalize ⟪φ - bot, L v⟫_ℂ = α at *
  generalize ⟪φ - bot, O (L v)⟫_ℂ = β at *
  have e : O (L v) - α • O (L φ) - (β - α) • L φ - α • L φ - O (L v) = -(α • O (L φ)) - β • L φ := by module
  have n1 := norm_sub_le (-(α • O (L φ))) (β • L φ)
  rw [norm_neg, norm_smul, norm_smul, O.norm_map] at n1
  have q0 := norm_nonneg (L φ)
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right a1 q0, mul_le_mul_of_nonneg_right a2 q0]

/-- For physical v, the overlap of (1-L) v with φ is at most √q ‖L v‖. This bounds the component on the line in Lemma 1(d). -/
theorem phys_line (h : Cell φ bot O L) {v : V} (hv : ⟪φ, v⟫_ℂ = 0) : ‖⟪φ, v - L v⟫_ℂ‖ ≤ ‖L φ‖ * ‖L v‖ := by
  rw [inner_sub_right, hv, zero_sub, norm_neg, ← h.proj.idem, ← h.proj.symm, h.proj.idem]
  exact norm_inner_le_norm _ _

/-- Lemma 1(d) in adjoint form: ‖L U P'‖² ≤ 2 q, where the image of P' holds the physical vectors outside L. -/
theorem phys_leave (h : Cell φ bot O L) {v : V} (hv : ⟪φ, v⟫_ℂ = 0) (hL : L v = 0) :
    ‖L (S (φ - bot) (O (S (φ - bot) v)))‖ ^ 2 ≤ 2 * ‖L φ‖ ^ 2 * ‖v‖ ^ 2 := by
  have hb := h.bessel v
  have n1 := norm_sub_le (-((⟪φ, v⟫_ℂ - ⟪bot, v⟫_ℂ) • O (L φ))) ((⟪O.symm φ, v⟫_ℂ - ⟪φ, v⟫_ℂ) • L φ)
  rw [norm_neg, norm_smul, norm_smul, O.norm_map, ← h.expand' hL, hv, zero_sub, norm_neg, sub_zero] at n1
  refine (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans ?_
  generalize ‖⟪O.symm φ, v⟫_ℂ‖ = x at *
  generalize ‖⟪bot, v⟫_ℂ‖ = z at *
  have : (x + z) ^ 2 ≤ 2 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg (x - z), sq_nonneg ‖⟪φ, v⟫_ℂ‖]
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖L φ‖)]

/-- The order q is attained: one query takes the empty cell into L with probability exactly q. -/
theorem empty_enters (h : Cell φ bot O L) : ‖L (S (φ - bot) (O (S (φ - bot) bot)))‖ = ‖L φ‖ := by
  have a : ⟪O.symm φ, bot⟫_ℂ = 0 := by rw [← adj, h.Ob, h.φb]
  rw [h.expand' h.Lb, a, h.φb]; simp [h.nb]
end Cell

/-! ## Concrete cell C[Y + bot]: the hypotheses of Cell hold and ‖Lφ‖² is the density -/
section Concrete
variable {Y : Type*} [Fintype Y] [DecidableEq Y]
abbrev CellSp (Y : Type*) := EuclideanSpace ℂ (Option Y)

noncomputable def cφ (Y : Type*) [Fintype Y] : CellSp Y :=
  WithLp.toLp 2 fun i => Option.elim i 0 fun _ => ((√(1 / Fintype.card Y : ℝ) : ℝ) : ℂ)
noncomputable def cbot (Y : Type*) : CellSp Y := WithLp.toLp 2 fun i => Option.elim i 1 fun _ => 0
/-- sign character: -1 where χ y is true, 1 elsewhere and on bot. -/
noncomputable def cO (χ : Y → Bool) : CellSp Y ≃ₗᵢ[ℂ] CellSp Y :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if Option.elim i false χ then LinearIsometryEquiv.neg ℂ else LinearIsometryEquiv.refl ℂ ℂ
noncomputable def cL (L : Finset Y) : CellSp Y →ₗ[ℂ] CellSp Y where
  toFun v := WithLp.toLp 2 fun i => if Option.elim i false (fun y => decide (y ∈ L)) then v i else 0
  map_add' x y := by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c x := by ext i; simp only [PiLp.smul_apply]; split_ifs <;> simp

omit [DecidableEq Y] in
theorem cO_apply (χ : Y → Bool) (v : CellSp Y) (i : Option Y) :
    cO χ v i = if Option.elim i false χ then -v i else v i := by
  simp only [cO, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> simp

omit [Fintype Y] in
theorem cL_apply (L : Finset Y) (v : CellSp Y) (i : Option Y) :
    cL L v i = if Option.elim i false (fun y => decide (y ∈ L)) then v i else 0 := rfl

theorem density (L : Finset Y) : ‖cL L (cφ Y)‖ ^ 2 = L.card / Fintype.card Y := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  have : ∀ y, ‖cL L (cφ Y) (some y)‖ ^ 2 = if y ∈ L then (1 / Fintype.card Y : ℝ) else 0 := by
    intro y; rw [cL_apply]; by_cases h : y ∈ L <;> simp [h, cφ]
  simp only [this]
  simp [cL_apply, div_eq_mul_inv]

theorem concrete [Nonempty Y] (χ : Y → Bool) (hχ : ∑ y, (if χ y then (-1 : ℂ) else 1) = 0)
    (L : Finset Y) : Cell (cφ Y) (cbot Y) (cO χ) (cL L) where
  nφ := by
    have : ‖cφ Y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]; simp [cφ]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  nb := by
    have : ‖cbot Y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]; simp [cbot]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  φb := by rw [PiLp.inner_apply, Fintype.sum_option]; simp [cφ, cbot]
  Ob := by ext i; rw [cO_apply]; cases i <;> simp [cbot]
  φOφ := by
    rw [PiLp.inner_apply, Fintype.sum_option]
    have : ∀ y, ⟪cφ Y (some y), cO χ (cφ Y) (some y)⟫_ℂ
        = (if χ y then (-1 : ℂ) else 1) * ((√(1 / Fintype.card Y : ℝ) : ℝ) : ℂ) ^ 2 := by
      intro y; rw [cO_apply]; cases h : χ y <;> simp [h, cφ, sq, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [this]
    rw [← sum_mul, hχ]; simp [cφ]
  proj := ⟨fun x y => by
      simp only [PiLp.inner_apply, cL_apply]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp,
    fun x => by ext i; simp only [cL_apply]; split_ifs <;> rfl⟩
  Lb := by ext i; rw [cL_apply]; cases i <;> simp [cbot]
  comm x := by ext i; simp only [cL_apply, cO_apply]; split_ifs <;> simp

theorem cell_leak_concrete [Nonempty Y] (χ : Y → Bool) (hχ : ∑ y, (if χ y then (-1 : ℂ) else 1) = 0)
    (L : Finset Y) (v : CellSp Y) :
    ‖cL L (S (cφ Y - cbot Y) (cO χ (S (cφ Y - cbot Y) (v - cL L v))))‖ ^ 2
      ≤ 6 * (L.card / Fintype.card Y) * ‖v‖ ^ 2 := by
  rw [← density]; exact (concrete χ hχ L).cell_leak_bound v

/-- Every nontrivial character of n-bit strings gives a cell. -/
theorem cell_bits {n : ℕ} (η : Fin n → ZMod 2) (hη : η ≠ 0) (L : Finset (Fin n → ZMod 2)) :
    Cell (cφ _) (cbot _) (cO fun y => decide (∑ i, η i * y i = 1)) (cL L) := by
  refine concrete _ ?_ L
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hη
  have h1 : η i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi
  have e := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Fin n → ZMod 2))
    fun y => if decide (∑ i, η i * y i = 1) then (-1 : ℂ) else 1
  have f : ∀ y : Fin n → ZMod 2, (if decide (∑ j, η j * (y + (Pi.single i 1 : Fin n → ZMod 2)) j = 1) then (-1 : ℂ) else 1)
      = -(if decide (∑ j, η j * y j = 1) then (-1 : ℂ) else 1) := by
    intro y
    have : ∑ j, η j * (y + (Pi.single i 1 : Fin n → ZMod 2)) j = ∑ j, η j * y j + 1 := by
      simp [mul_add, sum_add_distrib, Pi.single_apply, h1]
    rw [this]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (∑ j, η j * y j) with h | h <;> simp [h]
  exact self_eq_neg.mp (e.symm.trans ((sum_congr rfl fun y _ => f y).trans (sum_neg_distrib _)))
end Concrete

/-! ## Orthogonal accumulation -/
/-- Errors orthogonal to the propagated earlier errors add in squares (M t contractions). -/
theorem orth_accum (M : ℕ → V → V) (hM : ∀ t x, ‖M t x‖ ≤ ‖x‖) (v e : ℕ → V) (h0 : v 0 = 0)
    (hs : ∀ t, v (t + 1) = M t (v t) + e t) (ho : ∀ t, ⟪M t (v t), e t⟫_ℂ = 0) (n : ℕ) :
    ‖v n‖ ^ 2 ≤ ∑ t ∈ range n, ‖e t‖ ^ 2 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [hs, pyth (ho n), sum_range_succ]
    have := pow_le_pow_left₀ (norm_nonneg _) (hM n (v n)) 2
    linarith

/-! ## Block sums: diagonal operators, pinching -/
theorem pyth_sum {I : Type*} (s : Finset I) (x : I → V) (h : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0) :
    ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, pyth, ih]
    rw [inner_sum]
    exact sum_eq_zero fun j hj => h a j (fun e => ha (e ▸ hj))

/-- Pinching is a contraction: the block-diagonal part of A has norm at most c, the bound on A. By offdiag, removing the diagonal at most doubles the norm. -/
theorem pinch {I : Type*} (s : Finset I) (P : I → V →ₗ[ℂ] V) (hP : ∀ i, IsProj (P i))
    (ho : ∀ i j, i ≠ j → ∀ x y, ⟪P i x, P j y⟫_ℂ = 0) (A : V → V) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ x, ‖A x‖ ≤ c * ‖x‖) (v : V) : ‖∑ i ∈ s, P i (A (P i v))‖ ≤ c * ‖v‖ := by
  have b : ∑ i ∈ s, ‖P i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have o : ⟪∑ i ∈ s, P i v, v - ∑ i ∈ s, P i v⟫_ℂ = 0 := by
      rw [sum_inner]
      refine sum_eq_zero fun i hi => ?_
      rw [inner_sub_right, inner_sum, sum_eq_single i (fun j _ e => ho i j e.symm v v)
        (fun n => absurd hi n), ← inner_sub_right]
      exact (hP i).orth v v
    have := pyth o
    rw [pyth_sum s _ (fun i j e => ho i j e v v), add_sub_cancel] at this
    nlinarith [sq_nonneg ‖v - ∑ i ∈ s, P i v‖]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [pyth_sum s _ (fun i j e => ho i j e _ _), mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (sq_nonneg c))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((hP i).norm_le _).trans (hA _)) 2

theorem offdiag {I : Type*} (s : Finset I) (P : I → V →ₗ[ℂ] V) (hP : ∀ i, IsProj (P i))
    (ho : ∀ i j, i ≠ j → ∀ x y, ⟪P i x, P j y⟫_ℂ = 0) (A : V → V) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ x, ‖A x‖ ≤ c * ‖x‖) (v : V) : ‖A v - ∑ i ∈ s, P i (A (P i v))‖ ≤ 2 * c * ‖v‖ := by
  have := norm_sub_le (A v) (∑ i ∈ s, P i (A (P i v)))
  linarith [hA v, pinch s P hP ho A hc hA v]

end Kit
#print axioms Kit.recursion
#print axioms Kit.Cell.cell_leak_bound
#print axioms Kit.Cell.cell_leak_leave
#print axioms Kit.Cell.cell_leak_reflect
#print axioms Kit.Cell.cell_leak_stay
#print axioms Kit.Cell.phys_keep
#print axioms Kit.Cell.hat_stay
#print axioms Kit.Cell.phys_line
#print axioms Kit.Cell.phys_leave
#print axioms Kit.Cell.empty_enters
#print axioms Kit.cell_leak_concrete
#print axioms Kit.cell_bits
#print axioms Kit.orth_accum
#print axioms Kit.pinch
#print axioms Kit.offdiag
