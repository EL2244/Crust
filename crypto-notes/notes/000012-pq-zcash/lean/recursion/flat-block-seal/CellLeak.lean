import OperatorBounds
/-! Lemma 7 of the page on one proof for many blocks, first on a single cell and then with an environment. The reflection is
S (φ - bot), the query operator is V = S O S, and L projects on a set of values of density ‖L φ‖². -/
open scoped InnerProductSpace
namespace Kit.Cell
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ bot : V} {O : V ≃ₗᵢ[ℂ] V} {L : V →ₗ[ℂ] V}

/-- V - φφ* -/
noncomputable def Vhat (φ bot : V) (O : V ≃ₗᵢ[ℂ] V) (v : V) : V :=
  S (φ - bot) (O (S (φ - bot) v)) - ⟪φ, v⟫_ℂ • φ

theorem off (h : Cell φ bot O L) {w : V} (hw : L w = 0) : L (S (φ - bot) (O (S (φ - bot) w))) =
    -((⟪φ, w⟫_ℂ - ⟪bot, w⟫_ℂ) • O (L φ)) - (⟪O.symm φ, w⟫_ℂ - ⟪φ, w⟫_ℂ) • L φ := by
  have e : ⟪φ - bot, O w⟫_ℂ - ⟪φ - bot, w⟫_ℂ = ⟪O.symm φ, w⟫_ℂ - ⟪φ, w⟫_ℂ := by
    rw [adj, map_sub, h.symm.Ob, inner_sub_left, inner_sub_left]; ring
  rw [h.expand, hw, map_zero, e, inner_sub_left, zero_sub]

/-- Lemma 7(b): ‖L (V - φφ*) (1 - L)‖² ≤ 3 δ. -/
theorem hat_enter (h : Cell φ bot O L) (v : V) :
    ‖L (Vhat φ bot O (v - L v))‖ ^ 2 ≤ 3 * ‖L φ‖ ^ 2 * ‖v‖ ^ 2 := by
  have hw : L (v - L v) = 0 := by rw [map_sub, h.proj.idem, sub_self]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (h.proj.norm_compl_le v) 2
  generalize v - L v = w at *
  have hb := h.bessel w
  have e : L (Vhat φ bot O w) = -((⟪φ, w⟫_ℂ - ⟪bot, w⟫_ℂ) • O (L φ)) - ⟪O.symm φ, w⟫_ℂ • L φ := by
    rw [Vhat, map_sub, map_smul, h.off hw, sub_smul ⟪O.symm φ, w⟫_ℂ]; abel
  have n1 := norm_sub_le (-((⟪φ, w⟫_ℂ - ⟪bot, w⟫_ℂ) • O (L φ))) (⟪O.symm φ, w⟫_ℂ • L φ)
  rw [← e, norm_neg, norm_smul, norm_smul, O.norm_map] at n1
  have n2 := mul_le_mul_of_nonneg_right (norm_sub_le ⟪φ, w⟫_ℂ ⟪bot, w⟫_ℂ) (norm_nonneg (L φ))
  refine (pow_le_pow_left₀ (norm_nonneg _) (n1.trans (add_le_add n2 le_rfl)) 2).trans ?_
  generalize ‖⟪O.symm φ, w⟫_ℂ‖ = x at *
  generalize ‖⟪φ, w⟫_ℂ‖ = y at *
  generalize ‖⟪bot, w⟫_ℂ‖ = z at *
  have : (x + y + z) ^ 2 ≤ 3 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (z - y), sq_nonneg (x - z)]
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖L φ‖)]

/-- Lemma 7(b), the adjoint: ‖(1 - L) (V - φφ*) L‖² ≤ 3 δ. -/
theorem hat_leave (h : Cell φ bot O L) (v : V) :
    ‖Vhat φ bot O (L v) - L (Vhat φ bot O (L v))‖ ^ 2 ≤ 3 * ‖L φ‖ ^ 2 * ‖v‖ ^ 2 := by
  set x := Vhat φ bot O (L v) with hx
  set u := x - L x with hu
  have hLu : u - L u = u := by rw [hu, map_sub, h.proj.idem]; simp
  have h1 := h.symm.hat_enter u
  rw [hLu] at h1
  have ad : ∀ a b : V, ⟪Vhat φ bot O.symm a, b⟫_ℂ = ⟪a, Vhat φ bot O b⟫_ℂ := fun a b => by
    rw [Vhat, Vhat, inner_sub_left, inner_sub_right, S_symm, ← adj, S_symm, inner_smul_left,
      inner_smul_right, inner_conj_symm, mul_comm]
  have h2 : ⟪u, u⟫_ℂ = ⟪L (Vhat φ bot O.symm u), v⟫_ℂ := by
    rw [h.proj.symm, ad, ← hx]
    conv_lhs => rw [hu, inner_sub_right, h.proj.orth', sub_zero]
  have h3 : ‖u‖ ^ 2 ≤ ‖L (Vhat φ bot O.symm u)‖ * ‖v‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (L (Vhat φ bot O.symm u)) v
    rw [← h2] at this; simpa using this
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h3 2
  rw [mul_pow] at h4
  have h5 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
  rcases (sq_nonneg ‖u‖).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by nlinarith) h0

/-- Lemma 7(c): on a physical vector, ‖L V (1 - L) ψ‖² ≤ (2 δ + 4 δ²) ‖ψ‖². -/
theorem physical_enter (h : Cell φ bot O L) {ψ : V} (hψ : ⟪φ, ψ⟫_ℂ = 0) :
    ‖L (S (φ - bot) (O (S (φ - bot) (ψ - L ψ))))‖ ^ 2
      ≤ (2 * ‖L φ‖ ^ 2 + 4 * (‖L φ‖ ^ 2) ^ 2) * ‖ψ‖ ^ 2 := by
  have hw : L (ψ - L ψ) = 0 := by rw [map_sub, h.proj.idem, sub_self]
  have hs := h.proj.split ψ
  have hy : ‖⟪φ, ψ - L ψ⟫_ℂ‖ ≤ ‖L φ‖ * ‖L ψ‖ := by
    rw [inner_sub_right, hψ, zero_sub, norm_neg, ← h.proj.idem ψ, ← h.proj.symm, h.proj.idem]
    exact norm_inner_le_norm _ _
  generalize ψ - L ψ = w at *
  have hb := h.bessel w
  rw [h.off hw]
  have n1 := norm_sub_le (-((⟪φ, w⟫_ℂ - ⟪bot, w⟫_ℂ) • O (L φ))) ((⟪O.symm φ, w⟫_ℂ - ⟪φ, w⟫_ℂ) • L φ)
  rw [norm_neg, norm_smul, norm_smul, O.norm_map] at n1
  have q0 := norm_nonneg (L φ)
  have n4 := n1.trans (add_le_add
    (mul_le_mul_of_nonneg_right (norm_sub_le ⟪φ, w⟫_ℂ ⟪bot, w⟫_ℂ) q0)
    (mul_le_mul_of_nonneg_right (norm_sub_le ⟪O.symm φ, w⟫_ℂ ⟪φ, w⟫_ℂ) q0))
  refine (pow_le_pow_left₀ (norm_nonneg _) n4 2).trans ?_
  have x0 := norm_nonneg ⟪O.symm φ, w⟫_ℂ
  have y0 := norm_nonneg ⟪φ, w⟫_ℂ
  have z0 := norm_nonneg ⟪bot, w⟫_ℂ
  generalize ‖⟪O.symm φ, w⟫_ℂ‖ = x at *
  generalize ‖⟪φ, w⟫_ℂ‖ = y at *
  generalize ‖⟪bot, w⟫_ℂ‖ = z at *
  generalize ‖L φ‖ = q at *
  generalize ‖L ψ‖ = p at *
  have c1 : (x + z + 2 * y) ^ 2 ≤ (x + z + 2 * (q * p)) ^ 2 := by gcongr
  have c2 : (x + z + 2 * (q * p)) ^ 2 ≤ (2 + 4 * q ^ 2) * (x ^ 2 + z ^ 2 + p ^ 2) := by
    nlinarith [sq_nonneg (x - z), sq_nonneg (p - 2 * q * x), sq_nonneg (p - 2 * q * z)]
  have c3 : (2 + 4 * q ^ 2) * (x ^ 2 + z ^ 2 + p ^ 2) ≤ (2 + 4 * q ^ 2) * ‖ψ‖ ^ 2 := by
    gcongr; nlinarith [sq_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left (c1.trans (c2.trans c3)) (sq_nonneg q)]

/-- Lemma 7(d): on a physical vector, L S ψ = L ψ + ⟨⊥, ψ⟩ L φ. -/
theorem physical_record (h : Cell φ bot O L) {ψ : V} (hψ : ⟪φ, ψ⟫_ℂ = 0) :
    L (S (φ - bot) ψ) = L ψ + ⟪bot, ψ⟫_ℂ • L φ := by
  rw [S, map_sub, map_smul, map_sub, h.Lb, inner_sub_left, hψ]; simp

/-- Lemma 7(a), the adjoint: ‖(1 - L) S L‖² ≤ 2 δ. -/
theorem reflect_leave (h : Cell φ bot O L) (v : V) :
    ‖S (φ - bot) (L v) - L (S (φ - bot) (L v))‖ ^ 2 ≤ 2 * ‖L φ‖ ^ 2 * ‖v‖ ^ 2 := by
  have hL : L (φ - bot) = L φ := by rw [map_sub, h.Lb, sub_zero]
  have a : ‖⟪φ - bot, L v⟫_ℂ‖ ≤ ‖L φ‖ * ‖v‖ := by rw [← h.proj.symm, hL]; exact norm_inner_le_norm _ _
  have n : ‖φ - bot‖ ^ 2 = 2 := by rw [@norm_sub_sq ℂ, h.φb, h.nφ, h.nb]; norm_num
  have b := pow_le_pow_left₀ (norm_nonneg _) (h.proj.norm_compl_le (φ - bot)) 2
  have e : S (φ - bot) (L v) - L (S (φ - bot) (L v)) = -(⟪φ - bot, L v⟫_ℂ • (φ - bot - L (φ - bot))) := by
    simp only [S, map_sub L (L v), map_smul, h.proj.idem, smul_sub (⟪φ - bot, L v⟫_ℂ) (φ - bot)]; abel
  rw [e, norm_neg, norm_smul, mul_pow]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) a 2, sq_nonneg ‖⟪φ - bot, L v⟫_ℂ‖]
end Kit.Cell

namespace Kit
open Finset
variable {Y J : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype J]

/-- Lemma 7 for the values of one input, a balanced sign χ and a set P of density at most δ. The environment has the
basis J, so a state is a family ψ of vectors of the cell, and operators on the cell act on each. -/
theorem one_cell (χ : Y → Bool) (hχ : ∑ y, (if χ y then (-1 : ℂ) else 1) = 0) (P : Finset Y) {δ : ℝ}
    (hP : (P.card : ℝ) / Fintype.card Y ≤ δ) (ψ : J → CellSp Y) :
    let R := S (cφ Y - cbot Y)
    let L := cL P
    let W := Cell.Vhat (cφ Y) (cbot Y) (cO χ)
    let w := ∑ j, ‖ψ j‖ ^ 2
    (∑ j, ‖L (R (ψ j - L (ψ j)))‖ ^ 2 ≤ 2 * δ * w ∧ ∑ j, ‖R (L (ψ j)) - L (R (L (ψ j)))‖ ^ 2 ≤ 2 * δ * w) ∧
    (∑ j, ‖L (W (ψ j - L (ψ j)))‖ ^ 2 ≤ 3 * δ * w ∧ ∑ j, ‖W (L (ψ j)) - L (W (L (ψ j)))‖ ^ 2 ≤ 3 * δ * w) ∧
    ((∀ j, ⟪cφ Y, ψ j⟫_ℂ = 0) → ∑ j, ‖L (R (cO χ (R (ψ j - L (ψ j)))))‖ ^ 2 ≤ (2 * δ + 4 * δ ^ 2) * w ∧
      ∀ j, L (R (ψ j)) = L (ψ j) + ⟪cbot Y, ψ j⟫_ℂ • L (cφ Y)) := by
  have h := concrete χ hχ P
  rw [← density] at hP
  simp only [mul_sum]
  refine ⟨⟨sum_le_sum fun j _ => (h.cell_leak_reflect _).trans ?_, sum_le_sum fun j _ => (h.reflect_leave _).trans ?_⟩,
    ⟨sum_le_sum fun j _ => (h.hat_enter _).trans ?_, sum_le_sum fun j _ => (h.hat_leave _).trans ?_⟩,
    fun p => ⟨sum_le_sum fun j _ => (h.physical_enter (p j)).trans ?_, fun j => h.physical_record (p j)⟩⟩ <;> gcongr

/-- The leak is real: a query takes the empty cell, which is physical, to a vector whose part in P has squared norm
exactly the density of P. -/
theorem leak_from_empty (χ : Y → Bool) (hχ : ∑ y, (if χ y then (-1 : ℂ) else 1) = 0) (P : Finset Y) :
    let R := S (cφ Y - cbot Y)
    ‖cL P (R (cO χ (R (cbot Y - cL P (cbot Y)))))‖ ^ 2 = P.card / Fintype.card Y := by
  have h := concrete χ hχ P
  intro R
  have b : ⟪cbot Y, cbot Y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.nb]; simp
  have c : ⟪(cO χ).symm (cφ Y), cbot Y⟫_ℂ = 0 := by rw [← Cell.adj, h.Ob, h.φb]
  rw [h.Lb, sub_zero, h.off h.Lb, h.φb, b, c, ← density]; simp

omit [Nonempty Y] [DecidableEq Y] in
/-- a balanced sign: the first bit of the value -/
theorem balanced : ∑ y : Bool × Y, (if y.1 then (-1 : ℂ) else 1) = 0 := by simp [Fintype.sum_prod_type]
end Kit
#print axioms Kit.Cell.hat_enter
#print axioms Kit.Cell.hat_leave
#print axioms Kit.Cell.physical_enter
#print axioms Kit.Cell.physical_record
#print axioms Kit.one_cell
#print axioms Kit.leak_from_empty
