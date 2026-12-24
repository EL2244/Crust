import Common.Regularity.Proof.MeanIdeal

/-! # The adjoint image of a fixed vector under a uniform matrix

The adjoint multiplies by the entries of the matrix with X turned into its inverse, which is a bijection of the ring.
Each column of the matrix gives one element of the image, by an additive map onto the elements that vanish at the roots
where the vector vanishes. -/

noncomputable section
namespace Common.Regularity
open Classical Finset _root_.Common.Regularity.Ring
open scoped BigOperators
attribute [local irreducible] ideal

namespace Slots

/-- An additive map carries the uniform law to the uniform law on its range. -/
theorem expect_hom {X W : Type} [AddCommGroup X] [AddCommGroup W] [Fintype X] (f : X →+ W) (S : Finset W)
    (hS : ∀ w, w ∈ S ↔ w ∈ Set.range f) (Φ : W → ℝ) : 𝔼 x, Φ (f x) = 𝔼 w ∈ S, Φ w := by
  have maps : ∀ x ∈ (univ : Finset X), f x ∈ S := fun x _ => (hS _).2 ⟨x, rfl⟩
  have fibre : ∀ w ∈ S, #{x | f x = w} = #{x | f x = 0} := fun w hw =>
    AddMonoidHom.card_fiber_eq_of_mem_range f ((hS w).1 hw) ⟨0, f.map_zero⟩
  have hk : (#{x | f x = 0} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨0, by simp⟩)
  have hsum : ∑ x, Φ (f x) = #{x | f x = 0} * ∑ w ∈ S, Φ w := by
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, fibre w hw, nsmul_eq_mul]
  have hcard : #(univ : Finset X) = #{x | f x = 0} * #S := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := S) fun x hx => maps x hx, sum_congr rfl fibre, sum_const,
      smul_eq_mul, mul_comm]
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, hsum, hcard, Nat.cast_mul, mul_div_mul_left _ _ hk]

/-- Over independent parts, means multiply. -/
theorem expect_parts {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ} (e : X ≃ (Fin n → Y)) (Ψ : Y → ℝ) :
    𝔼 x, ∏ j, Ψ (e x j) = (𝔼 y, Ψ y) ^ n := by
  rw [expect_pow]
  exact expect_equiv e (fun x => by simp) fun _ _ => rfl

/-- The element a(1/X) of the ring. -/
def star (a : Fin 256 → Fq) : Fin 256 → Fq := fun k => if k = 0 then a 0 else -a (-k)

theorem star_star (a : Fin 256 → Fq) : star (star a) = a := by
  funext k
  by_cases h : k = 0
  · simp only [star, h, if_true]
  · simp only [star, if_neg h, neg_eq_zero, neg_neg]

theorem star_sign (a : Fin 256 → Fq) (m e : Fin 256) :
    (if m ≤ e then star a (e - m) else -star a (e - m)) = if e ≤ m then a (m - e) else -a (m - e) := by
  rcases lt_trichotomy m e with h | h | h
  · simp only [star, if_pos h.le, if_neg h.not_ge, if_neg (sub_ne_zero.2 h.ne'), neg_sub]
  · simp only [star, h, le_refl, if_true, sub_self]
  · simp only [star, if_pos h.le, if_neg h.not_ge, if_neg (sub_ne_zero.2 h.ne), neg_sub, neg_neg]

theorem app_single (A : Mat) (j : Fin 5) (e : Fin 256) (r : Fin 6) (m : Fin 256) :
    A.app (Pi.single (finProdFinEquiv (j, e)) (1 : Fq)) (finProdFinEquiv (r, m)) =
      if e ≤ m then A r j (m - e) else -A r j (m - e) := by
  simp only [Mat.app, divNat_pair, modNat_pair, ringMul, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single j (fun j' _ h => sum_eq_zero fun _ _ => if_neg fun h' => h h'.1) (by simp),
    sum_eq_single e (fun e' _ h => if_neg fun h' => h h'.2) (by simp), if_pos ⟨rfl, rfl⟩]

theorem elt_adj (A : Mat) (v : Vec 6 Fq) (j : Fin 5) :
    elt (adj A v) j = fun e => ∑ r, ringMul (star (A r j)) v r e := by
  funext e
  rw [elt, adj, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [ringMul]
  refine sum_congr rfl fun m _ => ?_
  rw [app_single, star_sign, mul_comm]

/-- The columns of a matrix, with star applied to each entry. -/
def cols : Mat ≃ (Fin 5 → Fin 6 → Fin 256 → Fq) where
  toFun A j r := star (A r j)
  invFun B r j := star (B j r)
  left_inv A := by funext r j; exact star_star _
  right_inv B := by funext j r; exact star_star _

/-- The sum of the products of a column with the elements of v. -/
def dot (v : Vec 6 Fq) : (Fin 6 → Fin 256 → Fq) →+ (Fin 256 → Fq) :=
  AddMonoidHom.mk' (fun c e => ∑ r, ringMul (c r) v r e) fun c c' => by
    funext e
    simp only [Pi.add_apply, ringMul_left_add, sum_add_distrib]

theorem ev_dot (v : Vec 6 Fq) (c : Fin 6 → Fin 256 → Fq) (i : Fin 256) :
    ev (rt i) (dot v c) = ∑ r, ev (rt i) (c r) * ev (rt i) (elt v r) := by
  have h : dot v c = fun e => ∑ r, ringMul (c r) v r e := by simp only [dot, AddMonoidHom.mk'_apply]
  rw [h, ev_sum]
  exact sum_congr rfl fun r _ => ev_ringMul (rt_pow i) _ v r

theorem mem_slots {v : Vec 6 Fq} {i : Fin 256} : i ∈ slots v ↔ ∃ r, ev (rt i) (elt v r) ≠ 0 := by
  simp only [slots, mem_filter, mem_univ, true_and]

theorem range_dot (v : Vec 6 Fq) (x : Fin 256 → Fq) : x ∈ ideal (slots v) ↔ x ∈ Set.range (dot v) := by
  rw [mem_ideal]
  constructor
  · intro hx
    have pick : ∀ i, ∃ d : Fin 6 → Fq, ∑ r, d r * ev (rt i) (elt v r) = ev (rt i) x := fun i => by
      by_cases hi : i ∈ slots v
      · obtain ⟨r, hr⟩ := mem_slots.1 hi
        refine ⟨Pi.single r (ev (rt i) x / ev (rt i) (elt v r)), ?_⟩
        rw [sum_eq_single r (fun r' _ h => by rw [Pi.single_eq_of_ne h, zero_mul]) (by simp), Pi.single_eq_same,
          div_mul_cancel₀ _ hr]
      · exact ⟨0, by simp only [Pi.zero_apply, zero_mul, sum_const_zero, hx i hi]⟩
    choose d hd using pick
    refine ⟨fun r => evE.symm fun i => d i r, ev_injective (funext fun i => ?_)⟩
    show ev (rt i) (dot v _) = ev (rt i) x
    rw [ev_dot, ← hd i]
    refine sum_congr rfl fun r _ => ?_
    rw [← evE_apply, Equiv.apply_symm_apply]
  · rintro ⟨c, rfl⟩ i hi
    rw [ev_dot]
    refine sum_eq_zero fun r _ => ?_
    rw [not_not.1 (not_exists.1 (mt mem_slots.2 hi) r), mul_zero]

end Slots
open Slots

theorem adjMean : AdjMean := fun v Φ => by
  rw [← expect_hom (dot v) _ (range_dot v) Φ, ← expect_parts cols fun c => Φ (dot v c)]
  exact expect_congr rfl fun A _ => prod_congr rfl fun j _ => congrArg Φ (elt_adj A v j)

end Common.Regularity
