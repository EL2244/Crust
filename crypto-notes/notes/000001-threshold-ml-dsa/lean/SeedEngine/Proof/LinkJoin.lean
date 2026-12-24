import SeedEngine.Proof.LinkCoins
import SeedEngine.Proof.LinkTreeList

/-! # The link in the exponent: leaves in the tree

The leaves of bits stand at distinct positions of the tree, and ones fill the rest. The first claim `w^y` is then true exactly if
the exponents cancel the forms. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common LinkTree

/-- The table with the entry `L i` at the position of `i`, and `fill` elsewhere. -/
def placed {B A : Type} {d : ℕ} (pos : B ↪ List.Vector Bool d) (L : B → A) (fill : A) (x : List Bool) : A :=
  Function.extend (fun i => (pos i).toList) L (fun _ => fill) x

theorem placed_pos {B A : Type} {d : ℕ} (pos : B ↪ List.Vector Bool d) (L : B → A) (fill : A) (i : B) :
    placed pos L fill (pos i).toList = L i :=
  (List.Vector.toList_injective.comp pos.injective).extend_apply L _ i

theorem placed_fill {B A : Type} {d : ℕ} (pos : B ↪ List.Vector Bool d) (L : B → A) (fill : A) {x : List Bool}
    (h : ¬ ∃ i, (pos i).toList = x) : placed pos L fill x = fill := extend_apply' _ _ _ h

theorem prod_placed {B K : Type} [Fintype B] [CommMonoid K] {d : ℕ} (pos : B ↪ List.Vector Bool d) (L : B → K) :
    ∏ x : List.Vector Bool d, placed pos L 1 x.toList = ∏ i, L i :=
  (Fintype.prod_of_injective pos pos.injective L _
    (fun _ hx => placed_fill pos L 1 fun ⟨i, h⟩ => hx ⟨i, List.Vector.toList_injective h⟩)
    fun i => (placed_pos pos L 1 i).symm).symm

/-- The last claim in the form `1 + Σ eq(u, i) (w^η_i + 1) β_i`, on values or on points. -/
theorem extend_placed {B K : Type} [Fintype B] [CommRing K] [CharP K 2] {n d : ℕ} {u : List K} (hu : u.length = d)
    (pos : B ↪ List.Vector Bool d) (w : K) (η : B → ZMod n) (β : B → K) :
    extend u (placed pos (fun i => leaf w (η i) (β i)) 1) = 1 + ∑ i, eqAt u (pos i).toList * (w ^ (η i).val + 1) * β i := by
  subst hu
  have e : placed pos (fun i => leaf w (η i) (β i)) 1 = fun x => 1 + placed pos (fun i => (w ^ (η i).val + 1) * β i) 0 x := by
    funext x
    by_cases h : ∃ i, (pos i).toList = x
    · obtain ⟨i, rfl⟩ := h
      rw [placed_pos, placed_pos, leaf, mul_comm]
    · rw [placed_fill _ _ _ h, placed_fill _ _ _ h, add_zero]
  rw [e, LinkTree.extend_add, LinkTree.extend_const, extend_eq_sum]
  refine congrArg _ (Fintype.sum_of_injective pos pos.injective _ _ (fun x hx => ?_) fun i => ?_).symm
  · rw [placed_fill _ _ _ fun ⟨i, h⟩ => hx ⟨i, List.Vector.toList_injective h⟩, mul_zero]
  · rw [placed_pos, mul_assoc]

/-- Points of the bits give points of the table of leaves. -/
theorem shares_placed {H B K : Type} [CommRing K] {π : Points H K} {a : K} {S : Set H} {f d n : ℕ} (pos : B ↪ List.Vector Bool d)
    (w : K) (η : B → ZMod n) {y : H → B → K} {β : B → K} (h : ∀ i, π.Shares a S f (fun j => y j i) (β i)) (x : List Bool) :
    π.Shares a S f (fun j => placed pos (fun i => leaf w (η i) (y j i)) 1 x) (placed pos (fun i => leaf w (η i) (β i)) 1 x) := by
  have one : π.Shares a S f (fun _ => 1) 1 := ⟨1, by simp, by simp, by simp⟩
  by_cases hx : ∃ i, (pos i).toList = x
  · obtain ⟨i, rfl⟩ := hx
    simpa only [placed_pos, leaf, mul_comm] using shares_add one (shares_scale (w ^ (η i).val + 1) (h i))
  · simpa only [placed_fill _ _ _ hx] using one

variable {K R B : Type} [Field K] [CharP K 2] [Fintype R] [Fintype B] {n d : ℕ} [NeZero n] {w : K}

/-- The first claim of the tree is true exactly if the exponents cancel the forms. -/
theorem first_true (hw : orderOf w = n) (pos : B ↪ List.Vector Bool d) (χ : R → ZMod n) (c : R → B → ℤ) (y ε : R → ℤ)
    (β : B → Bool) (h : ∀ t, ε t = ∑ i, c t i * (β i).toNat - y t) :
    w ^ (∑ t, χ t * (y t : ZMod n)).val =
        ∏ x : List.Vector Bool d, placed pos (fun i => leaf w (leafExponent χ c i) (β i).toNat) 1 x.toList ↔
      ∑ t, χ t * (ε t : ZMod n) = 0 := by
  rw [prod_placed, eq_comm, leaves_forms hw χ c y ε β h]

/-- A dealer with no slack passes all own claims of its list, for all exponents and coins. -/
theorem link_accepts (hw : orderOf w = n) (pos : B ↪ List.Vector Bool d) (χ : R → ZMod n) (c : R → B → ℤ) (y : R → ℤ)
    (β : B → Bool) (h : ∀ t, ∑ i, c t i * (β i).toNat = y t) (z : ℕ → K) :
    Accepts (placed pos (fun i => leaf w (leafExponent χ c i) (β i).toNat) 1) d (w ^ (∑ t, χ t * (y t : ZMod n)).val)
      (honest (placed pos (fun i => leaf w (leafExponent χ c i) (β i).toNat) 1) d z) z := by
  rw [(first_true hw pos χ c y 0 β fun t => by simp [h t]).2 (by simp)]
  exact accepts_honest _ d z

end SeedEngine.Proof
