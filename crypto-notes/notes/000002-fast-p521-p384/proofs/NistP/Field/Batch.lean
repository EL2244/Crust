import NistP.Field.BatchDefs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Batch inversion

Montgomery's trick (P. L. Montgomery, *Speeding the Pollard and elliptic curve methods of
factorization*, Math. Comp. 1987) as a chain and as a tree, and the products of all but one of
`n` elements, which bring `n` fractions to a common denominator without any inversion.
-/
namespace NistP.Limbs

section Field
variable {F : Type} [Field F]

theorem batchGo_eq {inv : F → F} (hinv : ∀ x ≠ 0, inv x = x⁻¹) {acc : F} (ha : acc ≠ 0)
    {xs : List F} (h : ∀ x ∈ xs, x ≠ 0) : batchGo inv acc xs = (acc⁻¹, xs.map (·⁻¹)) := by
  induction xs generalizing acc with
  | nil => simp [batchGo, hinv acc ha]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    rw [batchGo, ih (mul_ne_zero ha hx) fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp only [List.map_cons, Prod.mk.injEq, List.cons.injEq, and_true]
    constructor <;> field_simp

/-- STATUS: Montgomery's trick: if no element of the list is zero, one inversion of the product of
all gives all the inverses (`batchGoC_eq` counts the products). -/
theorem batchInv_eq {inv : F → F} (hinv : ∀ x ≠ 0, inv x = x⁻¹) {l : List F}
    (h : ∀ x ∈ l, x ≠ 0) : batchInv inv l = l.map (·⁻¹) := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [batchInv]
    rw [batchGo_eq hinv (h x List.mem_cons_self) fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem batchGo_zero {inv : F → F} (h0 : inv 0 = 0) {acc : F} {xs : List F}
    (h : acc = 0 ∨ 0 ∈ xs) : batchGo inv acc xs = (0, xs.map fun _ => 0) := by
  induction xs generalizing acc with
  | nil => rcases h with rfl | h; · simp [batchGo, h0]
           · simp at h
  | cons x xs ih =>
    have : acc * x = 0 ∨ 0 ∈ xs := by
      rcases h with rfl | h
      · simp
      · rcases List.mem_cons.1 h with rfl | h
        · simp
        · exact .inr h
    rw [batchGo, ih this]; simp

/-- STATUS: one zero spoils a batch: if the inversion sends 0 to 0 and some input is zero, every
output of Montgomery's trick is zero. -/
theorem batchInv_zero {inv : F → F} (h0 : inv 0 = 0) {l : List F} (h : 0 ∈ l) :
    batchInv inv l = l.map fun _ => 0 := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [batchInv]
    rw [batchGo_zero h0 ((List.mem_cons.1 h).imp Eq.symm id)]; rfl

/-- STATUS: with zeros replaced by any nonzero stand-in before and the results masked after, batch
inversion is right for all inputs, 0 going to 0; the inversion itself is never called on 0 (nothing
is assumed of it there). -/
theorem batchInvMasked_eq [DecidableEq F] {inv : F → F} (hinv : ∀ x ≠ 0, inv x = x⁻¹) {c : F}
    (hc : c ≠ 0) (l : List F) :
    batchInvMasked (fun x => decide (x = 0)) c 0 inv l = l.map (·⁻¹) := by
  rw [batchInvMasked, batchInv_eq hinv]
  · induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.zipWith_cons_cons, ih]
      by_cases hx : x = 0 <;> simp [hx]
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    by_cases hy : y = 0 <;> simp [hy, hc]

end Field

/-- STATUS: the same program with a counter: it returns what `batchGo` returns and makes three
products for each element after the first, so `3 (n - 1)` for `n` elements. -/
theorem batchGoC_eq {M : Type} [Mul M] (inv : M → M) (acc : M) (xs : List M) (n : ℕ) :
    batchGoC inv acc xs n = (batchGo inv acc xs, n + 3 * xs.length) := by
  induction xs generalizing acc n with
  | nil => rfl
  | cons x xs ih =>
    simp only [batchGoC, batchGo, bind, StateT.bind, mulC, ih, pure, StateT.pure, List.length_cons]
    congr 1; ring

namespace PTree
section Monoid
variable {M : Type} [CommMonoid M]

theorem prod_eq (t : PTree M) : t.prod = t.leaves.prod := by
  induction t with
  | leaf x => simp [prod, leaves]
  | node l r hl hr => simp [prod, leaves, hl, hr]

theorem length_down (u : M) (t : PTree M) : (t.down u).length = t.leaves.length := by
  induction t generalizing u with
  | leaf x => rfl
  | node l r hl hr => simp [down, leaves, hl, hr]

theorem down_eq (u : M) (t : PTree M) (i : ℕ) (h : i < t.leaves.length) :
    (t.down u)[i]'(by rwa [length_down]) = u * (t.leaves.eraseIdx i).prod := by
  induction t generalizing u i with
  | leaf x =>
    have : i = 0 := by simpa [leaves] using h
    subst this; simp [down, leaves]
  | node l r hl hr =>
    simp only [down, leaves]
    by_cases hi : i < l.leaves.length
    · rw [List.getElem_append_left (by rwa [length_down]), hl _ _ hi,
        List.eraseIdx_append_of_lt_length hi, List.prod_append, prod_eq, mul_assoc, mul_comm r.leaves.prod]
    · have hi' : l.leaves.length ≤ i := not_lt.1 hi
      have h2 : i - l.leaves.length < r.leaves.length := by
        simp only [leaves, List.length_append] at h; omega
      rw [List.getElem_append_right (by rwa [length_down])]
      simp only [length_down]
      rw [hr _ _ h2, List.eraseIdx_append_of_length_le hi', List.prod_append, prod_eq, mul_assoc]

/-- STATUS: products of all but one: for any split of `n` elements of a commutative monoid into two
trees, entry `i` of the result is the product of all elements but the `i`-th (zeros allowed, no
inversion). -/
theorem allButOne_eq (l r : PTree M) (i : ℕ) (h : i < (l.leaves ++ r.leaves).length) :
    (allButOne l r)[i]? = some ((l.leaves ++ r.leaves).eraseIdx i).prod := by
  have e : allButOne l r = (node l r).down 1 := by simp [allButOne, down]
  have := down_eq (1 : M) (node l r) i h
  rw [one_mul] at this
  rw [e, List.getElem?_eq_getElem (by rw [length_down]; exact h), this]; rfl

end Monoid

/-- The tree with its kept products. -/
def kept {M : Type} [Mul M] : PTree M → KTree M
  | leaf x => .leaf x
  | node l r => .node (l.prod * r.prod) l.kept r.kept

section Count
variable {M : Type} [Mul M]

theorem kept_top (t : PTree M) : t.kept.top = t.prod := by cases t <;> rfl

omit [Mul M] in
theorem leaves_pos (t : PTree M) : 0 < t.leaves.length := by
  induction t with
  | leaf x => simp [leaves]
  | node l r hl hr => simp only [leaves, List.length_append]; omega

theorem upC_eq (t : PTree M) (n : ℕ) : t.upC n = (t.kept, n + (t.leaves.length - 1)) := by
  induction t generalizing n with
  | leaf x => rfl
  | node l r hl hr =>
    have := l.leaves_pos; have := r.leaves_pos
    simp only [upC, bind, StateT.bind, hl, hr, mulC, pure, StateT.pure, kept_top, kept, leaves,
      List.length_append]
    congr 1; omega

theorem downC_eq (u : M) (t : PTree M) (n : ℕ) :
    t.kept.downC u n = (t.down u, n + 2 * (t.leaves.length - 1)) := by
  induction t generalizing u n with
  | leaf x => rfl
  | node l r hl hr =>
    have := l.leaves_pos; have := r.leaves_pos
    simp only [kept, KTree.downC, bind, StateT.bind, hl, hr, mulC, pure, StateT.pure, kept_top, down,
      leaves, List.length_append]
    congr 1; omega

/-- STATUS: costs, from the same programs run with a counter and with the subtrees' products kept, for
every shape of tree with `n` leaves: inversion by a tree takes `3n - 3` products, the products of all but
one `3n - 6` (the product of all is one more). -/
theorem cost_eq (inv : M → M) (t l r : PTree M) :
    t.invC inv 0 = (t.inv inv, 3 * t.leaves.length - 3) ∧
    allButOneC l r 0 = (allButOne l r, 3 * (l.leaves ++ r.leaves).length - 6) := by
  have := l.leaves_pos; have := r.leaves_pos; have := t.leaves_pos
  constructor
  · simp only [invC, bind, StateT.bind, upC_eq, downC_eq, kept_top, PTree.inv]
    congr 1; omega
  · simp only [allButOneC, bind, StateT.bind, upC_eq, downC_eq, kept_top, allButOne, pure,
      StateT.pure, List.length_append]
    congr 1; omega

end Count

variable {F : Type} [Field F]

theorem down_inv {t : PTree F} (h : ∀ x ∈ t.leaves, x ≠ 0) (c : F) :
    t.down (c * t.prod⁻¹) = t.leaves.map fun x => c * x⁻¹ := by
  induction t generalizing c with
  | leaf x => rfl
  | node l r hl hr =>
    have h1 : ∀ x ∈ l.leaves, x ≠ 0 := fun x hx => h x (List.mem_append_left _ hx)
    have h2 : ∀ x ∈ r.leaves, x ≠ 0 := fun x hx => h x (List.mem_append_right _ hx)
    have p1 : l.prod ≠ 0 := by rw [prod_eq]; exact List.prod_ne_zero fun h0 => h1 0 h0 rfl
    have p2 : r.prod ≠ 0 := by rw [prod_eq]; exact List.prod_ne_zero fun h0 => h2 0 h0 rfl
    have e1 : c * (l.prod * r.prod)⁻¹ * r.prod = c * l.prod⁻¹ := by field_simp
    have e2 : c * (l.prod * r.prod)⁻¹ * l.prod = c * r.prod⁻¹ := by field_simp
    simp only [down, prod, leaves, List.map_append, e1, e2, hl h1, hr h2]

/-- STATUS: batch inversion by a product tree of any shape gives the inverses of all leaves if none
is zero. -/
theorem inv_eq {inv : F → F} (hinv : ∀ x ≠ 0, inv x = x⁻¹) {t : PTree F}
    (h : ∀ x ∈ t.leaves, x ≠ 0) : t.inv inv = t.leaves.map (·⁻¹) := by
  have p : t.prod ≠ 0 := by rw [prod_eq]; exact List.prod_ne_zero fun h0 => h 0 h0 rfl
  have := down_inv h 1
  simpa [PTree.inv, hinv _ p] using this

end PTree

/-- STATUS: products of all but one across eight lanes by three exchanges of lanes (`l ↦ l xor 1, 2, 4`):
with `k₁ l = g l · g (l xor 1)` and `k₂ l = k₁ l · k₁ (l xor 2)`, lane `l` gets the product of the other
seven as `g (l xor 1) · (k₁ (l xor 2) · k₂ (l xor 4))`, and `k₂ l · k₂ (l xor 4)` is the product of all. -/
theorem butterfly {M : Type} [CommMonoid M] (g : ℕ → M) {l : ℕ} (hl : l < 8) :
    let k₁ := fun l => g l * g (l ^^^ 1)
    let k₂ := fun l => k₁ l * k₁ (l ^^^ 2)
    g (l ^^^ 1) * (k₁ (l ^^^ 2) * k₂ (l ^^^ 4)) = (((List.range 8).erase l).map g).prod ∧
      k₂ l * k₂ (l ^^^ 4) = ((List.range 8).map g).prod := by
  interval_cases l <;> simp [List.range_succ] <;> constructor <;> ac_rfl

/-! Sanity checks. -/
example : batchInv (·⁻¹) [(2 : ℚ), 3, 5] = [1 / 2, 1 / 3, 1 / 5] := by decide +kernel
example : batchInv (·⁻¹) [(2 : ℚ), 0, 5] = [0, 0, 0] := by decide +kernel
example : batchInvMasked (fun x => decide (x = 0)) 7 0 (·⁻¹) [(2 : ℚ), 0, 5] = [1 / 2, 0, 1 / 5] := by
  decide +kernel
example : PTree.allButOne (.node (.leaf 2) (.leaf 3)) (.node (.leaf 0) (.leaf 7)) = [0, 0, 42, 0] := by
  decide

end NistP.Limbs
