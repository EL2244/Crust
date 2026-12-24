import RobustTables.Statement.Coded.Codes

/-! # Rules for free wires read their cells alone, and their values stay short -/
noncomputable section
namespace RobustTables
open Coded Function
open Cost (Data Val)
open Cost.Data (code)
namespace Coded.Rules
variable {α : Type} [Data α]

theorem one_le_size (v : Val) : 1 ≤ v.size := by cases v <;> simp [Val.size]
theorem size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size + 1 := by
  rw [Nat.size_le]
  have a := Nat.lt_size_self x
  have b := Nat.lt_size_self y
  have c : 2 ^ x.size ≤ 2 ^ (x.size + y.size) := Nat.pow_le_pow_right two_pos (by omega)
  have d : 2 ^ y.size ≤ 2 ^ (x.size + y.size) := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_succ]; omega
theorem size_mul_le (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)
theorem mod_le (x y : ℤ) : (x % y).natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
  by_cases h : y = 0
  · subst h; simp
  · have a := Int.emod_nonneg x h
    have b := Int.emod_lt_abs x h
    have : (x % y).natAbs ≤ y.natAbs := by
      have c : |y| = (y.natAbs : ℤ) := (Int.natCast_natAbs y).symm
      omega
    exact (Nat.size_le_size this).trans (by omega)
theorem size_node (k : ℕ) (a b : Val) : (Val.pair (.num k) (.pair a b)).size = k.size + a.size + b.size + 3 := by simp only [Val.size]; omega

omit [Data α] in
theorem reads (r : Rule α) (u u' : α → ℤ) (h : ∀ y ∈ r.cells, u y = u' y) : r.eval u = r.eval u' := by
  induction r with
  | num n => rfl
  | cell y => exact h y (by simp [Rule.cells])
  | add a b ia ib | mul a b ia ib | div a b ia ib | mod a b ia ib =>
    simp only [Rule.cells, List.mem_append] at h
    simp only [Rule.eval, ia fun y e => h y (.inl e), ib fun y e => h y (.inr e)]
theorem few (r : Rule α) : r.cells.length ≤ r.tree.size := by
  induction r with
  | num n => simp [Rule.cells]
  | cell y => exact one_le_size _
  | add a b ia ib | mul a b ia ib | div a b ia ib | mod a b ia ib =>
    simp only [Rule.cells, Rule.tree, List.length_append, size_node]; omega
theorem short (r : Rule α) (u : α → ℤ) (b : ℕ) (hb : 1 ≤ b) (h : ∀ y ∈ r.cells, (u y).natAbs.size ≤ b) : (r.eval u).natAbs.size ≤ r.tree.size * b := by
  have grow (k x y : ℕ) : x * b + y * b + 1 ≤ (k + x + y + 3) * b := by nlinarith [Nat.zero_le (k * b)]
  induction r with
  | num n =>
    have : n.natAbs.size ≤ (Rule.num n : Rule α).tree.size := by
      show _ ≤ (Val.pair (.num 0) (.pair (.num (if n < 0 then 1 else 0)) (.num n.natAbs))).size
      simp only [Val.size]; omega
    exact this.trans (Nat.le_mul_of_pos_right _ hb)
  | cell y => exact (h y (by simp [Rule.cells])).trans (Nat.le_mul_of_pos_left _ (one_le_size _))
  | add x y ix iy =>
    simp only [Rule.cells, List.mem_append] at h
    have := ix fun z e => h z (.inl e); have := iy fun z e => h z (.inr e)
    have := (Nat.size_le_size (Int.natAbs_add_le (x.eval u) (y.eval u))).trans (size_add_le _ _)
    have := grow (Nat.size 2) x.tree.size y.tree.size
    simp only [Rule.eval, Rule.tree, size_node]; omega
  | mul x y ix iy =>
    simp only [Rule.cells, List.mem_append] at h
    have := ix fun z e => h z (.inl e); have := iy fun z e => h z (.inr e)
    have := size_mul_le (x.eval u).natAbs (y.eval u).natAbs
    have := grow (Nat.size 3) x.tree.size y.tree.size
    simp only [Rule.eval, Rule.tree, size_node, Int.natAbs_mul]; omega
  | div x y ix iy =>
    simp only [Rule.cells, List.mem_append] at h
    have := ix fun z e => h z (.inl e)
    have := Nat.size_le_size (Int.natAbs_ediv_le_natAbs (x.eval u) (y.eval u))
    have := grow (Nat.size 4) x.tree.size y.tree.size
    simp only [Rule.eval, Rule.tree, size_node]; omega
  | mod x y ix iy =>
    simp only [Rule.cells, List.mem_append] at h
    have := ix fun z e => h z (.inl e); have := iy fun z e => h z (.inr e)
    have := mod_le (x.eval u) (y.eval u)
    have := grow (Nat.size 5) x.tree.size y.tree.size
    simp only [Rule.eval, Rule.tree, size_node]; omega
end Coded.Rules

theorem codedRules : CodedRules := fun _ _ r u u' => ⟨Rules.reads r u u', Rules.few r, Rules.short r u⟩

end RobustTables
