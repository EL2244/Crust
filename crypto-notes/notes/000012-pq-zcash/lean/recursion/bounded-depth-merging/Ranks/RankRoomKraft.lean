/-! Room under a rank: kept objects and Kraft. -/
namespace KeptTrees
inductive Tr where
  | leaf (r : Nat)
  | node (l r : Tr)
def Tr.leaves : Tr → Nat
  | .leaf _ => 1
  | .node l r => l.leaves + r.leaves
def Tr.depth : Tr → Nat
  | .leaf _ => 0
  | .node l r => max l.depth r.depth + 1
/-- most right turns on a path -/
def Tr.turns : Tr → Nat
  | .leaf _ => 0
  | .node l r => max l.turns (r.turns + 1)
def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => ch n k + ch n (k+1)
/-- sum of C(p, i) over i <= m -/
def sumC (p : Nat) : Nat → Nat
  | 0 => 1
  | m+1 => sumC p m + ch p (m+1)
theorem ch0 (n : Nat) : ch n 0 = 1 := by cases n <;> rfl
theorem sumC0 : ∀ m, sumC 0 m = 1
  | 0 => rfl
  | m+1 => by simp [sumC, sumC0 m, ch]
theorem pascal (p : Nat) : ∀ m, sumC (p+1) (m+1) = sumC p (m+1) + sumC p m
  | 0 => by simp only [sumC, ch, ch0]; omega
  | m+1 => by
    have ih := pascal p m
    have a : sumC (p+1) (m+2) = sumC (p+1) (m+1) + ch (p+1) (m+2) := rfl
    have b : ch (p+1) (m+2) = ch p (m+1) + ch p (m+2) := rfl
    have c : sumC p (m+2) = sumC p (m+1) + ch p (m+2) := rfl
    have d : sumC p (m+1) = sumC p m + ch p (m+1) := rfl
    show sumC (p+1) (m+2) = sumC p (m+2) + sumC p (m+1)
    omega
theorem pos (p : Nat) : ∀ m, 1 ≤ sumC p m
  | 0 => Nat.le_refl _
  | m+1 => by have := pos p m; simp only [sumC]; omega
theorem room_le : ∀ (t : Tr) (p m : Nat), t.depth ≤ p → t.turns ≤ m → t.leaves ≤ sumC p m
  | .leaf _, p, m, _, _ => pos p m
  | .node l r, 0, _, h, _ => by simp only [Tr.depth] at h; omega
  | .node l r, _+1, 0, _, h => by simp only [Tr.turns] at h; omega
  | .node l r, p+1, m+1, h, g => by
    simp only [Tr.depth] at h; simp only [Tr.turns] at g
    have a := room_le l p (m+1) (by omega) (by omega)
    have b := room_le r p m (by omega) (by omega)
    rw [pascal]; simp only [Tr.leaves]; omega
def full : Nat → Nat → Tr
  | 0, _ => .leaf 0
  | _+1, 0 => .leaf 0
  | p+1, m+1 => .node (full p (m+1)) (full p m)
theorem room_eq : ∀ p m, (full p m).depth ≤ p ∧ (full p m).turns ≤ m ∧ (full p m).leaves = sumC p m
  | 0, m => by simp [full, Tr.depth, Tr.turns, Tr.leaves, sumC0]
  | p+1, 0 => by simp [full, Tr.depth, Tr.turns, Tr.leaves, sumC]
  | p+1, m+1 => by
    obtain ⟨a1, a2, a3⟩ := room_eq p (m+1)
    obtain ⟨b1, b2, b3⟩ := room_eq p m
    rw [pascal]; simp only [full, Tr.depth, Tr.turns, Tr.leaves]; omega
/-- least rank of a join whose leaves have ranks -/
def Tr.rank : Tr → Nat
  | .leaf r => r
  | .node l r => max l.rank r.rank + 1
def Tr.wt : Tr → Nat
  | .leaf r => 2 ^ r
  | .node l r => l.wt + r.wt
theorem kraft : ∀ (t : Tr) (p : Nat), t.rank ≤ p → t.wt ≤ 2 ^ p
  | .leaf _, _, h => Nat.pow_le_pow_right (by omega) h
  | .node l r, 0, h => by simp only [Tr.rank] at h; omega
  | .node l r, p+1, h => by
    simp only [Tr.rank] at h
    have a := kraft l p (by omega)
    have b := kraft r p (by omega)
    simp only [Tr.wt, Nat.pow_succ]; omega
example : sumC 7 3 = 64 ∧ sumC 5 1 = 6 ∧ sumC 5 5 = 32 := by decide
#print axioms room_le
#print axioms room_eq
#print axioms kraft
end KeptTrees
