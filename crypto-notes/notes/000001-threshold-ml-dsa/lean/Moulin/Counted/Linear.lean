import Cost.Proof.Term
set_option synthInstance.checkSynthOrder false
namespace Cost
class Lin (x e : ℕ) (a b q : outParam ℕ) : Prop where out : q = 0 → e ≤ a + b * x
variable {x e e' a b q a' b' q' A B : ℕ}
theorem size_le_self (x : ℕ) : x.size ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
instance (priority := 10) : Lin x e e 0 0 := ⟨fun _ => by omega⟩
instance [h : Lin x e a b q] [h' : Lin x e' a' b' q'] : Lin x (e + e') (a + a') (b + b') (q + q') :=
  ⟨fun z => by have := h.out (by omega); have := h'.out (by omega); rw [Nat.add_mul]; omega⟩
instance [h : Lin x e a b q] [h' : Lin x e' a' b' q'] : Lin x (max e e') (max a a') (max b b') (q + q') := ⟨fun z => by
  have := h.out (by omega); have := h'.out (by omega)
  have := Nat.mul_le_mul_right x (le_max_left b b'); have := Nat.mul_le_mul_right x (le_max_right b b'); omega⟩
instance [h : Lin x e a b q] [h' : Lin x e' a' b' q'] : Lin x (e * e') (a * a') (a * b' + b * a') (q + q' + b * b') := ⟨fun z => by
  refine (Nat.mul_le_mul (h.out (by omega)) (h'.out (by omega))).trans (le_of_eq ?_)
  have : b * b' = 0 := by omega
  calc _ = a * a' + (a * b' + b * a') * x + b * b' * (x * x) := by ring
    _ = _ := by rw [this, Nat.zero_mul, Nat.add_zero]⟩
instance [h : Lin x e a b q] : Lin x e.size (if b = 0 then a.size else a) b q := ⟨fun z => by
  have := h.out z; have := size_le_self e
  split_ifs with g
  · subst g; exact (Nat.size_le_size (by omega)).trans (Nat.le_add_right _ _)
  · omega⟩
instance [h : Lin x e.size a b q] : Lin x (wd e) (a + 1) b q := ⟨fun z => by have := h.out z; rw [wd_eq]; omega⟩
instance (priority := 20) : Lin x x 0 1 0 := ⟨fun _ => by omega⟩
theorem Lin.le (x : ℕ) [h : Lin x e a b q] (g : q = 0 ∧ a ≤ A ∧ b ≤ B) : e ≤ A + B * x :=
  (h.out g.1).trans (Nat.add_le_add g.2.1 (Nat.mul_le_mul_right x g.2.2))
end Cost
