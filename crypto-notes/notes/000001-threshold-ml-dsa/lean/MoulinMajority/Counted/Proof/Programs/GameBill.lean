import Mathlib
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Programs
structure Coefs where (a b₁ b₂ b₃ b₄ b₅ b₆ : ℕ)
namespace Coefs
def add (p q : Coefs) : Coefs := ⟨p.a + q.a, p.b₁ + q.b₁, p.b₂ + q.b₂, p.b₃ + q.b₃, p.b₄ + q.b₄, p.b₅ + q.b₅, p.b₆ + q.b₆⟩
def top (p q : Coefs) : Coefs :=
  ⟨max p.a q.a, max p.b₁ q.b₁, max p.b₂ q.b₂, max p.b₃ q.b₃, max p.b₄ q.b₄, max p.b₅ q.b₅, max p.b₆ q.b₆⟩
def scale (k : ℕ) (p : Coefs) : Coefs := ⟨k * p.a, k * p.b₁, k * p.b₂, k * p.b₃, k * p.b₄, k * p.b₅, k * p.b₆⟩
def on (p x : Coefs) : ℕ := p.a + p.b₁ * x.b₁ + p.b₂ * x.b₂ + p.b₃ * x.b₃ + p.b₄ * x.b₄ + p.b₅ * x.b₅ + p.b₆ * x.b₆
def Under (p q : Coefs) : Prop := p.a ≤ q.a ∧ p.b₁ + p.b₂ ≤ q.b₁ + q.b₂ ∧ q.b₁ = 0 ∧ p.b₃ ≤ q.b₃ ∧ p.b₄ ≤ q.b₄ ∧ p.b₅ ≤ q.b₅ ∧ p.b₆ ≤ q.b₆
instance (p q : Coefs) : Decidable (p.Under q) := by unfold Under; infer_instance
theorem on_add (p q x : Coefs) : (p.add q).on x = p.on x + q.on x := by simp only [on, add, Nat.add_mul]; omega
theorem on_scale (k : ℕ) (p x : Coefs) : (p.scale k).on x = k * p.on x := by simp only [on, scale, Nat.mul_add, Nat.mul_assoc]
theorem on_le {p q x : Coefs} (a : p.a ≤ q.a) (b₁ : p.b₁ ≤ q.b₁) (b₂ : p.b₂ ≤ q.b₂) (b₃ : p.b₃ ≤ q.b₃) (b₄ : p.b₄ ≤ q.b₄) (b₅ : p.b₅ ≤ q.b₅)
    (b₆ : p.b₆ ≤ q.b₆) : p.on x ≤ q.on x := by unfold on; gcongr
end Coefs
variable {x p q : Coefs} {e e' k x₁ x₂ x₃ x₄ x₅ x₆ : ℕ}
class Bill (x : Coefs) (e : ℕ) (p : outParam Coefs) (exact : outParam Bool) : Prop where
  (le : e ≤ p.on x) (ge : exact → p.on x ≤ e)
instance (priority := 100) : Bill x e ⟨e, 0, 0, 0, 0, 0, 0⟩ true := ⟨by simp [Coefs.on], by simp [Coefs.on]⟩
instance {s t} [h : Bill x e p s] [h' : Bill x e' q t] : Bill x (e + e') (p.add q) (s && t) :=
  ⟨Coefs.on_add .. ▸ Nat.add_le_add h.le h'.le, fun g => Coefs.on_add .. ▸ Nat.add_le_add (h.ge (by simp_all)) (h'.ge (by simp_all))⟩
instance {s} [h : Bill x e p s] : Bill x (k * e) (p.scale k) s :=
  ⟨Coefs.on_scale .. ▸ Nat.mul_le_mul_left k h.le, fun g => Coefs.on_scale .. ▸ Nat.mul_le_mul_left k (h.ge g)⟩
instance {s t} [h : Bill x e p s] [h' : Bill x e' q t] : Bill x (max e e') (p.top q) false :=
  ⟨max_le (h.le.trans (Coefs.on_le (le_max_left ..) (le_max_left ..) (le_max_left ..) (le_max_left ..) (le_max_left ..) (le_max_left ..) (le_max_left ..)))
    (h'.le.trans (Coefs.on_le (le_max_right ..) (le_max_right ..) (le_max_right ..) (le_max_right ..) (le_max_right ..) (le_max_right ..)
      (le_max_right ..))), nofun⟩
instance (priority := 200) : Bill ⟨0, x₁, x₂, x₃, x₄, x₅, x₆⟩ x₁ ⟨0, 1, 0, 0, 0, 0, 0⟩ true := ⟨by simp [Coefs.on], by simp [Coefs.on]⟩
instance (priority := 200) : Bill ⟨0, x₁, x₂, x₃, x₄, x₅, x₆⟩ x₂ ⟨0, 0, 1, 0, 0, 0, 0⟩ true := ⟨by simp [Coefs.on], by simp [Coefs.on]⟩
instance (priority := 200) : Bill ⟨0, x₁, x₂, x₃, x₄, x₅, x₆⟩ x₃ ⟨0, 0, 0, 1, 0, 0, 0⟩ true := ⟨by simp [Coefs.on], by simp [Coefs.on]⟩
instance (priority := 200) : Bill ⟨0, x₁, x₂, x₃, x₄, x₅, x₆⟩ x₄ ⟨0, 0, 0, 0, 1, 0, 0⟩ true := ⟨by simp [Coefs.on], by simp [Coefs.on]⟩
instance (priority := 200) : Bill ⟨0, x₁, x₂, x₃, x₄, x₅, x₆⟩ x₅ ⟨0, 0, 0, 0, 0, 1, 0⟩ true := ⟨by simp [Coefs.on], by simp [Coefs.on]⟩
instance (priority := 200) : Bill ⟨0, x₁, x₂, x₃, x₄, x₅, x₆⟩ x₆ ⟨0, 0, 0, 0, 0, 0, 1⟩ true := ⟨by simp [Coefs.on], by simp [Coefs.on]⟩
theorem billed (x₁ x₂ x₃ x₄ x₅ x₆ : ℕ) (l : x₁ ≤ x₂) {s t} [h : Bill ⟨0, x₁, x₂, x₃, x₄, x₅, x₆⟩ e p s] [h' : Bill ⟨0, x₁, x₂, x₃, x₄, x₅, x₆⟩ e' q t]
    (g : t = true ∧ p.Under q) : e ≤ e' := by
  obtain ⟨g, a, b, z, b₃, b₄, b₅, b₆⟩ := g
  refine h.le.trans (le_trans ?_ (h'.ge g))
  have := Nat.mul_le_mul_left p.b₁ l; have := Nat.mul_le_mul_right x₂ b; have := Nat.mul_le_mul_right x₃ b₃
  have := Nat.mul_le_mul_right x₄ b₄; have := Nat.mul_le_mul_right x₅ b₅; have := Nat.mul_le_mul_right x₆ b₆
  simp only [Coefs.on, z, Nat.add_mul, Nat.zero_mul] at *; omega
end MoulinMajority.Counted.Programs
