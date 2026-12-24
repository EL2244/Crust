import Rime.Counted.Proof.Base
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
variable {φ : Fees} {e e' k k' l l' n : ℕ} {p q A B : Price}

def _root_.Rime.Counted.Price.add (p q : Price) : Price :=
  ⟨p.a + q.a, p.β + q.β, p.ψ + q.ψ, p.μ + q.μ, p.γ + q.γ, p.call + q.call, p.big + q.big, p.cell + q.cell, p.bit + q.bit, p.long + q.long, p.op + q.op, p.req + q.req⟩
def _root_.Rime.Counted.Price.times (k : ℕ) (p : Price) : Price :=
  ⟨k * p.a, k * p.β, k * p.ψ, k * p.μ, k * p.γ, k * p.call, k * p.big, k * p.cell, k * p.bit, k * p.long, k * p.op, k * p.req⟩
def _root_.Rime.Counted.Price.top (p q : Price) : Price :=
  ⟨max p.a q.a, max p.β q.β, max p.ψ q.ψ, max p.μ q.μ, max p.γ q.γ, max p.call q.call,
    max p.big q.big, max p.cell q.cell, max p.bit q.bit, max p.long q.long, max p.op q.op, max p.req q.req⟩
theorem _root_.Rime.Counted.Price.add_at (p q : Price) : (p.add q).at φ = p.at φ + q.at φ := by simp only [Price.add, Price.at]; ring
theorem _root_.Rime.Counted.Price.times_at (p : Price) : (p.times k).at φ = k * p.at φ := by simp only [Price.times, Price.at]; ring
theorem _root_.Rime.Counted.Price.mk_at (a b c d e f g h i j k l : ℕ) : (⟨a, b, c, d, e, f, g, h, i, j, k, l⟩ : Price).at φ = a + b * φ.β + c * φ.ψ +
    d * φ.μ + e * φ.γ + f * φ.call + g * φ.big + h * φ.cell + i * φ.bit + j * φ.long + k * φ.op + l * φ.req := rfl
theorem _root_.Rime.Counted.Price.le_top (p q : Price) : p.at φ ≤ (p.top q).at φ ∧ q.at φ ≤ (p.top q).at φ := by
  simp only [Price.top, Price.at]; constructor <;> gcongr <;> simp
def _root_.Rime.Counted.Price.under (p q : Price) : Prop :=
  p.a ≤ q.a ∧ p.β ≤ q.β ∧ p.ψ ≤ q.ψ ∧ p.μ ≤ q.μ ∧ p.γ ≤ q.γ ∧ p.call ≤ q.call ∧
    p.big ≤ q.big ∧ p.cell ≤ q.cell ∧ p.bit ≤ q.bit ∧ p.long ≤ q.long ∧ p.op ≤ q.op ∧ p.req ≤ q.req
instance : Decidable (p.under q) := by unfold Price.under; infer_instance
theorem _root_.Rime.Counted.Price.under.le (h : p.under q) : p.at φ ≤ q.at φ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h; simp only [Price.at]; gcongr

class Shut (n : ℕ) : Prop where
instance [_root_.Cost.Numeral n] : Shut n := ⟨⟩
instance [Shut k] [Shut n] : Shut (k + n) := ⟨⟩
instance [Shut k] [Shut n] : Shut (k * n) := ⟨⟩
instance [Shut k] [Shut n] : Shut (k ^ n) := ⟨⟩
instance [Shut n] : Shut n.size := ⟨⟩
class Bill (φ : Fees) (A B : Price) (e : ℕ) (p : outParam Price) (k l : outParam ℕ) : Prop where
  out : e ≤ p.at φ + k * A.at φ + l * B.at φ
instance (priority := 1200) : Bill φ A B (A.at φ) {} 1 0 := ⟨by omega⟩
instance (priority := 1150) : Bill φ A B (B.at φ) {} 0 1 := ⟨by omega⟩
instance (priority := 900) [Shut n] : Bill φ A B n { a := n } 0 0 := ⟨by simp only [Price.at]; omega⟩
instance : Bill φ A B (p.at φ) p 0 0 := ⟨by omega⟩
instance : Bill φ A B φ.β { β := 1 } 0 0 := ⟨by simp only [Price.at]; omega⟩
instance : Bill φ A B φ.ψ { ψ := 1 } 0 0 := ⟨by simp only [Price.at]; omega⟩
instance : Bill φ A B φ.μ { μ := 1 } 0 0 := ⟨by simp only [Price.at]; omega⟩
instance : Bill φ A B φ.call { call := 1 } 0 0 := ⟨by simp only [Price.at]; omega⟩
instance : Bill φ A B φ.big { big := 1 } 0 0 := ⟨by simp only [Price.at]; omega⟩
instance : Bill φ A B φ.bit { bit := 1 } 0 0 := ⟨by simp only [Price.at]; omega⟩
instance : Bill φ A B φ.long { long := 1 } 0 0 := ⟨by simp only [Price.at]; omega⟩
instance : Bill φ A B φ.op { op := 1 } 0 0 := ⟨by simp only [Price.at]; omega⟩
instance : Bill φ A B φ.req { req := 1 } 0 0 := ⟨by simp only [Price.at]; omega⟩
instance [h : Bill φ A B e p k l] [h' : Bill φ A B e' q k' l'] : Bill φ A B (e + e') (p.add q) (k + k') (l + l') :=
  ⟨by have := h.out; have := h'.out; rw [Price.add_at, Nat.add_mul, Nat.add_mul]; omega⟩
instance [Shut n] [h : Bill φ A B e p k l] : Bill φ A B (n * e) (p.times n) (n * k) (n * l) :=
  ⟨by have := Nat.mul_le_mul_left n h.out; rw [Price.times_at, Nat.mul_assoc, Nat.mul_assoc]; rw [Nat.mul_add, Nat.mul_add] at this; exact this⟩
instance [h : Bill φ A B e p k l] [h' : Bill φ A B e' q k' l'] : Bill φ A B (max e e') (p.top q) (max k k') (max l l') := ⟨by
  have := h.out; have := h'.out; have := Price.le_top (φ := φ) p q
  have := Nat.mul_le_mul_right (A.at φ) (le_max_left k k'); have := Nat.mul_le_mul_right (A.at φ) (le_max_right k k')
  have := Nat.mul_le_mul_right (B.at φ) (le_max_left l l'); have := Nat.mul_le_mul_right (B.at φ) (le_max_right l l'); omega⟩
theorem paid₂ [h : Bill φ A B e p k l] (g : p.under q ∧ k ≤ k' ∧ l ≤ l') : e ≤ q.at φ + k' * A.at φ + l' * B.at φ :=
  h.out.trans (by obtain ⟨a, b, c⟩ := g; have := a.le (φ := φ); gcongr)
@[irreducible] def free : Price := {}
theorem free_at : free.at φ = 0 := by simp [free, Price.at]
theorem paid₁ [h : Bill φ A free e p k l] (g : p.under q ∧ k ≤ k') : e ≤ q.at φ + k' * A.at φ :=
  (paid₂ (h := h) ⟨g.1, g.2, le_rfl⟩).trans_eq (by rw [free_at, Nat.mul_zero, Nat.add_zero])
theorem paid₀ [h : Bill φ free free e p k l] (g : p.under q) : e ≤ q.at φ :=
  (paid₁ (h := h) ⟨g, le_rfl⟩).trans_eq (by rw [free_at, Nat.mul_zero, Nat.add_zero])
end Rime.Counted.Upper
