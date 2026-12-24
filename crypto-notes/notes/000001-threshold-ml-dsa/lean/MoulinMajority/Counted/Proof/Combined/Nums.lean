import MoulinMajority.Counted.Proof.Combined.Main
import MoulinMajority.Counted.Proof.Coordinator.TopNums
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Combined
open MoulinMajority.Counted.Programs MoulinMajority
open MoulinMajority.Counted.Cheaters (Above at_le)
variable (P : Above) (w f : Lin) {β π : ℕ}

def wiredL : Lins := ⟨f.add 200 2, .zero, w.add (P.a + 2 ^ 15 * P.b + 2 ^ 36) 0,
  ⟨P.a + (P.b + 2) * (2 ^ 28 + 8) + 200, (P.b + 2) * 8, 2, 0⟩⟩
def moveL : Lin := (P.hub.on (P.gate.on (wiredL P w f)).up).add (lift + 200) 0
def lastL : Lin := (P.gateEnd.on (wiredL P w f)).add (2 ^ 13) 0
variable {g ζ Q : ℕ} (h : β ≤ π)
include h
theorem wired_le : let φ := wired P β (w.at π g ζ) g (f.at π g ζ + Q); let ψ := (wiredL P w f).at π g ζ
    φ.move ≤ ψ.move + 1 * Q ∧ φ.show ≤ ψ.show + 0 * Q ∧ φ.sec ≤ ψ.sec + 0 * Q ∧ φ.ora ≤ ψ.ora + 0 * Q := by
  have := Nat.mul_le_mul_left ((P.b + 2) * 8) h
  refine ⟨?_, Nat.zero_le _, le_of_eq ?_, ?_⟩
  · simp only [wired, wiredL, Lins.at, Lin.add_at]; omega
  · simp only [wired, wiredL, Lins.at, Lin.add_at]; ring
  · have e : (P.b + 2) * (big β + 8) = (P.b + 2) * (2 ^ 28 + 8) + (P.b + 2) * 8 * β := by simp only [big]; ring
    simp only [wired, wiredL, Lins.at, Lin.at, e]; omega
theorem move_le : moveOf P β π (w.at π g ζ) g (f.at π g ζ + Q) ≤ (moveL P w f).at π g ζ + P.times * Q := by
  obtain ⟨a, b, c, d⟩ := wired_le P w f (g := g) (ζ := ζ) (Q := Q) h
  have u (p : Price) := at_le p π a b c d
  simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at u
  have := at_le P.hub π (φ := (P.gate.at π (wired P β (w.at π g ζ) g (f.at π g ζ + Q))).up) (ψ := (P.gate.at π ((wiredL P w f).at π g ζ)).up) (Q := Q)
    (m₁ := P.gate.move.move) (m₂ := P.gate.show.move) (m₃ := P.gate.sec.move) (m₄ := P.gate.ora.move)
    (by have := u P.gate.move; simp only [Fees.up, Prices4.at]; omega) (by have := u P.gate.show; simp only [Fees.up, Prices4.at]; omega)
    (by have := u P.gate.sec; simp only [Fees.up, Prices4.at]; omega) (by have := u P.gate.ora; simp only [Fees.up, Prices4.at]; omega)
  simp only [moveOf, moveL, Above.times, Lin.add_at, Price.on_at, Lins.up_at, Prices4.on_at]; omega
theorem last_le (e : P.gateEnd.move = 0) : lastOf P β π (w.at π g ζ) g (f.at π g ζ + Q) ≤ (lastL P w f).at π g ζ := by
  obtain ⟨a, b, c, d⟩ := wired_le P w f (g := g) (ζ := ζ) (Q := Q) h
  have v : (lastL P w f).at π g ζ = P.gateEnd.at π ((wiredL P w f).at π g ζ) + 2 ^ 13 + 0 * π := by rw [lastL, Lin.add_at, Price.on_at]
  have key (φ ψ : Fees) (a : φ.move ≤ ψ.move + 1 * Q) (b : φ.show ≤ ψ.show + 0 * Q) (c : φ.sec ≤ ψ.sec + 0 * Q) (d : φ.ora ≤ ψ.ora + 0 * Q) :
      P.gateEnd.at π φ + 2 ^ 13 ≤ P.gateEnd.at π ψ + 2 ^ 13 + 0 * π := by
    have u := at_le P.gateEnd π a b c d
    simp only [e, Nat.mul_zero, Nat.add_zero, Nat.zero_mul] at u ⊢; omega
  exact (key _ _ a b c d).trans v.ge
end MoulinMajority.Counted.Combined
