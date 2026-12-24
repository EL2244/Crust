import NistP.Cert.Inv.LagScaled
import NistP.Cert.Inv.Bridge
/-! # What divide30 and update30 do, in numbers -/
namespace NistP.GoSmall.Asm.Divide30
open Isa NistP.Inversion

/-- The number in lane l of the 19 rows of four words from a on: limbs of 30 bits, the last one signed. -/
def number (x : ℕ → W) (a l : ℕ) : ℤ := Cert.Inv.num 30 (fun k => (x (a + 4 * k + l)).toInt) 0 19
def Fitted (x : ℕ → W) : Prop := ∀ l < 4, ∀ k < 18, (x (4 + 4 * k + l)).toNat < 2 ^ 30
def Holds (x : ℕ → W) (f g d e : ℤ) : Prop := Fitted x ∧ number x 4 0 = f ∧ number x 4 1 = g ∧ number x 4 2 = d ∧ number x 4 3 = e
/-- The low halves of the eight words from a on. -/
def Rows (x : ℕ → W) (a : ℕ) (P : Mat) : Prop := (List.range 8).map (fun i => (x (a + i)).sval 32) = [P.u, P.r, P.u, P.r, P.v, P.q, P.v, P.q]
/-- M from m on and −1/M from i on, in the lanes of d and e. -/
def Modulus (x : ℕ → W) (m i : ℕ) (M : ℤ) : Prop :=
  (∀ l < 4, ∀ k < 19, (x (m + 4 * k + l)).toNat < 2 ^ 30) ∧ number x m 0 = 0 ∧ number x m 1 = 0 ∧
    ∀ l ∈ [2, 3], number x m l = M ∧ (2 : ℤ) ^ 30 ∣ (x (i + l)).toNat * M + 1

/-- The quotients by 2^30: of f and g if they are exact, of d and e with multiples of M. -/
def Updated (least : ℕ) (M : ℤ) (P : Mat) (f g d e : ℤ) (y : ℕ → W) : Prop :=
  Fitted y ∧ (∀ z, 2 ^ 30 * z = P.u * f + P.v * g → number y 4 0 = z) ∧ (∀ z, 2 ^ 30 * z = P.q * f + P.r * g → number y 4 1 = z) ∧
    ∃ j k : ℤ, (least ≤ j ∧ j < least + 2 ^ 30) ∧ (least ≤ k ∧ k < least + 2 ^ 30) ∧
      2 ^ 30 * number y 4 2 = P.u * d + P.v * e + j * M ∧ 2 ^ 30 * number y 4 3 = P.q * d + P.r * e + k * M

def Small (f g d e : ℤ) : Prop := |f| ≤ 2 ^ 560 ∧ |g| ≤ 2 ^ 560 ∧ |d| ≤ 2 ^ 560 ∧ |e| ≤ 2 ^ 560

/-- update30: the inputs are the words of the division30, the results below and x. -/
def Updates (least : ℕ) (x y : List W) : Prop :=
  ∀ M P f g d e, Modulus (x.getD · 0) 80 164 M → Holds (x.getD · 0) f g d e → Small f g d e → Rows (x.getD · 0) 156 P → P.RowsLe (2 ^ 30) →
    Updated least M P f g d e (y.getD · 0)

/-- divide30, from f = M, g = X, d = 0, e = c and a matrix that changes nothing: after N passes, or fewer if g is zero, a matrix waits. -/
def Divides (N : ℕ) (x y : List W) : Prop :=
  ∀ M c X, M % 2 = 1 → M ≤ 2 ^ 521 → 0 ≤ X → X ≤ M → |c| ≤ 2 * M → Modulus (x.getD · 0) 80 164 M → Holds (x.getD · 0) M X 0 c → Rows (x.getD · 0) 156 ⟨2 ^ 30, 0, 0, 2 ^ 30⟩ →
    ∃ t ≤ N, ∃ f g d e P, Waits periodThree M c X 30 24 t f g d e P ∧ (|f| ≤ M ∧ |g| ≤ M) ∧ Holds (y.getD · 0) f g d e ∧ Rows (y.getD · 0) 80 P ∧
      (t = N ∨ (after periodThree M X 24 t).g = 0)

end NistP.GoSmall.Asm.Divide30
