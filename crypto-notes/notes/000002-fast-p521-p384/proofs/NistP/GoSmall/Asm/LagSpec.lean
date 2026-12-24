import NistP.GoSmall.Check.LagCalls
import NistP.Inversion.Inverse
import NistP.Cert.Inv.Bridge
/-! # What is stated of divideNEON -/
namespace NistP.GoSmall.Asm.Lag
open Isa NistP.Inversion
open NistP.Cert.Inv (num)

/-- Words as elements of 32 bits, the low one first. -/
def halves (x : List W) : List W := x.flatMap fun w => [w.ext 0 32, w.ext 32 32]

/-- Limb i of number j (f, g, d, e) among the elements of a lanes30: signed, under the alternating-bit mask. -/
def limbAt (l : List W) (j i : Nat) : Int := W.sval (l.getD (4 * (i + 1) + j) 0 ^^^ 0x55555555) 32
def val (l : List W) (j : Nat) : Int := num 30 (limbAt l j) 0 18
def Loose (l : List W) : Prop := ∀ j < 4, (∀ i < 17, -2 ^ 30 ≤ limbAt l j i ∧ limbAt l j i < 2 ^ 31) ∧ |limbAt l j 17| ≤ 2 ^ 20
def Tight (l : List W) (j n : Nat) : Prop := ∀ i < n, 0 ≤ limbAt l j i ∧ limbAt l j i < 2 ^ 30
/-- The limbs of the odd m, and −1/m. -/
def Modulus (m : Nat) (l : List W) (inv : W) : Prop := m % 2 = 1 ∧ m ≤ 2 ^ 521 ∧ (∀ i < 18, (l.getD i 0).toNat < 2 ^ 30) ∧
  num 30 (fun i => (l.getD i 0).toNat) 0 18 = m ∧ (2 : Int) ^ 30 ∣ inv.toNat * m + 1

/-- a holds the 76 elements of l, the 19 of modulus, and inverse; b those of l afterwards.  From f = −m, g = x, d = 0, e = c, the numbers end as after 30·j
divsteps, where j + 1 is the count or g has become 0. -/
def Lags (count : Nat) (a b : List W) : Prop := ∀ (m : Nat) (x c : Int), Modulus m (a.drop 76) (a.getD 95 0) → 0 ≤ x → x ≤ m → |c| ≤ 2 * m →
  Loose a → Tight a 0 2 → Tight a 1 2 → val a 0 = -m → val a 1 = x → val a 2 = 0 → val a 3 = c →
  ∃ j < count, let s := run halfDelta (start m x) (30 * j)
    (j + 1 = count ∨ s.g = 0) ∧ Tight b 0 17 ∧ Tight b 2 17 ∧ val b 0 = -s.f ∧ Tracks m x c (val b 0) (val b 2) ∧ |val b 2| ≤ (j + 3) * m ∧ (x = 0 → (m : Int) ∣ val b 2)

/-- Go's arguments are the 38 words of l, the 19 elements of modulus, and inverse.  As the unit reads them, and all as elements: -/
def joined (a : List W) : List W := (List.range 38).map (a.getD · 0) ++
  ((List.range 9).map (fun i => (a.getD (38 + 2 * i) 0).ext 0 32 ||| (a.getD (39 + 2 * i) 0).ext 0 32 <<< 32) ++ [(a.getD 56 0).ext 0 32, a.getD 57 0])
def spread (a : List W) : List W := halves ((List.range 38).map (a.getD · 0)) ++ a.drop 38
/-- A function on the words, as one on Go's arguments. -/
def onCall (f : List W → List W) (a : List W) : List W := (List.range 38).map ((f (joined a)).getD · 0)

/-- The code meets its contract with a function of the 49 words that are given. -/
def Serves (env : Isa.Core.Env) (p : Isa.Core.Program) (entry count : Nat) (shown : Bool) (f : List W → List W) : Prop :=
  Valid env p (lagCall p.data.length entry count shown) (fun x => f (x.take 49)) fun _ => True

end NistP.GoSmall.Asm.Lag
