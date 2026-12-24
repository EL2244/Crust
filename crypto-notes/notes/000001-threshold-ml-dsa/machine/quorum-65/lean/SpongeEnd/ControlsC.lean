import SpongeEnd.Priced
/-! Controls: the terms beside the advantages, in numbers. No theorem uses them. -/
namespace Threshold.Moulin.Perm.Control
open Processor Sponge
open E2E (advMLWE)
set_option exponentiation.threshold 600

/-- The terms of Secure and of Under beside the advantages, for g = z.g / m; the factors of V in Priced and Line. -/
def own (z : Size) (g l : Nat) : Rat :=
  let few := z.q + 2 ^ 33 * (z.n + 1)
  21 / 20 * (g * (1 / 2 ^ 195 + seeds few z.n) + delta (1 / 2 ^ 255) (4 * z.q + 2 ^ 33 * (z.n + 1)) z.n (z.k * z.r) + meet z.k few + 1 / 2 ^ 289) + term (few + l / 136)
def ownA (z : Size) (g l ν : Nat) : Rat :=
  let few := z.q + 2 ^ 34 * (z.n + 1)
  21 / 20 * (g * (1 / 2 ^ 195 + seeds few z.n) + checks z ν + deltaA (1 / 2 ^ 255) (4 * z.q + 2 ^ 34 * (z.n + 1)) z.n (z.k * z.r) + meet z.k few + 1 / 2 ^ 290) +
    term (few + l / 136)
def line (k g : Nat) : Rat := 1 / 2 ^ 252 + g / 2 ^ 259 + 17 * k / 2 ^ 260
def lineA (k g : Nat) : Rat := 5 / 2 ^ 253 + g / 2 ^ 259 + 17 * k / 2 ^ 260
theorem sorted (g e a s v d t y p : Rat) :
    21 / 20 * (g * (e + a + s) + v + d + t + y) + p = 21 / 20 * (g * e + v) + (21 / 20 * (g * (a + s) + d + t + y) + p) := by grind
theorem sortedA (g e a s c v d t y p : Rat) :
    21 / 20 * (g * (e + a + s) + c + v + d + t + y) + p = 21 / 20 * (g * e + v) + (21 / 20 * (g * (a + s) + c + d + t + y) + p) := by grind
section
variable {ι : Type} {B : ι → Binary Entry} {code at_} {φ : OneOracle.Form} {m l ν : Nat} {W : Num → Com} {z : Size} (a : ∀ d, (W d).Fit) (b : Stays W m)
theorem ownA_is {x R} (h : Under φ x R m z l ν) : x ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 *
    (advMLWE R.dist + φ.term (z.q + 2 ^ 34 * (z.n + 1)) R.solve)) + advOpenAt z.k z.r R.kem) + ownA z (z.g / m) l ν := by
  have k := h.1
  rwa [sortedA] at k
theorem lineA_is {x R} (h : Line φ x R m z l) : let few := z.q + 2 ^ 34 * (z.n + 1)
    few + l / 136 ≤ 2 ^ 250 → z.u ≤ z.n → z.k + z.r ≤ z.n → z.k * z.r ≤ 2 ^ 24 → x ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 *
      (advMLWE R.dist + φ.term few R.solve)) + advOpenAt z.k z.r R.kem) + ((z.g / m : Nat) / 2 ^ 194 + (few + l / 136 : Nat) * lineA z.k (z.g / m)) := h
include a b
theorem own_is {red A} (h : Secure B code at_ φ red) (c : Keeps B code (fun f _ => f) A z l) : let R := red m W A z l
    fixed B code at_ W A ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + φ.term (z.q + 2 ^ 33 * (z.n + 1)) R.solve)) +
      advKemAt z.k z.r R.kem) + own z (z.g / m) l := by
  have k := (h m W A z l a b c).1
  rwa [sorted] at k
theorem line_is {red A} (h : Priced B code at_ φ red) (c : Keeps B code (fun f _ => f) A z l) :
    let few := z.q + 2 ^ 33 * (z.n + 1); let R := red m W A z l
    few + l / 136 ≤ 2 ^ 250 → z.k + z.r ≤ z.n → z.k * z.r ≤ 2 ^ 24 → fixed B code at_ W A ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 *
      (advMLWE R.dist + φ.term few R.solve)) + advKemAt z.k z.r R.kem) + ((z.g / m : Nat) / 2 ^ 194 + (few + l / 136 : Nat) * line z.k (z.g / m)) := h m W A z l a b c
end
/-- 2^-(e+1) < x ≤ 2^-e. -/
abbrev Between (x : Rat) (e : Nat) : Prop := 1 / 2 ^ (e + 1) < x ∧ x ≤ 1 / 2 ^ e
/-- q = 2^a, n = u = 2^b, k = r = g = 2^10. -/
def size (a b : Nat) : Size := ⟨2 ^ a, 2 ^ b, 2 ^ 10, 2 ^ 10, 2 ^ 10, 2 ^ b⟩
theorem table : ∀ x ∈ [(64, 30, 181, 180), (64, 40, 172, 171), (64, 59, 153, 152), (128, 30, 117, 117), (128, 40, 117, 117), (128, 59, 117, 117),
    (192, 30, 53, 53), (192, 40, 53, 53), (192, 59, 53, 53), (240, 30, 5, 5), (240, 40, 5, 5), (240, 59, 5, 5)],
    Between (own (size x.1 x.2.1) (2 ^ 10) 0) x.2.2.1 ∧ Between (ownA (size x.1 x.2.1) (2 ^ 10) 0 (2 ^ 127)) x.2.2.2 := by decide +kernel
/-- In tenths of bits. -/
theorem lines : ∀ x ∈ [(5, 1, 2515, 2504), (5, 5, 2515, 2504), (25, 1, 2505, 2499), (25, 25, 2504, 2498), (128, 1, 2487, 2485), (128, 128, 2486, 2484)],
    Between (line x.1 x.2.1 ^ 10) x.2.2.1 ∧ Between (lineA x.1 x.2.1 ^ 10) x.2.2.2 := by decide +kernel
theorem reach : term (2 ^ 253) < 1 ∧ 1 ≤ term (2 ^ 254) ∧
    ∀ x ∈ [(5, 253), (25, 251), (128, 248), (1024, 245)], 21 / 20 * meet x.1 (2 ^ x.2) < 1 ∧ 1 ≤ 21 / 20 * meet x.1 (2 ^ (x.2 + 1)) := by decide +kernel
end Threshold.Moulin.Perm.Control
