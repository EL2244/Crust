import Common.Seal
import Seed.Statement.Prob
import Standards.Fips203
/-! # Varve keys: a stock ML-KEM-1024 key drawn on shares

For a keyed view the committee holds 8,224 uniform shared values a and 44 values ω, and reveals each a² and nothing else
of a. A square has two roots, so the sign of a, read against the root in [1, 1664], is a uniform bit that nobody
knows. Four signs give a coefficient with FIPS 203's distribution (η = 2). The committee then reveals ω, which gives the
matrix seed ρ, and the public vector t = A s + e, and publishes s under a one-time pad from the view's seed polynomial.
The statements below are about these maps on ideal draws. -/
noncomputable section
namespace Seed.Keys
open Classical Finset
abbrev Zp := ZMod 3329
instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩
/-- A vector of four ring elements of F_p[X]/(X^256 + 1), and a 4 by 4 matrix of them. -/
abbrev Vec := Fin 4 → Fin 256 → Zp
abbrev Mat := Fin 4 → Fin 4 → Fin 256 → Zp
abbrev Rho := Fin (2 ^ 256)
/-- A s, with products taken modulo X^256 + 1. FIPS 203's NTT form is an isomorphic image of this ring. -/
def app (A : Mat) (s : Vec) : Vec := fun i k => ∑ j, ∑ e, (if e ≤ k then s j (k - e) else -s j (k - e)) * A i j e
/-- Each coefficient lies in [-r, r]. -/
def InRange (r : ℕ) (s : Vec) : Prop := ∀ i k, (s i k + r).val ≤ 2 * r
/-- The place of sign (or bit) e of coefficient k of element i of s (part 0) or e (part 1). -/
def slot (h : Fin 2) (i : Fin 4) (k : Fin 256) (e : Fin 4) : Fin 8192 := ⟨4 * (1024 * h + 256 * i + k) + e, by omega⟩
/-- The root of a square in [1, 1664]: the one r there with r * r = g, which is unique when g is a nonzero square. -/
def root (g : Zp) : Zp := epsilon fun r => 1 ≤ r.val ∧ r.val ≤ 1664 ∧ r * r = g
/-- Values with square 0 are skipped. A sign is a over the root of its square, and a coefficient is half the sum of
four signs in turn. With fewer than 8,192 nonzero values the view has no key. -/
def secret (a : Fin 8224 → Zp) : Option (Fin 2 → Vec) :=
  if h : 8192 ≤ #{u | a u * a u ≠ 0} then some fun t i k => 2⁻¹ * ∑ e,
    let x := a (orderEmbOfCardLe _ h (slot t i k e)); x / root (x * x) else none
/-- FIPS 203's SamplePolyCBD at η = 2 (Algorithm 8) on ideal bits, 1,024 for each element. -/
@[irreducible] def cbd (b : Fin 8192 → Bool) : Fin 2 → Vec := Seal.wrap <| fun t i k => open Standards.Fips203 in
  (SamplePolyCBD 2 (BitsToBytes (ℓ := 128) (.ofFn fun u => b ⟨1024 * (4 * t + i) + u, by omega⟩)))[k]
/-- ρ is the low 256 bits of the number whose digits in base 3,329 are the values ω. -/
def rho (ω : Fin 44 → Zp) : Rho := .ofNat _ (∑ i, (ω i).val * 3329 ^ (i : ℕ))
/-- Value g of pack(s) is the sum of 5^e (s_(5g + e) + 2), where places past the end add nothing. -/
def pack (s : Vec) : Fin 205 → Zp := fun g => ∑ e : Fin 5, 5 ^ (e : ℕ) *
  if h : 5 * g.val + e < 1024 then s ⟨(5 * g + e) / 256, by omega⟩ (.ofNat _ (5 * g + e)) + 2 else 0
/-- The secret whose coefficients plus 2 are the digits of u in base 5: the inverse of pack on the range. -/
def unpack (u : Fin 205 → Zp) : Vec := fun i k =>
  (((u ⟨(256 * i + k) / 5, by omega⟩).val / 5 ^ ((256 * i.val + k.val) % 5) % 5 : ℕ) : Zp) - 2
/-- The count of numbers below p^44 whose low 256 bits are r: one of two numbers, B and B + 1. -/
def fibre (r : Rho) : ℕ := 3329 ^ 44 / 2 ^ 256 + if r.val < 3329 ^ 44 % 2 ^ 256 then 1 else 0
/-- B (B + 1) values, with B = 3329^44 / 2^256, written as n + 1 so that Lean sees that there is one. -/
abbrev Pick := Fin (3329 ^ 44 / 2 ^ 256 * (3329 ^ 44 / 2 ^ 256) + 3329 ^ 44 / 2 ^ 256 - 1 + 1)
/-- For k uniform below B (B + 1), a uniform ω among those that give r. A reduction uses it to plant a seed. -/
def fit (r : Rho) (k : Pick) : Fin 44 → Zp := fun i => ((r.val + 2 ^ 256 * (k.val % fibre r)) / 3329 ^ (i : ℕ) : ℕ)

/-- Distribution: beside the squares, (s, e) has FIPS 203's distribution. -/
def Law : Prop := ∀ D : (Fin 8224 → Zp) → Option (Fin 2 → Vec) → Prop,
  share (fun a => D (fun u => a u * a u) (secret a)) =
    share fun z : (Fin 8224 → Zp) × (Fin 8192 → Bool) => D (fun u => z.1 u * z.1 u) ((secret z.1).map fun _ => cbd z.2)
/-- A view has no key with chance at most 0.9 times 2^-83, which is below 2^-83.1. -/
def KeyLikely : Prop := share (fun a => secret a = none) ≤ 0.9 / 2 ^ 83
/-- ρ is within 2^-261 of uniform, and fit plants a given ρ with the same distance. -/
def RhoClose : Prop := (∀ D : Rho → Prop, |share (fun ω => D (rho ω)) - share D| ≤ 1 / 2 ^ 261) ∧
  (∀ r k, rho (fit r k) = r) ∧ ∀ D, |share D - share fun z : Rho × Pick => D (fit z.1 z.2)| ≤ 1 / 2 ^ 261
/-- A true secret passes the reader's range test, and pack maps the range one to one onto the values up to 3,124 (up to
624 in the last place), which is the reader's test of a candidate. -/
def PackHolds : Prop := (∀ a, ∀ y ∈ secret a, ∀ t, InRange 2 (y t)) ∧
  Set.BijOn pack {s | InRange 2 s} {u | ∀ g, (u g).val ≤ if g = 204 then 624 else 3124}
/-- One key: for a uniform A a second pair in range fits a key with chance at most 5^2048 / 3329^504 < 2^-1141.9. -/
def OneKey : Prop := (∀ y : Fin 2 → Vec, (∀ t, InRange 2 (y t)) → share (fun A : Mat => ∃ y' ≠ y,
  (∀ t, InRange 2 (y' t)) ∧ app A (y' 0) + y' 1 = app A (y 0) + y 1) ≤ 5 ^ 2048 / 3329 ^ 504) ∧
  ((5 : ℝ) ^ 2048 / 3329 ^ 504) ^ 10 ≤ 1 / 2 ^ 11419
def Claim : Prop := Law ∧ KeyLikely ∧ RhoClose ∧ PackHolds ∧ OneKey
end Seed.Keys
