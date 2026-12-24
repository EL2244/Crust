import SpongeEnd.Clock
/-! The three bounds, with the terms other than the advantages and the form as one term in the work V. -/
namespace Threshold.Moulin.Perm
open Skel Processor
open E2E (advMLWE)

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (at_ : ι → Nat) (φ : OneOracle.Form)
/-- Secure, SecureA and SecureT for at most 2^24 ciphertexts. -/
def Priced (red : Nat → (Num → Com) → AdvP (CmdOn ι) Ans → Size → Nat → Red KemAt) : Prop :=
  ∀ m W A z l, (∀ d, (W d).Fit) → Stays W m → Keeps B code (fun f _ => f) A z l →
    let few := z.q + 2 ^ 33 * (z.n + 1); let V : Nat := few + l / 136; let R := red m W A z l
    V ≤ 2 ^ 250 → z.k + z.r ≤ z.n → z.k * z.r ≤ 2 ^ 24 →
    fixed B code at_ W A ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + φ.term few R.solve)) + advKemAt z.k z.r R.kem) +
      ((z.g / m : Nat) / 2 ^ 194 + V * (1 / 2 ^ 252 + (z.g / m : Nat) / 2 ^ 259 + 17 * z.k / 2 ^ 260))
def Line (x : Rat) (R : Red OpenAt) (m : Nat) (z : Size) (l : Nat) : Prop :=
  let few := z.q + 2 ^ 34 * (z.n + 1); let V : Nat := few + l / 136
  V ≤ 2 ^ 250 → z.u ≤ z.n → z.k + z.r ≤ z.n → z.k * z.r ≤ 2 ^ 24 →
  x ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + φ.term few R.solve)) + advOpenAt z.k z.r R.kem) +
    ((z.g / m : Nat) / 2 ^ 194 + V * (5 / 2 ^ 253 + (z.g / m : Nat) / 2 ^ 259 + 17 * z.k / 2 ^ 260))
def PricedA (red : Nat → (Num → Com) → AdvP (Adaptive (CmdOn ι)) (Ans ⊕ Loot Lang.Store) → Size → Nat → Red OpenAt) : Prop :=
  ∀ m W A z l, (∀ d, (W d).Fit) → Stays W m → Keeps B code Adaptive.cost A z l → Line φ (falling B code at_ W A) (red m W A z l) m z l
def PricedT (red : Nat → (Num → Com) → Clock → AdvP (Adaptive (TimedOn ι)) (Ans ⊕ Loot Lang.Store) → Size → Nat → Red OpenAt) : Prop :=
  ∀ m W C A z l, (∀ d, (W d).Fit) → Stays W m → 0 < C.per → Keeps B code (fun f => Adaptive.cost (untimed f)) A z l →
    Line φ (ticking B code at_ W C A) (red m W C A z l) m z l
end Threshold.Moulin.Perm
