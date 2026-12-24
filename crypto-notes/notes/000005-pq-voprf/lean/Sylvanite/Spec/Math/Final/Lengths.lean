import Sylvanite.Spec.Lemmas.Math.Final.Lengths
/-!
Word counts of key bodies and of the messages, parts and leaves of the proofs, and `Small`, the size conditions that
keep messages and hashed strings short.
-/
namespace Sylvanite
open Params Hash

namespace Consts
open Nizk Final Suite Seeding
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

/-- Words in a key body. -/
def nBody : ℕ := num(digestWords) + packedWords C.qb (P.n * (P.m * P.N)) +
  packedWords C.qb (P.n * ((P.e + 1) * P.m * P.N)) + packedWords C.qb (P.m * ((P.e + 1) * P.m * P.N))

def clMsg : ℕ := packedWords c.bits (c.η * (c.k + c.l + 1)) + (packedWords c.zb₀ c.J₀ +
  packedWords c.zb₁ c.J₁) + packedWords c.bits (c.e + c.e) + packedWords c.bits (c.e * (c.k + c.l + 1))
def clParts : ℕ := packedWords c.bits (c.l * (c.nr + c.e))
def clLeaf : ℕ := packedWords c.bits (c.nr + c.e + c.e + c.η)
def pkMsg : ℕ := packedWords k.bits (k.η * (k.k + k.l + 1)) + (packedWords k.zb k.J +
  packedWords 0 0) + packedWords k.bits (k.ρ * (k.dq + 1))
def pkParts : ℕ := packedWords k.bits (k.l * (k.nr + k.ρ * k.nb))
def pkLeaf : ℕ := packedWords k.bits (k.nr + k.ρ * k.nb + k.ρ + k.η)

omit [Fintype K] in
/-- The sizes that keep every message below 2^20 bytes and every hashed string below 2^22. -/
structure Small : Prop where
  cl : num(digestWords + 1) + (c.μ + 3) * clMsg c + clParts c + num(digestWords) * (c.l * c.logN) ≤ 2 ^ 16
  pk : num(digestWords + 1) + 3 * pkMsg k + pkParts k + num(digestWords) * (k.l * k.logD) ≤ 2 ^ 16
  leaf : clLeaf c ≤ 2 ^ 16 ∧ pkLeaf k ≤ 2 ^ 16
  body : C.nBody + (num(digestWords + 1) + 3 * pkMsg k + pkParts k + num(digestWords) * (k.l * k.logD)) < 2 ^ 17 - 1
  ct : P.ctWords < 2 ^ 15
  main : P.nMain ≤ 40
  grp : P.nGrp ≤ 2 ^ 10

end Consts

end Sylvanite
