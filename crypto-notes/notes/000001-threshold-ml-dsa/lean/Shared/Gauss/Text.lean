import Common.MLDSA
import Shared.Gauss.Lemmas.SampDefs
namespace Shared.Gauss
open Finset
open Common (q Fq Vec Mat Pair Bytes Sig scale centred size high useHint modpm)

/-- Strings of `n` bytes. -/
abbrev B (n : ℕ) := Fin n → Fin 256
/-- A digest of 64 bytes. -/
abbrev Dig := B 64
abbrev Seed := B 48
/-- A key or seed of 32 bytes. -/
abbrev Key := B 32
abbrev Block := B 136
def xor {n : ℕ} (a b : B n) : B n := fun i => ⟨(a i).val ^^^ (b i).val, Nat.xor_lt_two_pow (n := 8) (a i).2 (b i).2⟩

abbrev Wide := Vec 6 (Fin (2 ^ 23))
def Wide.xor (a b : Wide) : Wide := fun i => ⟨(a i).val ^^^ (b i).val, Nat.xor_lt_two_pow (a i).2 (b i).2⟩
def Wide.of (v : Vec 6 Fq) : Wide := fun i => .ofNat _ (v i).val
def Wide.read (x : Wide) : Option (Vec 6 Fq) := if ∀ i, (x i).val < q then some fun i => ((x i).val : ℕ) else none
abbrev Strings := Fin 320 → Block
def Strings.bit (X : Strings) (i p : ℕ) : Bool :=
  if h : i < 64 ∧ p < 5440 then (X ⟨5 * i + p / 8 / 136, by omega⟩ ⟨p / 8 % 136, by omega⟩).val.testBit (p % 8) else false
def samp (v1 v2 : ℕ × ℕ) (X : Strings) : Option Pair :=
  let r := Mldsa.Samp.sampleVec (Strings.bit X) (Mldsa.Samp.blk v1.1 v1.2) (Mldsa.Samp.blk v2.1 v2.2)
  if r.2 then none else some (fun k => r.1.getD k 0, fun k => r.1.getD (1280 + k) 0)

def scaled (E : Pair) : Pair := (E.1, fun i => 4 * E.2 i)
/-- A challenge polynomial, by its integer coefficients. -/
abbrev Chal := Fin 256 → ℤ
/-- The negacyclic product of two polynomials over the integers. -/
def times (a b : Fin 256 → ℤ) (k : Fin 256) : ℤ := ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * b e
/-- The conjugate `p(X⁻¹)` of a polynomial. -/
def conj (a : Fin 256 → ℤ) (m : Fin 256) : ℤ := if m = 0 then a 0 else -a (-m)

end Shared.Gauss
