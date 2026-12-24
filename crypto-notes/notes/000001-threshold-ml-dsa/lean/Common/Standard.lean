import Common.Basic
import Common.Seal
import Mathlib.Logic.Equiv.Fin.Basic
import Standards.Fips204
/-! # FIPS 204 on the types of the games

The algorithms are those of note 000014 (`Standards.Fips204`). This file only changes types: strings of `Fin 256` for
strings of bytes, and flat vectors for vectors of polynomials. `Seal.wrap` is the identity.
`Common/Standard` proves the closed forms that proofs use. -/
namespace Common.Standard
open Standards.Fips204 (ParameterSet NTT NTTinv CoeffFromThreeBytes)
variable {S : Type} {n : ℕ}

def toBytes (M : Standards.Bytes) : Bytes := M.map BitVec.toFin
def ofBytes (M : Bytes) : Standards.Bytes := M.map BitVec.ofFin
/-- A flat vector as `n` polynomials: coefficient `j` of polynomial `i` stands at place `256 i + j`. -/
def polys (v : Fin (n * 256) → S) : Vector (Vector S 256) n := .ofFn fun i => .ofFn fun j => v (finProdFinEquiv (i, j))
/-- The inverse of `polys`. -/
def flat (v : Vector (Vector S 256) n) : Fin (n * 256) → S := fun c => v[c.divNat][c.modNat]

/-- NTT and its inverse (Algorithms 41 and 42). -/
def ntt (w : Fin 256 → Fq) : Fin 256 → Fq := Seal.wrap (NTT (.ofFn w)).get
def intt (w : Fin 256 → Fq) : Fin 256 → Fq := Seal.wrap (NTTinv (.ofFn w)).get
/-- The values that CoeffFromThreeBytes (Algorithm 14) accepts among 448 triples of bytes, in order. -/
def accepted (x : Fin 1344 → Fin 256) : List Fq := Seal.wrap <|
  (List.finRange 448).filterMap fun j : Fin 448 => CoeffFromThreeBytes
    (.ofFin (x ⟨3 * j, by omega⟩)) (.ofFin (x ⟨3 * j + 1, by omega⟩)) (.ofFin (x ⟨3 * j + 2, by omega⟩))

variable (P : ParameterSet)
/-- pkEncode (Algorithm 22). -/
def pkEncode (rho : Fin 32 → Fin 256) (t1 : Fin (P.k * 256) → Fin 1024) : Bytes := Seal.wrap <|
  toBytes (Standards.Fips204.pkEncode (.ofFn fun i => .ofFin (rho i)) (polys fun c => (t1 c).val) fun i j => by
    simp only [polys, Fin.getElem_fin, Vector.getElem_ofFn]
    exact ⟨by omega, Int.ofNat_le.2 (Nat.le_of_lt_succ (t1 _).isLt)⟩).toList
/-- w1Encode (Algorithm 28), at the parameter sets with 16 values of the high bits. -/
def w1Encode (w1 : Fin (P.k * 256) → ZMod 16) (h : P.γ₂ = (q - 1) / 32 := by rfl) : Bytes := Seal.wrap <|
  toBytes (Standards.Fips204.w1Encode (polys fun c => (w1 c).val) fun i j => by
    simp only [polys, Fin.getElem_fin, Vector.getElem_ofFn, h]
    exact ⟨by omega, Int.ofNat_le.2 (Nat.le_of_lt_succ (w1 _).val_lt)⟩).toList
/-- sigDecode (Algorithm 27). It gives none on a string of another length (section 3.6.2) or where the hint does not
decode. -/
def sigDecode (y : Bytes) : Option (Bytes × (Fin (P.ℓ * 256) → Fq) × (Fin (P.k * 256) → Bool)) := Seal.wrap <|
  if h : y.length = P.lam / 4 + P.ℓ * 32 * (1 + Standards.Fips204.bitlen (P.γ₁ - 1)) + P.ω + P.k then
    let σ := Standards.Fips204.sigDecode (Standards.first _ (ofBytes y) (by simp [ofBytes, h]))
    σ.2.2.map fun hint => (toBytes σ.1.toList, fun c => (flat σ.2.1 c : ℤ), flat hint)
  else none

end Common.Standard
