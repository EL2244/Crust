import OnLists.Dsa
/-! Parts of FIPS 204 that key generation and signing call, by the definitions of note 000014, on lists and arrays of numbers. -/
namespace MlDsa.Fips
open Standards Standards.Fips204
export OnLists (poly)

open OnLists (nats fit rows)

/-- IntegerToBytes (Algorithm 11). -/
@[irreducible] def counter (x n : Nat) : List Nat := nats (IntegerToBytes x n)
/-- BitPack and BitUnpack (Algorithms 17 and 19) with the bit length c in the place of the lower bound 2^c - 1 - b. Arguments outside
their ranges are first reduced into them, and value i is read from row i / 256 of the string. -/
@[irreducible] def bitPack (c : Nat) (b : Int) (w : Nat → Int) : List Nat :=
  let u := (b % 2 ^ c).toNat
  (nats (BitPack (.ofFn fun i => u - ((b - w i).toNat % 2 ^ c : Nat)) (2 ^ c - 1 - u) u fun i => by
    have := Nat.mod_lt (b - w i).toNat (Nat.two_pow_pos c)
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]; omega)).take (32 * c)
@[irreducible] def bitUnpack (c : Nat) (b : Int) (v : List Nat) (i : Nat) : Int :=
  let u := (b % 2 ^ c).toNat
  if c = 0 then b else b - u + (BitUnpack (2 ^ c - 1 - u) u (fit _ (v.drop (32 * c * (i / 256)))))[i % 256]
@[irreducible] def centred (r : Int) : Int := r mod± q
/-- Algorithm 15 along a string: the low half of each byte comes first. -/
def halves [ParameterSet] (s : List Nat) : List Int := (s.flatMap fun b => [b % 16, b / 16]).filterMap fun z =>
  if h : z < 16 then (CoeffFromHalfByte ⟨z, h⟩).map (·.val) else none

def ring (w : Array Int) : Rq := .ofFn fun j => w[j.val]! mod q
def array (f : Rq) : Array Int := f.toArray.map (·.val)
@[irreducible] def ntt (w : Array Int) : Array Int := array (NTT (ring w))
/-- NTT⁻¹(Â ∘ NTT(y)), and NTT⁻¹(ĉ ∘ v̂). -/
@[irreducible] def times [ParameterSet] (A : List (List Nat)) (y : List (Array Int)) : List (Array Int) :=
  let Â : Vector (Vector Tq ℓ) k := .ofFn fun r => .ofFn fun s => .ofFn fun j => A[ℓ * r + s]![j.val]! mod q
  ((MatrixVectorNTT Â (.ofFn fun s => ring (y.map ntt)[s.val]!)).map NTTinv).toList.map array
@[irreducible] def scale (c : Array Int) (v : List (Array Int)) : List (Array Int) := v.map fun a => array (NTTinv (MultiplyNTT (ring c) (ring a)))
variable [ParameterSet]
/-- Step 5 of Algorithm 34. -/
@[irreducible] def mask (v : List Nat) : Array Int := let w := BitUnpack (γ₁ - 1) γ₁ (fit _ v); poly (w[·]!)
/-- skEncode (Algorithm 24), with s₂ after s₁ in s. The empty string if a value is out of range. -/
@[irreducible] def skEncode (ρ K tr : List Nat) (s t₀ : Nat → Nat → Int) : List Nat :=
  if h : _ then nats (Fips204.skEncode (fit _ ρ) (fit _ K) (fit _ tr) (rows ℓ s) (rows k fun i => s (ℓ + i)) (rows k t₀) h) else []
/-- The transforms of s₁, s₂ and t₀ from skDecode (Algorithm 25). -/
@[irreducible] def secrets (sk : List Nat) : List (Array Int) × List (Array Int) × List (Array Int) :=
  let s := (skDecode (fit _ sk)).2.2.2
  let hat {m} (v : Vector R m) := v.toList.map fun w => ntt (poly (w[·]!))
  (hat s.1, hat s.2.1, hat s.2.2)
end MlDsa.Fips
