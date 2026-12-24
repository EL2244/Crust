import Fips.Set
import OnLists.Base
import Lang.Base
/-! ML-KEM over the parts of FIPS 203 in note 000014, with the random inputs as arguments. The hash functions are parameters, and
SampleNTT reads 840 bytes of its stream (Appendix B asks for at least that). -/
namespace Threshold.Kem
open Standards Standards.Fips203 OnLists
universe u

/-- SHA3-256, SHA3-512, and the first n bytes of SHAKE128 and SHAKE256. -/
structure Hashes (m : Type → Type u) where
  (H G : Bytes → m Bytes)
  (shake128 shake256 : Bytes → Nat → m Bytes)

namespace On
variable {m : Type → Type u} [Monad m] (h : Hashes m) [ParameterSet]

/-- Algorithm 7, steps 5 to 7, along a string. -/
def candidates : Bytes → List Nat
  | c₀ :: c₁ :: c₂ :: s => (c₀ + 256 * (c₁ % 16)) :: (c₁ / 16 + 16 * c₂) :: candidates s
  | _ => []
/-- Algorithm 7: the candidates below q, in order; places that are not filled are 0. -/
def sampleNTT (seed : Bytes) : m Tq := do
  let s ← h.shake128 seed 840
  pure (.ofFn fun j => ((candidates s).filter (· < q)).getD j 0 mod q)
def matrix (ρ : Bytes) : m (Vector (Vector Tq k) k) := do
  let l ← (List.range (k * k)).mapM fun n => sampleNTT h (ρ ++ [n % k, n / k])
  pure (.ofFn fun i => .ofFn fun j => l.getD (k * i + j) 0)
/-- Algorithm 8 on PRF(s, N), and on k values of N from N₀ on. -/
def noise (η : Nat) (s : Bytes) (N : Nat) : m Rq := do
  let y ← h.shake256 (s ++ [N]) (64 * η)
  pure (SamplePolyCBD η (fit _ y))
def noises (η : Nat) (s : Bytes) (N₀ : Nat) : m (Vector Rq k) := do
  let l ← (List.range' N₀ k).mapM (noise h η s)
  pure (.ofFn fun i => l.getD i 0)

/-- Algorithm 16 with Algorithm 13, on d ‖ z: the keys ek and dk. -/
def keyGen (seed : Bytes) : m (Bytes × Bytes) := do
  let g ← h.G (seed.take 32 ++ [k])
  let Â ← matrix h (g.take 32)
  let s ← noises h η₁ (g.drop 32) 0
  let e ← noises h η₁ (g.drop 32) k
  let ek := nats (ByteEncode.vec 12 (mulVec Â (s.map NTT) + e.map NTT)).toList ++ g.take 32
  let t ← h.H ek
  pure (ek, nats (ByteEncode.vec 12 (s.map NTT)).toList ++ ek ++ t ++ seed.drop 32)
/-- Algorithm 14. -/
def encrypt (ek μ r : Bytes) : m Bytes := do
  let Â ← matrix h (ek.drop (384 * k))
  let y ← noises h η₁ r 0
  let e₁ ← noises h η₂ r k
  let e₂ ← noise h η₂ r (2 * k)
  let u := (transposeMulVec Â (y.map NTT)).map NTTinv + e₁
  let v := NTTinv (dot (ByteDecode.vec 12 (fit _ ek)) (y.map NTT)) + e₂ + (ByteDecode 1 (fit _ μ)).map (Decompress 1)
  pure (nats (ByteEncode.vec du (u.map (·.map (Compress du)))).toList ++ nats (ByteEncode dv (v.map (Compress dv))).toList)
def decrypt (dk c : Bytes) : Bytes := nats (K_PKE.Decrypt (fit _ dk) (fit _ c)).toList
/-- Algorithm 17: the key K and the ciphertext c. -/
def encaps (ek μ : Bytes) : m (Bytes × Bytes) := do
  let t ← h.H ek
  let g ← h.G (μ ++ t)
  let c ← encrypt h ek μ (g.drop 32)
  pure (g.take 32, c)
/-- Algorithm 18. -/
def decaps (dk c : Bytes) : m Bytes := do
  let μ := decrypt dk c
  let g ← h.G (μ ++ (dk.drop (768 * k + 32)).take 32)
  let K ← h.shake256 (dk.drop (768 * k + 64) ++ c) 32
  let c' ← encrypt h ((dk.drop (384 * k)).take (384 * k + 32)) μ (g.drop 32)
  pure (if c' = c then g.take 32 else K)
end On

/-- The functions of FIPS 202, or others in their place. -/
def sha3 [Fips202.Functions] : Hashes Id where
  H x := nats (SHA3_256 (bytes x)).toList
  G x := nats (SHA3_512 (bytes x)).toList
  shake128 x n := nats (SHAKE128 (bytes x) (8 * n) (ℓ := n)).toList
  shake256 x n := nats (SHAKE256 (bytes x) (8 * n) (ℓ := n)).toList

attribute [local instance] kem
def keyGen : Bytes → Bytes × Bytes := On.keyGen sha3
def encaps : Bytes → Bytes → Bytes × Bytes := On.encaps sha3
def decaps : Bytes → Bytes → Bytes := On.decaps sha3
def decrypt : Bytes → Bytes → Bytes := On.decrypt
def checkKey (ek : Bytes) : Bool := (EncapsulationKeyCheck (bytes ek)).isSome
end Threshold.Kem
