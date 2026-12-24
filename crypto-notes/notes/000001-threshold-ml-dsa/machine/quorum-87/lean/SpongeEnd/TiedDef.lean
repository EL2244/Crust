import SpongeEnd.Kem
import Sponge.FiveDef
import Moulin.Enc
/-! ML-KEM over an oracle against ML-KEM, and the hash functions of the verifier. -/
namespace Threshold.Moulin.Perm
open Sponge
open Lang (Oracle)

/-- Over Keccak-f, keyGen, encaps (on keys that are not too long) and decaps are those of Kem/Fips203. -/
def KemTied : Prop := ∀ seed ek m dk c, let O := Five.sponge keccakF
  Kem.Ora.keyGen O seed = Kem.keyGen seed ∧ (ek.length ≤ 1568 → Kem.Ora.encaps O ek m = Kem.encaps ek m) ∧ Kem.Ora.decaps O dk c = Kem.decaps dk c
/-- On strings of bytes of the standard lengths they read points of the tables only. -/
def KemInside : Prop := ∀ O O' : Oracle, (∀ p ∈ points, O p = O' p) → ∀ seed ek m dk c,
  (Octs 64 seed → Kem.Ora.keyGen O seed = Kem.Ora.keyGen O' seed) ∧ (Octs 1568 ek → Octs 32 m → Kem.Ora.encaps O ek m = Kem.Ora.encaps O' ek m) ∧
    (Octs 3168 dk → Octs 1568 c → Kem.Ora.decaps O dk c = Kem.Ora.decaps O' dk c)
/-- Over each oracle, decapsulation returns the key if decryption returns the message. -/
def KemBack : Prop := ∀ O seed m, let k := Kem.Ora.keyGen O seed; let x := Kem.Ora.encaps O k.1 m
  Kem.decrypt k.2 x.2 = m → Kem.Ora.decaps O k.2 x.2 = x.1
/-- The hash functions of the verifier: Keccak over Keccak-f, and three of the five functions over each π. -/
def Hashes : Prop := sponge keccakF = keccakOracle ∧
  ∀ π d x j, ¬ (d = .shake128 ∧ 168 ≤ x.length) → Five.sponge π (d, x, j) = sponge π (d, x, j)
end Threshold.Moulin.Perm
