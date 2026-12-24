import Common.Basic
import Common.MLDSA
import Replay.KemCore
import MoulinMajority.Model.Bytes.Wire
/-! # ML-KEM-1024 as the scheme of a kit

Keys and ciphertexts are read to their length in FIPS 203, so that the lengths hold with no proof on the encoders. -/
namespace Replay
open Replay.Sha3 Common

theorem consAll_length (b : ByteArray) : ∀ k l, (consAll b k l).length = k + l.length
  | 0, l => by simp [consAll]
  | k + 1, l => by rw [consAll, consAll_length b k]; simp; omega

def coinsOf (b : ByteArray) : MoulinMajority.Coins := fun i => fin8 (b.get! i.val)
def kemGen (seed : Dig) : Bytes × Bytes :=
  let y := Kem.keyGen (ofBytes (List.ofFn seed)); (consAll y.1 1568 [], toBytes y.2)
def kemEnc (key : Bytes) (m : MoulinMajority.Coins) : Bytes × MoulinMajority.Coins :=
  let y := Kem.encaps (ofBytes key) (ofBytes (List.ofFn m)); (consAll y.1 1568 [], coinsOf y.2)
/-- The secret as bytes, which a caller forms once and then reads. -/
def kemDecBytes (secret ct : Bytes) : ByteArray := Kem.decaps (ofBytes secret) (ofBytes ct)
def kemValid (key : Bytes) : Bool := Kem.validKey (ofBytes key) && Kem.filled (ofBytes key)

def mlkem : MoulinMajority.Kem where
  gen := kemGen
  enc := kemEnc
  dec secret ct := coinsOf (kemDecBytes secret ct)
  key b := kemValid b = true
  ct c := c.length = 1568

theorem mlkem_enc_length (y m) : (mlkem.enc y m).1.length = 1568 := by
  simp only [mlkem, kemEnc, consAll_length, List.length_nil]
theorem mlkem_gen_length (s) : (mlkem.gen s).1.length = 1568 := by
  simp only [mlkem, kemGen, consAll_length, List.length_nil]
theorem mlkem_ct (c) : mlkem.ct c ↔ c.length = 1568 := Iff.rfl
theorem mlkem_key (b) : mlkem.key b ↔ kemValid b = true := Iff.rfl
end Replay
