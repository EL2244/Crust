import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.EncodeInj
/-! The kind byte of the tag that starts a string, and the lengths of ciphertext encodings. -/
namespace Sylvanite
open Params Hash

/-- The kind byte of the tag that starts a string. -/
def kindOf (b : List Byte) : ℕ := (wordAt b 0).toNat / 2 ^ 32 % 256

theorem kindOf_eq {b : List Byte} {id k i : ℕ} (h1 : id < 256) (h2 : k < 256) (h3 : i < 2 ^ 32)
    (h : wordAt b 0 = tg id k i) : kindOf b = k := by
  rw [kindOf, h, toNat_tg h1 h2 h3]; omega

namespace Params
variable {P : Params}

/-- Words in a ciphertext. -/
def ctWords (P : Params) : ℕ :=
  packedWords P.du (P.G * (P.n * P.N)) + packedWords P.dv (P.G * (P.m * P.N))

theorem Ct.length_words (c : P.Ct) : c.words.length = P.ctWords := by
  simp [Ct.words, ctWords, length_packW, length_flat3]

theorem Ct.length_enc (c : P.Ct) : c.enc.length = 8 * P.ctWords := by
  simp [Ct.enc, Ct.length_words]

end Params

end Sylvanite
