import Sylvanite.Gen.Tokens.Mac
import Sylvanite.Proof.Impl.Tokens.Bytes
import Sylvanite.Spec.Code.Hashing
/-! mac.rs, over any hash function: `mac` computes `macWith` and `check` compares the tag with it. -/
open Aeneas Aeneas.Std sylvanite_tokens

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Fips202
variable {𝒪 : List Byte → Block} [Hashing 𝒪]

@[step] theorem mac_spec (key : Array U8 32#usize) (m : Slice U8) :
    mac.mac key m ⦃ r => bytesV r.val = macWith 𝒪 (bytesV key.val) (bytesV m.val) ⦄ := by
  unfold mac.mac
  step with Hashing.new_spec as ⟨h, hh⟩
  step with Hashing.absorb_word_spec _ _ _ hh as ⟨h1, hh1⟩
  step as ⟨s, hs⟩
  step with Hashing.absorb_spec _ _ _ hh1 as ⟨h2, hh2⟩
  step with Hashing.absorb_spec _ _ _ hh2 as ⟨h3, hh3⟩
  step with Hashing.finish_spec _ _ hh3 as ⟨r, hr⟩
  step as ⟨o, back, ho, hb⟩
  have l : o.length = num(digestBytes) := by simp [Slice.length, ho]
  step with Hashing.squeeze_spec _ _ _ o hr (by omega) as ⟨r1, o1, _, ho1⟩
  rw [l, hs, Array.val_to_slice] at ho1
  have ho1 : bytesV o1.val = macWith 𝒪 (bytesV key.val) (bytesV m.val) := ho1
  have : o1.val.length = num(digestBytes) := by rw [← bytesV_len, ho1, length_macWith]
  rw [hb, Array.from_slice_val _ _ this, ho1]

@[step] theorem check_spec (key : Array U8 32#usize) (m tag : Slice U8) :
    mac.check key m tag ⦃ r => r = decide (macWith 𝒪 (bytesV key.val) (bytesV m.val) = bytesV tag.val) ⦄ := by
  unfold mac.check
  step as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  simp [hr, hs, ha]

end Sylvanite.Impl.Tok
