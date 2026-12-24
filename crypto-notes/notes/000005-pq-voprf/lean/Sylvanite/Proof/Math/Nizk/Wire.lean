import Sylvanite.Spec.Lemmas.Math.Nizk.Wire
import Sylvanite.Proof.Math.Nizk.WireOracle
import Sylvanite.Proof.Math.Pack
/-!
For a codec that is `Ok`, the proof encoding is canonical: a decoded proof re-encodes to the given words, a proof with
fewer than `2 ^ 64` words is well formed, and on such words the verifier accepts exactly the words of accepted proofs.
-/
namespace Sylvanite.Nizk
open Hash

variable {q bits : ℕ}

variable [Fact q.Prime] {zb₀ zb₁ J₀ J₁ : ℕ}

namespace Codec
variable {St Msg Leaf Part : Type}

variable {c : Codec St Msg Leaf Part} {l : ℕ}

theorem Ok.words_of_dec (h : c.Ok l) {ws π} (e : c.decProof ws = some π) : c.words π = ws := by
  obtain ⟨w, rfl⟩ := (h.decProof _ _).1 e; exact h.words_eq w

theorem Ok.wf_of_short (h : c.Ok l) {π} (hl : (c.words π).length < 2 ^ 64) : c.Wf l π := by
  unfold words at hl
  split_ifs at hl with e
  · exact ((h.decProof _ _).1 e).1
  · rw [List.length_replicate] at hl; omega

/-- The verifier on words accepts exactly the words of accepted proofs. -/
theorem Ok.verify_iff (h : c.Ok l) {Wit Coins : Type} {B : ℕ}
    (P : Iop St Wit Coins Msg Part Leaf (Raw B)) (O : List Byte → Block) (st : St)
    {ws : List Word} (hl : ws.length < 2 ^ 64) : c.verify P O st ws = true ↔
      ∃ π, ws = c.words π ∧ P.verify (m := Id) (c.oracle B O) st π = true := by
  unfold Codec.verify
  constructor
  · intro e
    split at e
    · cases e
    · rename_i π hπ; exact ⟨π, (h.words_of_dec hπ).symm, e⟩
  · rintro ⟨π, rfl, e⟩
    have w := h.wf_of_short hl
    rw [h.words_eq w, (h.decProof _ _).2 ⟨w, rfl⟩]; exact e

end Codec

end Sylvanite.Nizk
