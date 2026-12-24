import Graupel.Adaptive.Keygen.Bytes.Statement
import Graupel.Keygen.Links.Witness.Bytes
/-! # The specified digest as a writing, under adaptive corruption

In this model round 23 begins on the replies to rounds 1 to 21, with no link for the empty reply to round 22. The writing gives the reply to
round 23 both links. So the digests are the specified ones up to round 22 and from round 24 on, and the pad of round 23 reads the digest
under the last echo, one link before the specified one. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Bytes
open Common
open Graupel.Keygen.Links (Part)
open Graupel.Keygen.Links.Bytes (Writing)
open Graupel.Keygen.Links.Bytes.Specified
open Rounds (Joint)

/-- **The specified digest meets the premise on bytes, except under the pad of round 23**, in all sessions of the committee whose hash is the number no. -/
def Meets : Prop := ∀ N (J₀ : Joint N) (f : Format (Net.Base N)) H, N ≤ 128 → ∀ no < 2 ^ 512,
  ∃ (J : Joint N) (W : Writing J.late.Name (J.late.Past ⊕ Part) Common.Bytes),
    J = { J₀ with hash := J.hash } ∧ W.Takes J.late.hash (H ∘ string) ∧ ∀ ns, Fit ns → Reads f True W J.late.hash H ns no ns
theorem meets : Meets := fun N J₀ f H few no small =>
  ⟨{ J₀ with hash := Keygen.Links.Bytes.Specified.hash f True (S := Rounds.Nonces N) (fun _ => no) id H },
    writing f True (S := Rounds.Nonces N) (fun _ => no) id (fun _ => True) few fun _ _ _ _ _ e => e, rfl, takes f True _ _ _ few _ H,
    fun ns fit => reads f True _ _ _ few _ H ns trivial small fit⟩
end Graupel.Adaptive.Keygen.Bytes
