import Refine.RimeOpen.Proof.Face.Signer
import Refine.RimeOpen.Proof.Face.Open
import Refine.RimeOpen.Proof.Face.Close
import Refine.RimeOpen.Proof.Face.Spared
/-! # The face of the open form -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
theorem faces : Faces := by
  intro X φ ℓ hℓ κ O hX p d R K
  refine ⟨fun S x g a hx h => ?_, fun y g J hy hJ => ?_⟩
  · obtain ⟨h1, h2⟩ := K.holds _ _ _ hx
    exact signerFace hℓ hX (at_ok (K.shows _ _ (at_ok h1 rfl)).2.1 rfl) (at_ok h2 rfl) h
  have e : dig y.gid = g.gid := at_ok (K.shows _ _ hy).2.1 rfl
  obtain ⟨ht, hn, -, hf, -⟩ := at_ok (K.sizes _ _ hy) rfl
  obtain ⟨f, ef, rfl⟩ := spec_imp_exists hf
  have D : DeskFace O g J (IsFace O g J) y := ⟨face_new hℓ hX hJ e ht hn ef, face_sound hℓ hX hJ e, face_shows hℓ hX hJ e, face_forget hℓ hX hJ e,
    face_offer hℓ hX hJ e, face_begin hℓ hX hJ e, face_committed hℓ hX hJ e, face_reveal hℓ hX hJ e, face_pair hℓ hX hJ e, face_revealed hℓ hX hJ e,
    face_signed hℓ hX hJ e, face_foreign hℓ hX hJ e⟩
  exact ⟨_, D, fun _ _ _ h => faceSpares hℓ hJ D h⟩
end Rime.Tie.OpenTie.Face
