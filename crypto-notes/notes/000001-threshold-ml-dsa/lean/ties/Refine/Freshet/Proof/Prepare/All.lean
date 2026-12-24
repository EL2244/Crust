import Refine.Freshet.Proof.Prepare.Dealings
import Refine.Freshet.Proof.Prepare.Decisions
import Refine.Freshet.Proof.Prepare.Vouch
import Refine.Freshet.Proof.Prepare.Checks
import Refine.Freshet.Proof.Prepare.Began
import Refine.Freshet.Proof.Prepare.Judges
import Refine.Freshet.Proof.Prepare.Tabulates
/-! # Eight claims on the preparation, joined -/
namespace Refine.Freshet.Prepare
open Spec

theorem prepares (O : Oracles) (g : Group) : Groups O ∧ Sizes g ∧ Dealings O g ∧ Decisions O g ∧ (∀ [Lock], Vouches O g) ∧
    Checks O g ∧ Judges O g ∧ Tabulates O g :=
  ⟨groups O, sizes g, dealings O g, decisions O g, vouches O g, checks O g, judges O g, tabulates O g⟩

end Refine.Freshet.Prepare
