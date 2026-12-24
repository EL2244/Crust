import NistP.Small.Aeneas.Extra.Contract
/-! # Curve::extend (statement) -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable {C : Curve} (K : Kit C) {L : Usize}

/-- extend refuses too few words, and else makes the Extra. -/
def Extends (c : curve.Curve L) : Prop := ∀ words w, curve.public.Curve.extend c words w ⦃ y => match y.1 with
  | .Ok e => 8200 ≤ words.length ∧ e.of = c ∧ Extended K e
  | .Err _ => words.length < 8200 ⦄

end NistP.Small.Aeneas
