import Graupel.Adaptive.Keygen.Messages
import Graupel.Adaptive.Keygen.Proof.Rounds.Costs
import Graupel.Adaptive.Keygen.Proof.Rounds.Couples
import Graupel.Adaptive.Keygen.Proof.Rounds.Figures
import Graupel.Adaptive.Keygen.Proof.Rounds.Hides
import Graupel.Adaptive.Keygen.Proof.Rounds.Join
import Graupel.Adaptive.Keygen.Proof.Rounds.Lays
/-! # Graupel with no dealer under adaptive corruption, all rounds on real messages: the theorems -/
namespace Graupel.Adaptive.Keygen.AllRounds
open Rounds
theorem split : Rounds.Splits := splits_of Rounds.lays Rounds.hides couples
theorem costs : Rounds.Costs := costs_of Messages.costs
theorem unforgeable : Holds Net.plain :=
  holds_of split Messages.one_cell Messages.costs fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ u _ => Wire.within u
theorem from_standard : Rounds.FromStandard :=
  Rounds.fromStandard_of split Messages.one_cell Messages.costs fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ u _ => Wire.within u
theorem figures : Rounds.Figures := Rounds.figures
end Graupel.Adaptive.Keygen.AllRounds
