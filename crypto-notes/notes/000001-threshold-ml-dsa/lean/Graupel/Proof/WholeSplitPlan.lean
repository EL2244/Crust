import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Graupel.Statement.Reductions.Numbering
import Graupel.Statement.Reductions.PadPlaces
import Graupel.Statement.Reductions.PairKeys
open Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Whole
open Classical Finset Function Common Graupel.Proof.Up
open Graupel (Key)
open Common (Game Layer Nothing Sends)
open Graupel.Proof.Sign (Engine Caps)
variable {E : Engine} (C : Caps)

abbrev Place := Wide.Spot × Graupel.Party × Graupel.Party

abbrev Keyed' := (Made × Prop × Dig × Graupel.Party × Graupel.Party) ⊕ Offsets.Cell 128
def under (c : Offsets.Cell 128) : Keyed' :=
  if h : ∃ y : Made × Dig, number (some y.1, y.2) = c.key then .inl (h.choose.1, c.point, h.choose.2, c.j, c.i) else .inr c
abbrev Lots (C : Caps) (E : Engine) := Handle (seals C E) → Commit.Kept
abbrev Beside (C : Caps) (E : Engine) := Ora (seals C E) ⊕ Place
abbrev Beside.Ans : Beside C E → Type := Two (Ora.Ans _) fun _ => Pads

end Graupel.Proof.Whole
