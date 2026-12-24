import Refine.Freshet.Statement.Run
import Refine.Freshet.Statement.Progress
import Refine.Freshet.Statement.Prepare.Played
import Refine.Freshet.Statement.Prepare.Bridge
import Refine.Freshet.Statement.Prepare.Guards
import Refine.Freshet.Statement.Stored
/-!
# The crate freshet refines its specification, and its votes play the game of the views

Values, Votes and Gather give the views on bytes, and Prepare gives the preparation. Holds reads Rust values, Claims ties the
calls to the specification, and Prepare.Guards says what they refuse at their heads. Progress and Prepare.Bridge are claims on the specification alone. Game carries a forgery against the
code of the views to the game Freshet.Views. Live shows that the premises can be met, and Run that one whole view reaches a
signature. Prepare.Honest, Prepare.Ends and Prepare.Played show that an honest preparation passes, and that a view signs if it
is quiet. Prepare.Forms, Calls, Game, Relay and Bounds carry a forgery against the code from Hello on to the game
Freshet.Dealing, Prepare.Tight bounds that forgery in turn, Prepare.Stock puts FIPS 204 at the identity keys, and the module Whole proves
these claims. Prepare.Blame says whom an honest coordinator names or leaves out beside cheaters, Prepare.Unnamed that an honest party
stays unnamed, Prepare.Counts that its counts of rows and sums follow from 2f + 1 honest replies beside f corrupt parties, and Prepare.Caught what the tests show of a false
dealer. The module Blame proves these four files.
Prepare.Safety, Signer, Beside and Attempts say what a finalization excludes, and Whole proves them too.
Stored gives the public seal and load, and joins them to the inner load, which the games and the runs call. Prepare.Public plays the second game on them. Prepare.Linked bounds failed links in Prepare.Game, Prepare.Raw plays this game on bytes, and the modules Linked and Raw prove these claims.
-/
namespace Refine.Freshet

/-- The code of the views computes the specification, for all answers of the hashes and of the identity keys. -/
def Refines : Prop := Settings ∧ Constants ∧ ∀ O s, Lists O s ∧ Readers s ∧ Tables O s ∧ Cards O s ∧ Decoder s ∧ Steers O ∧
  ∀ [Lock], Labels O ∧ Writers ∧ Votes O ∧ Notarizations O s ∧ Gathers O s ∧ Assembles O s
/-- The code of the preparation computes the specification, for all answers of ML-KEM too. -/
def Prepares : Prop := open Prepare in ∀ O, Groups O ∧ ∀ g, Sizes g ∧ Dealings O g ∧ Decisions O g ∧ Checks O g ∧ Judges O g ∧
  Exposes O g ∧ Tabulates O g ∧ ∀ [Lock], Vouches O g
/-- Votes open their locks, pass their readers and give a finalization. -/
def Progress : Prop := Decodes ∧ ∀ [Lock] O, BallotsCast O ∧ SharesClear O ∧ Verifies O ∧ Finds O ∧ Bounded O ∧
  ∀ s, Opens O s ∧ OpensTrue O s ∧ NamesFalse O s ∧ Notarizes O s ∧ Paths O s
/-- The preparation shares, lays out and hands over its values in the forms of the model. -/
def Bridges : Prop := open Prepare in Draws ∧ Hides ∧ ∀ O, Shares O ∧ Passes O ∧ Layout O ∧ Agrees O ∧ RowsDecode O ∧
  ∀ [Lock], Rows O ∧ Records O ∧ Prepared O

end Refine.Freshet
