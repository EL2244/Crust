import Refine.GlazeSamples.Statement.Params
import Refine.GlazeSamples.Statement.Vector
import Refine.GlazeSamples.Statement.Bytes
import Refine.GlazeSamples.Statement.Tags
import Refine.GlazeSamples.Statement.Honest
import Refine.GlazeSamples.Statement.Inner
import Refine.GlazeSamples.Statement.Beside
import Refine.GlazeSamples.Statement.Load
import Refine.GlazeSamples.Statement.Shape
import Refine.GlazeSamples.Statement.Share
import Refine.GlazeSamples.Statement.Plan
import Refine.GlazeSamples.Statement.Leaves
import Refine.GlazeSamples.Statement.Tie
import Refine.GlazeSamples.Statement.SetupLattice
import Refine.GlazeSamples.Statement.SetupHeld
import Refine.GlazeSamples.Statement.SetupJoins
import Refine.GlazeSamples.Statement.Proved
import Refine.GlazeSamples.Statement.Pool
import Refine.GlazeLasting.Statement.Ring
/-! # The crate glaze-lasting-samples computes the text of sections 2 to 5 and 7 of specs/glaze-lasting-samples.md

Each layer has a text, readings of Rust's values and a class of laws, and stands on the texts below it. Files that the crate takes from glaze-lasting have
their claims in Refine.GlazeLasting. Coordinator and party of a set-up ask an engine that meets the law Box of Refine.MoulinUnaided, and the party a program that
follows a plan and a reference string that is ready if it passes the test. The hashes of the engine's channel, of tosses and of chains are outside calls with
no law, so constant functions meet all premises too. Rust/Std and Rust/MoulinCore/Models (streams and Secret) hold models by hand. Load::fresh is one value, so all loads bear one name. Zeroize and mem::take have models by hand.
All claims are on the default build, with debug assertions off. The translation reads an edited copy,
in which translate/shared.py makes the files that are taken by path modules of their own crates, but for setup/program, setup/share and the type of the scan, makes Member::of a free function, and reads the rest of member.rs, whose text it tests, as that of glaze-lasting.
They hold the code to a text on bytes. No game is claimed, nor fixed time, nor the wiping of stack and dropped values. error::Wiped is read as Box and error::WipedVec as Vec, so their code is not translated. -/
namespace Refine.GlazeSamples
open glaze_lasting_samples (Ext)
open Glaze (Words64)

def Computed : Prop := (∀ [Ext], Words64 → Wide.Laws) ∧ Wide.Returns ∧ Quintic.Laws ∧ Params.Claim
def Expanded : Prop := (∀ [Ext], Words64 → Vector.Laws) ∧ Vector.Shaped
def Committed : Prop := (∀ [Ext], Words64 → Packed.Laws) ∧ Packed.Undone ∧ Packed.Fitting
def Tagged : Prop := (∀ [Ext], Words64 → Tags.Laws modP onP IsP ∧ Tags.Laws modQ onQ GlazeLasting.IsZ ∧ Tags.Joins) ∧ Tags.Clears ∧ Tags.Rounds ∧ Tags.Passes
def Multiplied : Prop := ∀ [Ext], Words64 → Inner.Laws ∧ Inner.Columns ∧ Beside.Laws ∧ Bits
def Stored : Prop := (∀ [Ext], Words64 → Load.Laws ∧ Load.Kept GlazeLasting.Ring.text) ∧ Load.Meaning
def Shaped : Prop := Shape.Claim
def Shared : Prop := ∀ [Ext], Words64 → Share.Laws
def Staged : Prop := Plan.Claim
def Grown : Prop := ∀ [Ext], Words64 → Leaves.Laws
def Tied : Prop := ∀ [Ext], Words64 → Tie.Tossed ∧ Tie.Weights ∧ Tie.Ties ∧ Tie.Tests
def Argued : Prop := ∀ [Ext], Words64 → Score.Values ∧ Score.Signed ∧ Score.Weigh ∧ Prover.Sized ∧ Prover.Laws Prover.text
def Witnessed : Prop := Score.Witnessed ∧ Score.Bounded
def Accepted : Prop := ∀ [Ext], Prover.Complete
def Transferred : Prop := (∀ [Ext], Words64 → Transfers.Laws GlazeLasting.Trees.grown) ∧ Transfers.Honest
def Keyed : Prop := ∀ [Ext], Words64 → Keys.Laws (Keys.spelled GlazeLasting.Trees.grown)
def Arranged : Prop := ∀ [Ext], Setup.Requests ∧ Setup.Expands ∧ Setup.Desks
def Formed : Prop := ∀ [Ext], Words64 → Setup.Parties GlazeLasting.Trees.grown (Keys.spelled GlazeLasting.Trees.grown)
def Fitted : Prop := (Keys.Honest ∧ Keys.Passes ∧ Keys.Placed) ∧ Setup.Opens ∧ Setup.Loads
def Framed : Prop := Setup.Opening ∧ Setup.Replies ∧ Setup.Sends ∧ Setup.Closes
def Membered : Prop := ∀ [Ext], Pool.Members

end Refine.GlazeSamples
