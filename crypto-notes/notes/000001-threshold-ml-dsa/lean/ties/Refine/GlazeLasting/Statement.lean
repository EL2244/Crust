import Refine.GlazeLasting.Statement.Rules
import Refine.GlazeLasting.Statement.Hub
import Refine.GlazeLasting.Statement.Model
import Refine.GlazeLasting.Statement.Modelled
import Refine.GlazeLasting.Statement.Adjoint
import Refine.GlazeLasting.Statement.Grown
import Refine.GlazeLasting.Statement.Bodies
import Refine.GlazeLasting.Statement.Complete
import Refine.GlazeLasting.Statement.Met
import Refine.GlazeLasting.Statement.Params
import Refine.GlazeLasting.Statement.Honest
import Refine.GlazeLasting.Statement.Joins
import Refine.GlazeLasting.Statement.SetupProgram
import Refine.GlazeLasting.Statement.SetupTransfers
import Refine.GlazeLasting.Statement.SetupParty
import Refine.GlazeLasting.Statement.SetupEngine
import Refine.GlazeLasting.Statement.History
import Refine.GlazeLasting.Statement.SetupLattice
import Refine.GlazeLasting.Statement.SetupShared
import Refine.GlazeLasting.Statement.SetupHonest
import Refine.GlazeLasting.Statement.SetupJoins
import Refine.GlazeLasting.Statement.SetupLoads
import Refine.GlazeLasting.Statement.SetupStart
/-! # The crate glaze-lasting computes the text of specs/glaze-lasting.md

Each layer of the crate has a text, readings of Rust's values and a class of laws. The claim of a layer takes the laws below it as premises.
But for Code.Zero, the joins in Fitted and Histories, the claims here take no such law: each layer stands on the texts below it. Pooled and Signed ask that five outside calls are their own translation.
The coordinator and the party of a set-up ask an engine that meets the law Box of Refine.MoulinUnaided, and the party a program that follows a plan
and a reference string that is ready if it passes the test.
All are on the default build, which has the late form alone, with debug assertions off.
The hashes of the engine's channel are outside calls with no law, so constant functions meet all premises too.
The translation reads an edited copy, in which translate/shared.py makes five files of glaze-joined public modules of that crate.
They hold the code to a text on bytes. No game is claimed, nor fixed time, nor the wiping of stack and dropped values. error::Wiped is read as Box and error::WipedVec as Vec, so their code is not translated. -/
noncomputable section
namespace Refine.GlazeLasting
open glaze_lasting (Ext)
open Glaze (Words64)

/-- The texts of session, Check and pool on the texts below them. -/
abbrev sessions [Ext] : Session.Fns := Session.text Ring.text Trees.text
abbrev checks : Check.Fns := Check.text Ring.text
abbrev pools [Ext] : Pool.Fns := Pool.spec Relation.spec sessions

def Field : Prop := Arith.Claim ∧ Params.Claim
def Streamed : Prop := ∀ [Ext], Words64 → Sponges.Laws ∧ Many.Laws ∧ Streams.Laws ∧ Streams.Wide ∧ Streams.Meaning
def Ringed : Prop := Words64 → Ring.Laws Ring.text ∧ Ring.Slots ∧ Ring.Drawn ∧ Code.Laws ∧ Code.Completes ∧ Ring.Adjoins ∧ Ring.Meaning ∧ Code.Zero ∧
  ∀ x : List ZQ, 256 ∣ x.length → Ring.backward (Ring.forward x) = x
def Planted : Prop := ∀ [Ext], Words64 → Trees.Laws ∧ Trees.Expands Trees.text ∧ Trees.Grows Trees.grown ∧ Trees.Honest
def Stored : Prop := ∀ [Ext], Words64 → Store.Laws ∧ Store.Kept Ring.text ∧ Store.Marks ∧ Store.Returns
def Projected : Prop := ∀ [Ext], Matrix.Laws ∧ Matrix.Drawn ∧ Matrix.Bounds ∧ Matrix.Tabled
def Coined : Prop := ∀ [Ext], Words64 → Layout.Laws ∧ Program.Laws ∧ Lanes.Laws ∧ Coin.Apart
def Argued : Prop := Words64 → Relation.Laws Relation.spec ∧ Relation.Placed ∧ Strings.Laws
def Checked : Prop := ∀ [Ext], Words64 → Session.Base ∧ Session.Laws sessions ∧ Check.Sized ∧ Check.Laws checks ∧ Check.Product ∧ Check.Once
def Pooled : Prop := ∀ [Ext], Words64 → Pool.Requests ∧ Pool.Starts ∧ (Tossed.Bodies → Pool.Laws pools)
def Coordinated : Prop := ∀ [Ext], Words64 → Desk.Pools ∧ Desk.Blocks ∧ Desk.Accepted
def Signed : Prop := ∀ [Ext], Words64 → Tossed.Bodies → Sign.Signs pools checks Relation.spec
def Arranged : Prop := Setup.Scenes ∧ ∀ [Ext], Setup.Requests ∧ Setup.Desks ∧ Setup.Boxed ∧ Setup.Expands
def Stepped : Prop := ∀ [Ext], Words64 → Setup.Links.Laws ∧ Setup.Transfers.Laws Trees.grown ∧ Setup.Shares ∧ Setup.Rows Trees.grown Trees.text ∧
  Setup.Tests Trees.grown Trees.text ∧ Setup.Code.Row
def Formed : Prop := ∀ [Ext], Words64 → Setup.Parties Trees.grown Trees.text
def Fitted : Prop := Setup.Shared.Claim ∧ Setup.Honest ∧ Setup.Loads ∧ Setup.Replies ∧ Setup.Opening ∧ Setup.Sends ∧ Setup.Closes
def Modelled : Prop := Model.Claim ∧ Lanes.Modelled ∧ Program.Modelled ∧ Program.Honest

end Refine.GlazeLasting
