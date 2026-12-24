import Refine.GlazeLevers.Statement.Ring
import Refine.GlazeLevers.Statement.Matrix
import Refine.GlazeLevers.Statement.Chain
import Refine.GlazeLevers.Statement.Coin
import Refine.GlazeLevers.Statement.Honest
import Refine.GlazeLevers.Statement.Weighed
import Refine.GlazeLevers.Statement.Whole
import Refine.GlazeLevers.Statement.Check
import Refine.GlazeLevers.Statement.Hidden
import Refine.GlazeLevers.Statement.Carries
import Refine.GlazeLevers.Statement.History
import Refine.GlazeLevers.Statement.Joins
import Refine.GlazeSamples.Statement
/-! # The crate glaze-lasting-levers computes the text of specs/glaze-lasting-levers.md

These claims cover classes, the ring, the matrix, the layout, the chain of rounds, the program, the lanes, plans, sessions, Check, pools, the coordinator
and the signer. Member::of, set-up, store and proof are those of Refine.GlazeSamples, and the other calls of a member those of Refine.GlazeLasting. SHAKE256 is an outside call, which the matrix reads
through the hand-written models of moulin-core's streams (see Refine.MoulinCore). Rust/Std and Rust/MoulinCore/Models/Secret hold further models by hand. Constant functions meet all premises too. Load::fresh is one value, so all loads bear one name. Zeroize, mem::take and Arc have models by hand.
All claims are on the default build, with debug assertions off. The translation reads an edited copy,
in which translate/shared.py makes the files that are taken by path modules of their own crates, so a load has the type that it has in glaze-lasting-samples. No game is claimed, nor fixed time, nor wiping. error::Wiped is read as Box and error::WipedVec as Vec, so their code is not translated. -/
namespace Refine.GlazeLevers
open glaze_lasting_levers (Ext)
open Glaze (Words64)

def Ringed : Prop := Class.Laws ∧ (Words64 → Ring.Laws) ∧ Ring.Meaning
def Projected : Prop := (∀ [Ext], Matrix.Laws) ∧ Matrix.Bounds
def Laid : Prop := (∀ [Ext], Words64 → Layout.Laws) ∧ Layout.Apart
def Chained : Prop := (∀ [Ext], Words64 → Chain.Laws) ∧ Chain.Ends
def Coined : Prop := (∀ [Ext], Words64 → Program.Laws ∧ Lanes.Laws) ∧ Program.Linear ∧ Program.Honest
def Weighed : Prop := Lanes.Squared ∧ Lanes.Weighed ∧ Lanes.Fixed ∧ Lanes.Fresh
def Completed : Prop := Program.Joined ∧ Program.Spared ∧ Program.Errorless ∧ Lanes.Complete
def Planned : Prop := (∀ [Ext], Words64 → Plan.Laws) ∧ Pool.Planned
def Stepped : Prop := (∀ [Ext], Words64 → Session.Base ∧ Session.Laws Session.text) ∧ Session.Meaning
def Summed : Prop := (∀ [Ext], Carried.Read ∧ Carried.Passed ∧ Carried.Moved ∧ Carried.Taken ∧ Carried.Stays) ∧ Carried.Quotient ∧ Carried.Carry ∧ Carried.Decides ∧ Carried.Formed
def Checked : Prop := (∀ [Ext], Words64 → Check.Sized ∧ Check.Laws Check.text) ∧ Check.Once
/-- The text of a pool on the texts of proof and session. -/
noncomputable abbrev pools [Ext] : Pool.Fns := Pool.spec GlazeSamples.Prover.text Session.text
def Pooled : Prop := ∀ [Ext], Words64 → Pool.Requests ∧ Pool.Starts ∧ Pool.Laws pools
def Coordinated : Prop := ∀ [Ext], Words64 → Desk.Pools ∧ Desk.Blocks ∧ Desk.Accepted
def Signed : Prop := ∀ [Ext], Words64 → Sign.Signs pools Check.text GlazeSamples.Prover.text
def Followed : Prop := Sign.Histories ∧ Sign.Readied
def Ruled : Prop := Sign.Rules ∧ Sign.Marks ∧ Sign.Cleared ∧ Sign.Ends ∧ Sign.Tries ∧ Sign.Ready

end Refine.GlazeLevers
