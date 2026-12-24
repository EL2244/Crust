import Refine.GlazeLevers.Statement.Late
import Rust.GlazeLeversSign.Funs
/-! # What the steps from Prove on keep, as values of the text -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (View)
open Glaze (Small Holds ip fourOf text)
open GlazeJoined (Setting Words)
open MoulinUnaided.Wire (Holding)

variable (Γ : Setting) (L : Layout) (b : ℕ)
/-- The call on block b: a nonce of l short polynomials, an attempt of the block, a score for each signer, and lanes of its coin, on some group of the pool. -/
structure CalledIs (c : sign.Called) (C : Called) : Prop where
  (y : c.y.val.val.map ip = C.y ∧ C.y.length = Γ.l ∧ ∀ v ∈ C.y, Small 45 v)
  (strings : bytes c.content.val = C.content ∧ bytes c.c_tilde.val = C.ct ∧ bytes c.first.val = C.first)
  (numbers : c.attempt.val = C.attempt ∧ C.attempt < Γ.per ∧ c.group.val = C.group)
  (scores : Holds c.scores.val C.scores ∧ C.scores.length = Γ.signers) (link : Words c.link.val ∧ fourOf c.link = C.link)
  (lanes : LanesIs c.lanes L C.lanes ∧ C.lanes.coin = b * Γ.per + C.attempt)
def ViewIs (v : sign.View) (V : View) : Prop :=
  bytes v.digest.val = V.digest ∧ v.links.val.map fourOf = V.links ∧ V.links.length = Γ.signers ∧ ∀ x ∈ v.links.val, Words x.val
def WeighedIs (w : sign.Weighed) (W : Weighed) : Prop := CalledIs Γ L b w.called W.called ∧ ViewIs Γ w.view W.view

end Refine.GlazeLevers.Sign
