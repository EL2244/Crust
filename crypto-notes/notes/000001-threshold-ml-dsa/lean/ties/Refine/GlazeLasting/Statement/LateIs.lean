import Refine.GlazeLasting.Statement.Late
import Rust.GlazeLastingSign.Funs
/-! # What the steps from Prove on keep, as values of the text -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Rust glaze_lasting Classical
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
def HeldIs (O : Relation.Fns) (h : sign.tossed.Held) (H : Held O.Part) : Prop :=
  CalledIs Γ L b h.called H.called ∧ O.PartIs h.part H.part ∧ bytes h.secret.val.val = H.secret ∧ text h.path = H.path ∧ H.path.length < 2 ^ 10
def SeenIs (s : sign.tossed.Seen) (S : Seen) : Prop := ViewIs Γ s.view S.view ∧ text s.strings = S.strings ∧ S.strings.length = 48 * Γ.signers ∧
  Holding s.sums.val S.sums ∧ S.sums.length = 5 * L.squares
def OpenedIs (o : sign.tossed.Opened) (P : Opened) : Prop := text o.strings = P.strings ∧ P.strings.length = 48 * Γ.signers ∧ text o.sent = P.sent ∧
  P.sent.length = 80 * Γ.signers ∧ o.positions.val.map (nats ·.val) = P.positions ∧ P.positions.length = Γ.signers ∧ ∀ x ∈ P.positions, Relation.Rising x
def WeighedIs (w : sign.Weighed) (W : Weighed) : Prop :=
  CalledIs Γ L b w.called W.called ∧ ViewIs Γ w.view W.view ∧ Option.Rel (OpenedIs Γ) w.tossed W.tossed

end Refine.GlazeLasting.Sign
