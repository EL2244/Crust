import Refine.GlazeSamples.Statement.SetupRounds
import Refine.GlazeSamples.Statement.Plan
import Refine.GlazeSamples.Statement.Share
import Refine.GlazeLasting.Statement.SetupParty
/-! # The calls of a party in a set-up compute the text -/
noncomputable section
namespace Refine.GlazeSamples.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical
open Glaze (Runs Words64 text)
open _root_.Refine.MoulinUnaided (Stores)
open MoulinUnaided.Wire (Awaits Began Box ChannelIs CoinsIs Engine FinalIs Holding Ours PrepIs Seat Seated Stocks TossesIs begun calls)
open MoulinUnaided.Ring (big)
open GlazeLasting (Alike AreZ DrawsIs IsMember IsZ)
open GlazeLasting.Setup (MacIs Seats)
open Keys (HeldIs OwnIs PartIs)
open Plan (Awaited KeptIs Stages)
variable [Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L : moulin_mpc.layout.Layout}

/-- Long entries in their range, and joined ones on all places. -/
def Joined (long : List I32) (joined : List glaze_lasting.zq.Zq) (x : Side) : Prop := long.map (·.val) = x.long ∧ AreZ joined x.joined ∧
  x.long.length = 199680 ∧ (∀ y ∈ x.long, -2 ^ 23 ≤ y ∧ y < 2 ^ 23) ∧ x.joined.length = 8207
def OnIs (o : samples.On) (x : List ℤ × Side) : Prop := Joined o.long.val o.joined.val x.2 ∧ o.digits.val.map (·.val) = x.1 ∧ x.1.length = 20 ∧
  ∀ y ∈ x.1, -1024 ≤ y ∧ y < 1024

/-- The code's run reads as r. Each part has the shape that the coming rounds read. -/
structure RunIs (B : Box I L En σ) (c : setup.Run E) (r : Run ε ω) : Prop where
  (request : RequestIs c.request r.ask) (round : c.round.val = r.round ∧ r.round ≤ 23)
  channel : ChannelIs c.channel r.ch ∧ r.ch.party ∧ Seated r.ch σ ∧ r.ch.parties = ⟨false, r.ask.indices, 0⟩ ∧ (r.ch.task ≠ none → r.round = 0)
  waiting : r.round < 11 ∨ r.round = 12 ∨ 19 ≤ r.round → Awaits c.channel r.ch r.waiting ∧ r.waiting.fields = Shape.fields r.ask En r.round
  pairs : Seats c.pairs r.π r.ask ∧ r.π.place = r.ch.place ∧ bytes c.own_key.val.val = r.own
  coins : CoinsIs c.coins r.coins ∧ (r.round = 0 → r.coins.st ≠ none) ∧ bytes c.later.val = r.later ∧ Option.Rel DrawsIs c.draws r.key
  tosses : TossesIs r.ch c.tosses 4 2 r.rnds r.listed ∧ (if r.round = 0 then r.rnds = [] else r.rnds.length = 2) ∧
    (if r.round < 11 then r.listed = none else ∃ x ∈ r.listed, ∀ f ∈ x.1.fields[x.2]?, f.src = .signers) ∧
    text c.commitments = r.commitments ∧ (1 ≤ r.round ∧ r.round ≤ 9 → r.commitments.length = 256)
  prep : c.prep.layout = L ∧ (r.round ≤ 4 → PrepIs B r.ch r.round c.prep r.prep ∧ (2 ≤ r.round → Ours r.prep)) ∧ (r.round = 0 → r.prep.listed = none) ∧
    (1 ≤ r.round ∧ r.round ≤ 3 → Began L c.prep.program (begun r.ch r.prep)) ∧
    (r.round = 4 → ∃ x ∈ c.made, ∃ y ∈ r.made, Awaited B c.request.shape r.ask (r.ch.place = 0) c.prep.program x y) ∧
    (5 ≤ r.round ∧ r.round ≤ 8 → ∃ w ∈ r.seen, FinalIs B r.ch (r.round - 5) w c.prep r.prep r.waiting.fields)
  kept : Option.Rel (KeptIs r.ask (r.ch.place = 0)) c.kept r.kept ∧ Option.Rel (Stores · (r.ch.place = 0) ·) c.row r.row
  lifted : Holding c.rest.val r.rest ∧ c.w.val.map big = r.w ∧
    (r.round = 10 → r.rest.length = r.ask.handed r.π.place ∧ r.w.length = (r.ask.dealtBy r.π.place).length)
  share : AreZ c.share.val r.share ∧ (11 ≤ r.round → r.share.length = 143360) ∧ Option.Rel OwnIs c.own r.mine ∧
    text c.listed = r.samples ∧ (13 ≤ r.round ∧ r.round < 19 → r.samples.length = 151830 * r.ask.N)
  ends : List.Forall₂ Transfers.EndIs c.ends.val r.ends ∧ (r.round < 11 → c.ends.val = [] ∧ c.proving.val = [] ∧ c.holding.val = []) ∧
    (11 ≤ r.round ∧ r.round < 19 → r.ends.map (fun e => (e.own, e.partner)) = (r.ask.others r.π.place).map (r.π.place, ·)) ∧
    (11 ≤ r.round ∧ r.round ≤ 19 → List.Forall₂ (Option.Rel PartIs) c.proving.val r.proving ∧ r.proving.length = r.ask.N - 1) ∧
    (11 ≤ r.round ∧ r.round ≤ 20 → List.Forall₂ (Option.Rel HeldIs) c.holding.val r.holding ∧ r.holding.length = r.ask.N - 1)
  columns : List.Forall₂ (fun (t : samples.Toward) => Joined t.long.val t.joined.val) c.provers.val r.provers ∧ List.Forall₂ OnIs c.verifiers.val r.verifiers ∧
    r.provers.length = (if r.round < 20 then 0 else r.ask.N - 1) ∧ r.verifiers.length = if r.round < 21 then 0 else r.ask.N - 1
  weights : Option.Rel Tie.FirstIs c.first r.first ∧ Option.Rel (Tie.SecondIs r.ask) c.second r.second ∧ ints c.lanes.val = r.lanes ∧
    (21 ≤ r.round → r.lanes.length = 12)
  mac : 22 ≤ r.round → MacIs r.ch (Shape.fields r.ask En 22) c.mac r.mac r.commits ∧ (r.round = 22 → r.commits = none)
def StepIs : setup.Step → Step → Prop | .Send y, .send z => text y = z | .Done s, .done x => IsStore s x | _, _ => False

/-- **A party** starts and takes each reply as the text does, on any bytes, for an engine that meets Box and a program that follows a plan. Rounds ask that the
reference string is ready for the engine if it passes the test, which OnLattice gives for an expanded string alone. A refusal, and the store, leave no run. -/
def Parties (G : GlazeLasting.Trees.Grown) (K : Keys.Fns) : Prop :=
  ∀ (E ε ω : Type) (A : setup.Allowed E) (En : Engine ε ω) σ q a L (B : Box A.moulin_mpcengineEngineInst L En σ) plan c,
  RequestIs q a → q.shape.layout = .ok L → σ.signers = a.indices → σ.crs = some a.seed → Stages B q.shape a plan →
  let ready := Stocks c L σ.crs σ.signers
  (∀ m μ (task : Slice U8) count fresh, IsMember m μ → σ.place = μ.party → setup.Party.start A c m q task count fresh ⦃ r =>
    Alike (fun x y => text x.2 = y.1 ∧ ∃ s ∈ x.1.run, RunIs B s y.2 ∧ s.request = q) r
      (Run.start calls En ready μ a (bytes task.val) count.val (bytes fresh.val)) ⦄) ∧
  (∀ y, setup.Party.round A ⟨none⟩ c y = .ok (.Err (.Engine .OutOfTurn), ⟨none⟩)) ∧
  ((ready → B.Ready c) → ∀ s r (y : Slice U8), RunIs B s r → s.request = q →
    Runs (setup.Party.round A ⟨some s⟩ c y) (r.take calls En plan G K ready (bytes y.val)).run fun x z => match z with
      | .ok z => (∃ step, x.1 = .Ok step ∧ StepIs step z.1) ∧ Option.Rel (fun s r => RunIs B s r ∧ s.request = q) x.2.run z.2
      | .error e => x.1 = .Err e ∧ x.2.run = none)
/-- It follows from the laws of the steps. -/
def Party.Claim : Prop := ∀ [Ext], Words64 → ∀ G K [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [GlazeLasting.Setup.Links.Laws] [Transfers.Laws G]
  [Wide.Laws] [Packed.Laws] [Tags.Joins] [Share.Laws] [Keys.Laws K] [Tie.Weights] [Tie.Ties] [Tie.Tests], Tie.Tossed → Parties G K

end Refine.GlazeSamples.Setup
