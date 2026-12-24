import Refine.GlazeLasting.Statement.SetupCalls
import Refine.GlazeLasting.Statement.SetupRounds
/-! # The calls of a party in a set-up compute the text -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Glaze (Runs Words64 text)
open MoulinUnaided (Stores)
open MoulinUnaided.Wire (Awaits Began Begins Box Chan ChannelIs Checking CoinsIs Engine FinalIs Heard Holding Holds Landed Ours PrepIs Seat Seated Stocks TossesIs
  ascii begun calls titleOf)
open MoulinUnaided.Ring (big)
open Trees (IsProver IsVerifier Prover Verifier)
variable [Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L : moulin_mpc.layout.Layout}

def KeptIs (a : Ask) (least : Bool) (k : setup.program.Kept) (x : Kept) : Prop := Holding k.v.val x.v ∧ x.v.length = 143360 ∧ Stores k.row least x.row ∧
  List.Forall₂ (Holding ·.val ·) k.handed.val x.handed ∧ x.handed.map List.length = (List.range a.N).map a.handed
/-- The program p awaits the sums of round 4, and m then keeps what next says. -/
def Awaited (B : Box I L En σ) (s : setup.shape.Shape) (a : Ask) (least : Bool) (p : moulin_mpc.program.Program) (m : setup.program.Made)
    (next : List Glaze.F → Kept × ω) : Prop := ∀ (y : Slice U64) v, Holding y.val v → v.length = 143360 + 3 * 8203 →
  p.receive y ⦃ p' => B.Weighed p' (next v).2 ∧ m.keep s p' ⦃ k => KeptIs a least k (next v).1 ⦄ ⦄
/-- The calls of setup/program.rs follow the plan, on the layout of the box. -/
def Stages (B : Box I L En σ) (s : setup.shape.Shape) (a : Ask) (plan : Plan ω) : Prop := Begins L B.nf ∧ L.tosses.val = 3 ∧
  ∀ p fresh products least y z o, Began L p (some (fresh, least)) → Holds B.nf B.np En.shown.length (some (fresh, products, least)) y z o →
    p.take_products y z ⦃ p => setup.program.«open» s p ⦃ r => Alike (fun m x => x.1.length = 143360 + 3 * 8203 ∧
      r.2.pending ⦃ v => Holding v.val x.1 ⦄ ∧ Awaited B s a least r.2 m x.2) r.1 (plan fresh products least o) ⦄ ⦄
/-- The MAC check after its commitments have left, and after they have come. -/
def MacIs (ch : Chan) (fs : List MoulinUnaided.Wire.Field) (m : moulin_mpc.check.MacCheck) (k : Checking) (commits : Option Landed) : Prop :=
  m.«open» = .KeyOpen ∧ k.title = "key-open" ∧ (∃ y ∈ k.rnd, bytes m.opening.val = y ∧ y.length = 64) ∧ Option.Rel (Heard ch fs) m.commitments commits
def ProverIs (p : columns.Prover) (x : Prover) : Prop := IsProver p x ∧ x.depth = 11 ∧ x.tags.length = 686
def VerifierIs (v : columns.Verifier) (x : Verifier) : Prop := IsVerifier v x ∧ x.depth = 11 ∧ x.keys.length = 686

/-- The code's run reads as r. Each part has the shape that the coming rounds read. -/
structure RunIs' (B : Box I L En σ) (c : setup.Run E) (r : Run' ε ω) : Prop where
  (request : RequestIs c.request r.ask) (round : c.round.val = r.round ∧ r.round ≤ 23)
  channel : ChannelIs c.channel r.ch ∧ r.ch.party ∧ Seated r.ch σ ∧ r.ch.parties = ⟨false, r.ask.indices, 0⟩ ∧ (r.ch.task ≠ none → r.round = 0)
  waiting : r.round < 11 ∨ 19 ≤ r.round → Awaits c.channel r.ch r.waiting ∧ r.waiting.fields = r.ask.fields En r.round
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
  share : AreZ c.share.val r.share ∧ (11 ≤ r.round → r.share.length = 143360) ∧ (12 ≤ r.round → AreZ c.tied.val (r.share.take 8192)) ∧
    Option.Rel OwnIs c.own r.mine
  ends : List.Forall₂ EndIs c.ends.val r.ends ∧ List.Forall₂ (Option.Rel ProverIs) (c.proving.val.take r.proving.length) r.proving ∧
    List.Forall₂ (Option.Rel VerifierIs) (c.holding.val.take r.holding.length) r.holding ∧ (r.round < 11 → c.proving.val = [] ∧ c.holding.val = []) ∧
    (11 ≤ r.round ∧ r.round < 19 → r.ends.map (fun e => (e.own, e.partner)) = (r.ask.others r.π.place).map (r.π.place, ·) ∧
      r.proving.length = r.ask.N - 1 ∧ r.holding.length = r.ask.N - 1)
  columns : List.Forall₂ ProverIs c.provers.val r.provers ∧ List.Forall₂ VerifierIs c.verifiers.val r.verifiers ∧
    r.provers.length = r.verifiers.length ∧ r.provers.length = if r.round < 19 then 0 else r.ask.N - 1
  weights : Option.Rel FirstIs c.first r.first ∧ Option.Rel (SecondIs r.ask) c.second r.second ∧ ints c.lanes.val = r.lanes ∧ (21 ≤ r.round → r.lanes.length = 12)
  mac : 22 ≤ r.round → MacIs r.ch (r.ask.fields En 22) c.mac r.mac r.commits ∧ (r.round = 22 → r.commits = none)
def StepIs : setup.Step → Step → Prop | .Send y, .send z => text y = z | .Done s, .done x => IsStore s x | _, _ => False

/-- **A party** starts and takes each reply as the text does, on any bytes, for an engine that meets Box and a program that follows a plan. Rounds ask that the
reference string is ready for the engine if it passes the test. Boxed gives this for an expanded string alone. A refusal, and the store, leave no run. -/
def Parties (G : Trees.Grown) (X : Trees.Fns) : Prop :=
  ∀ (E ε ω : Type) (A : setup.Allowed E) (En : Engine ε ω) σ q a L (B : Box A.moulin_mpcengineEngineInst L En σ) plan c,
  RequestIs q a → q.shape.layout = .ok L → σ.signers = a.indices → σ.crs = some a.seed → Stages B q.shape a plan →
  let ready := Stocks c L σ.crs σ.signers
  (∀ m μ (task : Slice U8) count fresh, IsMember m μ → σ.place = μ.party → setup.Party.start A c m q task count fresh ⦃ r =>
    Alike (fun x y => text x.2 = y.1 ∧ ∃ s ∈ x.1.run, RunIs' B s y.2 ∧ s.request = q) r
      (Run'.start calls En ready μ a (bytes task.val) count.val (bytes fresh.val)) ⦄) ∧
  (∀ y, setup.Party.round A ⟨none⟩ c y = .ok (.Err (.Engine .OutOfTurn), ⟨none⟩)) ∧
  ((ready → B.Ready c) → ∀ s r (y : Slice U8), RunIs' B s r → s.request = q →
    Runs (setup.Party.round A ⟨some s⟩ c y) (r.take calls En plan G X ready (bytes y.val)).run fun x z => match z with
      | .ok z => (∃ step, x.1 = .Ok step ∧ StepIs step z.1) ∧ Option.Rel (fun s r => RunIs' B s r ∧ s.request = q) x.2.run z.2
      | .error e => x.1 = .Err e ∧ x.2.run = none)
/-- It follows from the laws of the steps. -/
def Party.Claim : Prop := ∀ [Ext], Words64 → ∀ G X [Arith.Laws] [Streams.Laws] [Links.Laws] [Transfers.Laws G] [Tests G X] [Rows G X] [Shares], Parties G X

end Refine.GlazeLasting.Setup
