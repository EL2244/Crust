import Refine.GlazeSamples.Statement.SetupParty
/-! # Messages and replies of a set-up end where the other side's cuts end

A link with step 6 follows the length of its counters, so these claims speak of cuts and not of fixed lengths. -/
noncomputable section
namespace Refine.GlazeSamples.Setup
open Aeneas Aeneas.Std Rust glaze_lasting_samples Classical
open Common (Bytes)
open Glaze (Words64)
open GlazeLasting.Setup (Ask Desk Grows proves)
open MoulinUnaided.Wire (Box Calls Engine Seat Stocks calls len)
open Plan (Stages)

/-- The bytes are one whole part on the link from a to b, as span reads it. -/
def Whole (round a b : ℕ) (x : Bytes) : Prop := x.length = Shape.linked round a b + if round = proves (Grows a b) then 2 + number (x.take 2) else 0
/-- After c bytes on the channel, the coordinator's cuts end at the end of the message of party i, and the spans of party h at the end of its reply. -/
def Cut (d : Desk) (i c : ℕ) (m : Bytes) : Prop := ∃ s, cuts d i c m (2 * (d.ask.N - 1)) = some (s, m.length)
def Spans (a : Ask) (round h c : ℕ) (y : Bytes) : Prop := ∃ s, spans a round h y (c + a.summed round h) = some (s, y.length)
/-- The sums have the lengths of the round, and a link is whole once the message of its sender has come. -/
def Filled (d : Desk) : Prop := d.small.length = d.ask.N ∧ d.large.length = d.ask.N ∧ d.links.length = d.ask.N ∧ ∀ h < d.ask.N,
  d.small[h]!.length = (if d.round = 10 then d.ask.handed h else 0) ∧ d.large[h]!.length = (if d.round = 11 then d.ask.sums else 0) ∧ d.links[h]!.length = d.ask.N ∧
  ∀ i < d.ask.N, if i ≠ h ∧ ∃ g ∈ d.gather, g.came i ≠ none then Whole d.round i h (d.links[h]!)[i]! else (d.links[h]!)[i]! = []

/-- **Messages.** From a run of the code, on the premises of Parties, each message after a reply passes the cuts of the coordinator in its round. The lengths of
turns, of step 6, of samples and of the engine's entries come from the laws on the code. -/
def Sends : Prop := ∀ [Ext], Words64 → ∀ G K [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [GlazeLasting.Setup.Links.Laws] [Transfers.Laws G]
  [Wide.Laws] [Packed.Laws] [Tags.Joins] [Share.Laws] [Keys.Laws K] [Tie.Weights] [Tie.Ties] [Tie.Tests], Tie.Tossed →
  ∀ (E ε ω : Type) (I : moulin_mpc.engine.Engine E) (En : Engine ε ω) (σ : Seat) L (B : Box I L En σ) c r plan crs (y : Slice U8) m s (d : Desk),
  σ.signers = r.ask.indices → RunIs B c r → Stages B c.request.shape r.ask plan → (Stocks crs L σ.crs σ.signers → B.Ready crs) → d.ask = r.ask → d.round = r.round + 1 →
  (r.take calls En plan G K (Stocks crs L σ.crs σ.signers) (bytes y.val)).run = some (.ok (.send m, s)) →
  Cut d r.π.place (len ((Shape.fields d.ask En d.round).flatMap (·.sent r.ch.parties r.π.place))) m
/-- **The first message**, in the text alone. -/
def Opening : Prop := ∀ [moulin_core.Ext] (ε ω : Type) (O : Calls) (En : Engine ε ω) ready μ a task count fresh m (r : Run ε ω) (d : Desk), μ.Sized → d.ask = a →
  d.round = 0 → Run.start O En ready μ a task count fresh = .ok (m, r) → Cut d μ.party (len ((Shape.fields a En 0).flatMap (·.sent r.ch.parties μ.party))) m
/-- **Replies**, in the text alone. An opened round is filled, and a taken message keeps it so. Once all messages have come, the spans of each party end at
the end of its reply, after the reply on the channel. -/
def Replies : Prop := ∀ (ε ω : Type) (O : Calls) (En : Engine ε ω), (∀ a round ch, Filled (opened En a round ch)) ∧
  (∀ (d : Desk) i y d', Filled d → take d i y = .ok d' → Filled d') ∧
  ∀ (d : Desk) g x, Filled d → d.gather = some g → (∀ i < d.ask.N, g.came i ≠ none) → close O En d = .ok x → ∀ h < d.ask.N,
    Spans d.ask d.round h (g.reply (En.handOut d.ask.N g.products) O h).length x.1.1[h]!
/-- **Whole replies.** From a filled coordinator of the code, on an engine that meets Box, each reply of each round passes the first test, on spans and length, of Run.take. -/
def Closes : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] (E ε ω : Type) (I : moulin_mpc.engine.Engine E) (En : Engine ε ω) (σ : Seat) L (_ : Box I L En σ) c (d : Desk) x,
  σ.signers = d.ask.indices → DeskIs En L (E := E) c d → Filled d → close calls En d = .ok x → ∀ h < d.ask.N, let fs := Shape.fields d.ask En d.round
  Spans d.ask d.round h (len (fs.flatMap (·.common d.ch.parties)) + len (fs.flatMap (·.own d.ch.parties h))) x.1.1[h]!

end Refine.GlazeSamples.Setup
