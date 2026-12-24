import Refine.GlazeLasting.Statement.SetupParty
/-! # The bytes beside the channel have one length at party and coordinator -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Rust glaze_lasting Classical Finset
open Glaze (Words64)
open MoulinUnaided.Wire (Box Calls Engine Seat Stocks calls len)

/-- The bytes after the part on the channel: those that Desk.take asks of party i, and those that Run'.take asks of the reply to party h. -/
def Desk.asked (d : Desk) (i : ℕ) : ℕ := ∑ j ∈ range (2 * (d.ask.N - 1)), d.size i j
def Ask.awaited (a : Ask) (round h : ℕ) : ℕ := a.summed round h + ∑ k ∈ range (a.N - 1), linked round (partner h k) h
/-- The sums have the lengths of the round, and a link has its length once the message of its sender has come. -/
def Desk.Filled (d : Desk) : Prop := d.small.length = d.ask.N ∧ d.large.length = d.ask.N ∧ d.links.length = d.ask.N ∧ ∀ h < d.ask.N,
  d.small[h]!.length = (if d.round = 10 then d.ask.handed h else 0) ∧ d.large[h]!.length = (if d.round = 11 then d.ask.sums else 0) ∧
  d.links[h]!.length = d.ask.N ∧ ∀ i < d.ask.N, (d.links[h]!)[i]!.length = if i ≠ h ∧ ∃ g ∈ d.gather, g.came i ≠ none then linked d.round i h else 0

/-- **Messages.** From a run of the code, on the premises of Parties, each message after a reply has the length that the coordinator asks in its round. The
lengths of turns, trees and the engine's entries come from the laws on the code. -/
def Sends : Prop := ∀ [Ext], Words64 → ∀ G X [Arith.Laws] [Streams.Laws] [Links.Laws] [Transfers.Laws G] [Tests G X] [Rows G X] [Shares]
  (E ε ω : Type) (I : moulin_mpc.engine.Engine E) (En : Engine ε ω) (σ : Seat) L (B : Box I L En σ) c r plan crs (y : Slice U8) m s (d : Desk),
  σ.signers = r.ask.indices → RunIs' B c r → Stages B c.request.shape r.ask plan → (Stocks crs L σ.crs σ.signers → B.Ready crs) → d.ask = r.ask → d.round = r.round + 1 →
  (r.take calls En plan G X (Stocks crs L σ.crs σ.signers) (bytes y.val)).run = some (.ok (.send m, s)) →
  m.length = len ((d.ask.fields En d.round).flatMap (·.sent r.ch.parties r.π.place)) + d.asked r.π.place
/-- **The first message**, in the text alone. -/
def Opening : Prop := ∀ [moulin_core.Ext] (ε ω : Type) (O : Calls) (En : Engine ε ω) ready μ a task count fresh m (r : Run' ε ω) (d : Desk), μ.Sized → d.ask = a → d.round = 0 →
  Run'.start O En ready μ a task count fresh = .ok (m, r) → m.length = len ((a.fields En 0).flatMap (·.sent r.ch.parties μ.party)) + d.asked μ.party
/-- **Replies**, in the text alone. An opened round is filled, and a taken message keeps it so. Once all messages have come, the reply to each party is
the reply on the channel and the bytes that the party awaits. -/
def Replies : Prop := ∀ (ε ω : Type) (O : Calls) (En : Engine ε ω), (∀ a round ch, (Desk.opened En a round ch).Filled) ∧
  (∀ (d : Desk) i y d', d.ask.Fits → d.Filled → d.take i y = .ok d' → d'.Filled) ∧
  ∀ (d : Desk) g x, d.Filled → d.gather = some g → (∀ i < d.ask.N, g.came i ≠ none) → d.close O En = .ok x → ∀ h < d.ask.N,
    x.1.1[h]!.length = (g.reply (En.handOut d.ask.N g.products) O h).length + d.ask.awaited d.round h
/-- **Whole replies.** From a filled coordinator of the code, on an engine that meets Box, each reply of each round has the length that Run'.take asks. -/
def Closes : Prop := ∀ [Ext], Words64 → ∀ [Arith.Laws] (E ε ω : Type) (I : moulin_mpc.engine.Engine E) (En : Engine ε ω) (σ : Seat) L (_ : Box I L En σ) c (d : Desk) x,
  σ.signers = d.ask.indices → DeskIs En L (E := E) c d → d.Filled → d.close calls En = .ok x → ∀ h < d.ask.N, let fs := d.ask.fields En d.round
  x.1.1[h]!.length = len (fs.flatMap (·.common d.ch.parties)) + len (fs.flatMap (·.own d.ch.parties h)) + d.ask.awaited d.round h

end Refine.GlazeLasting.Setup
