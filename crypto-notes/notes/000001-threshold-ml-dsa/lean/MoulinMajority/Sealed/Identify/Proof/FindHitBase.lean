import MoulinMajority.Sealed.Identify.Proof.FindSplitAll
import MoulinMajority.Sealed.Identify.Proof.SureGive
import MoulinMajority.Sealed.Proof.CoreTop
/-! # The state of the game when a salt is due -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Hit
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types Batch)
open MoulinMajority.Find (BadOf totalsOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α : Type} {D : Form G V}

/-- The honest processes of the shot wait for the reply to round 2, a signer has taken no such reply under the identifier, and the
dealt totals would stop the run. -/
def Ripe (s : Shot G) (log : Log (layered D)) (desk : Party G → Desk G V) : Prop :=
  Budget log ∧ s.t.Batch ∧ Find.Few s.t ∧ (∃ g ∈ s.t.signers \ G.corrupt, 1 ∉ ages log g s.h.rid) ∧ ∃ b : Party G → Batch G,
    (∀ j ∈ s.t.parties \ G.corrupt, ∃ a, (desk j).procs (s.c j) = some a ∧ a.live ∧ a.t = s.t ∧ a.rid = s.h.rid ∧ a.depth = 1 ∧ a.memory.batch = some (b j)) ∧
    BadOf s.t (totalsOf s.t fun j => { (b j).own with received := Split.handedAt s j })
abbrev Traced (D : Form G V) := Config (layered D) × List (Shot G × Config (layered D))
/-- The game with uniform salts, which notes its state at each salt. -/
def tracing : (x : Threshold.Move (layered D) ⊕ Shot G) → Traced D → Reading G (Two Threshold.Move.Reply (fun _ => Dig) x × Traced D)
  | .inl x, z => (fun r => (r.1, r.2, z.2)) <$> (model D).answer x z.1
  | .inr u, z => (·, z.1, (u, z.1) :: z.2) <$> sample (unif Dig)
/-- After the shot, each honest party took a step of age 1 under its identifier. -/
def Stepped (s : Shot G) (g g' : Config (layered D)) : Prop := ∃ new, g'.log.events = new ++ g.log.events ∧ g'.log.pub = g.log.pub ∧
  ∀ j ∈ s.t.parties \ G.corrupt, ∃ run x y n, .step j run x (y, some (s.t, s.h.rid, 1)) n ∈ new
/-- At each end, each shot found its processes as ShotOk says, and a batch that disclosed stepped after its shot. -/
def Traces : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n (w : Sure.World D) y g, G.Ok → Sure.Base w (g, []) →
  ∀ r ∈ (fixed w.o ((B.opened dec n y).serve tracing (g, []))).support, Sure.Base w (r.2.1, []) ∧
    (∀ x ∈ r.2.2, Sure.Base w (x.2, []) ∧ ∃ m, Sure.ShotOk w (x.1, m, x.2)) ∧ ∀ d ∈ r.1.2.shown, ∃ x ∈ r.2.2, x.1.h.no = d.h.no ∧ Stepped x.1 x.2 r.2.1
def ripe (s : Option (Shot G)) (z : Seats D) : X Bool := pure (decide (∃ u ∈ s, Ripe u z.log z.desk))
/-- The session of the game for the shot, and the private parts. -/
def named (D : Form G V) : Pick D (Option (Shot G)) (Option (SessionId G × (Party G → Bool → Party G → Vals))) := fun s _ b =>
  s.bind fun u => (b.roots.lookup u.h.rid).map fun y => (Core.sidOf y.1 y.2 u.h.rid, Split.handedAt u)
def doomed (y : Option (SessionId G × (Party G → Bool → Party G → Vals))) (z : GameState G) : X Bool := pure (decide (∃ u ∈ y, Doomed u.1 u.2 z.1))
/-- The relation of the two sides carries the event to the game. -/
def Carried : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (w : Core.Both D) m (s : Shot G), G.Ok → w.Inv m → Core.Apart w.s.seen →
  Ripe s w.S.log w.S.desk → ∃ t root, w.B.roots.lookup s.h.rid = some (t, root) ∧ Doomed (Core.sidOf t root s.h.rid) (Split.handedAt s) w.z.1
end MoulinMajority.Sealed.Identify.Hit
