import SeedEngine.Statement.Points
import Common.Tools.Law

/-! # The engine on seeds: pads that cancel on one view only

A *place* has a set of honest senders and a group of values. Each sender sends once, under a *label*, the digest of its view.
Each pair of honest senders has a pad for each place and label. The program below stands for the adversary with all seeds, so
it chooses each term and each label as the run goes. Pads with a corrupt sender are known, and count as part of the term. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

/-- Places with their honest senders and groups of values, and labels. -/
structure Padding (H : Type) where
  Place : Type
  Label : Type
  V : Place → Type
  [places : Fintype Place] [labels : Fintype Label] [group : ∀ p, AddCommGroup (V p)] [fin : ∀ p, Fintype (V p)]
  senders : Place → Finset H

attribute [instance] Padding.places Padding.labels Padding.group Padding.fin

namespace Padding
variable {H : Type} [Fintype H] [LinearOrder H] (S : Padding H)

/-- Sender `j` sends at `p` under the label `g` with the term `t`. -/
structure Send where
  p : S.Place
  j : H
  g : S.Label
  t : S.V p

/-- The answer is the message, or nothing if `j` is no sender or has sent. -/
abbrev Ans (c : S.Send) : Type := Option (S.V c.p)

/-- The pads, by place, label and unordered pair. -/
abbrev Table := (p : S.Place) → S.Label → Sym2 H → S.V p

/-- For each place and sender the label, the term and the message, once it has sent. -/
abbrev Log := (p : S.Place) → H → Option (S.Label × S.V p × S.V p)

variable {S}

/-- The log after a message. -/
def Log.note (s : S.Log) (c : S.Send) (m : S.V c.p) : S.Log := update s c.p (update (s c.p) c.j (some (c.g, c.t, m)))

/-- `j` may send. -/
def Log.Open (s : S.Log) (c : S.Send) : Prop := c.j ∈ S.senders c.p ∧ s c.p c.j = none

/-- All other senders have sent under this label, so the message completes the place. -/
def Log.Last (s : S.Log) (c : S.Send) : Prop := ∀ l ∈ (S.senders c.p).erase c.j, ∃ t m, s c.p l = some (c.g, t, m)

variable (S)

/-- The protocol: the term plus the signed pads with the other senders, from a uniform table. -/
def real : Env S.Send S.Ans where
  σ := S.Table × S.Log
  start := (unif S.Table).map (·, fun _ _ => none)
  answer c s := .pure <| if s.2.Open c then
      let m := c.t + ∑ l ∈ (S.senders c.p).erase c.j, signed c.j l (s.1 c.p c.g s(c.j, l))
      (some m, s.1, s.2.note c m)
    else (none, s)

/-- The simulation: a uniform message, unless it completes the place. The completing message makes the messages sum to the sum
of the terms. -/
def ideal : Env S.Send S.Ans where
  σ := S.Log
  start := .pure fun _ _ => none
  answer c s := if s.Open c then
      if s.Last c then
        let m := c.t + ∑ l ∈ (S.senders c.p).erase c.j, ((s c.p l).map fun y => y.2.1 - y.2.2).getD 0
        .pure (some m, s.note c m)
      else (unif (S.V c.p)).map fun m => (some m, s.note c m)
    else .pure (none, s)
end Padding

/-- **Pads** (Lemma 1 (b) of `proofs/seed-engine.md`, and (c) if an honest target counts as a sender whose message is its test). Each program gets one distribution from the protocol and from the simulation. So a place
shows the sum of its honest terms if all its honest senders hold one label, and nothing otherwise. -/
def Pads : Prop := ∀ (H : Type) [Fintype H] [LinearOrder H] (S : Padding H) (α : Type) (A : Prog S.Send S.Ans α),
  S.real.law A = S.ideal.law A

/-- **One uniform MAC.** A sum of one uniform MAC and other fixed MACs meets a fixed reply with chance `1 / |M|`. This is a count on
fixed values. `JoinTests` in `Statement.Join` is the game with names and tests. -/
def JoinGuess : Prop := ∀ (H M : Type) [Fintype H] [AddCommGroup M] [Fintype M] (T : Finset H) (j : H), j ∈ T →
  ∀ (mac : H → M) (y : M), ((unif M).map fun z => ∑ l ∈ T, update mac j z l) y = 1 / Fintype.card M

end SeedEngine
