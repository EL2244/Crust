import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.FirmScribeDefs
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.StrongWin
open Moulin MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.FirmUp (Book Plea Entry)
open Moulin.Proof.Real.Firm.Scribe (Shown)
variable {G : Setup}

def core (a : Request G) : Request G := { a with out2 := none, out3 := none, out4 := none }
def Four : Seen G → Prop | .four _ :: _ => True | _ => False
def closed (y : Tn → F) (a : Request G) : Request G := { a with seen := .four y :: a.seen, attempts := .done }
def fifth (a : Request G) (ts : Tn → Option Covered) (y : Tn → F) : Msg :=
  .cover fun i => (ts i).bind fun t => (a.picks i).map fun ch => answered t.y1 a.ks ch + coverOn t.cover (y i)
def patch (D : Owed) (s : Box.State G) : Box.State G :=
  { s with requests := s.requests.mapIdx fun c a => (D c).elim a fun w => closed w.1 a }
inductive Form (a : Request G) : Prop
  | two {ts} : a.attempts = .two ts → a.seen = a.start → Form a
  | ended {y} : a.attempts = .done → a.seen = .two y :: a.start → Form a
  | three {ts y} : a.attempts = .three ts → a.seen = .two y :: a.start → (∀ i, (ts i).isSome → (a.picks i).isSome) → Form a
  | four {ts y y'} : a.attempts = .four ts → a.seen = .three y' :: .two y :: a.start → (∀ i, (ts i).isSome → (a.picks i).isSome) → Form a
  | done {y y' y''} : a.attempts = .done → a.seen = .four y'' :: .three y' :: .two y :: a.start → Form a
structure Lone (s : Box.State G) : Prop where
  run : ∀ a ∈ s.requests, a.run < s.runs.length
  start : ∀ a ∈ s.requests, ∃ ts m L d dw pool, a.start = .request ts m :: L ∧ ts.Nonempty ∧
    (s.place a.run a.party).stage = .serving d dw pool ∧ ∀ i ∈ ts, pool.attempts i = none
  form : ∀ a ∈ s.requests, Form a
  apart : s.requests.Pairwise fun a b => a.party = b.party → a.run = b.run → a.start ≠ b.start
def senders (s : Box.State G) (d : Key G) : Finset (Party G) := univ.filter fun j =>
  s.runs[d.2.1]?.map Run.parties = some d.1 ∧ ∃ a ∈ s.requests, a.party = j ∧ a.run = d.2.1 ∧ a.seen = d.2.2
abbrev Tally (G : Setup) := Key G → Finset (Party G) × Long
structure Books (D : Owed) (κ K : Tally G) (s : Box.State G) (l : Book) : Prop where
  lone : Lone s
  shown : Shown s
  sent : ∀ d, Four d.2.2 → (K d).1 = senders s d
  owed : ∀ c y p, D c = some (y, p) → ∃ u a ts, s.led c = some (u, a) ∧ a.attempts = .four ts ∧
    κ (u.parties, a.run, .four y :: a.seen) = (insert a.party (K (u.parties, a.run, .four y :: a.seen)).1,
      (K (u.parties, a.run, .four y :: a.seen)).2 + (p - vec (field (.four y :: a.seen) (fifth a ts y))))
  free : ∀ d, Four d.2.2 → (∀ c y p u a, D c = some (y, p) → s.led c = some (u, a) → d ≠ (u.parties, a.run, .four y :: a.seen)) →
    κ d = K d
  counted : ∀ e ∈ l, e.counted → Complete s e
def merge (κ : Tally G) (k : Kept G) : Kept G := (k.1, fun d => if Four d.2.2 then κ d else k.2 d)
def wipe (l : Book) : Book := l.map fun e => { e with counted := false }
def Low (D : Owed) (κ K : Tally G) (z z' : Box.State G × Book) : Prop :=
  z.1 = patch D z'.1 ∧ wipe z.2 = wipe z'.2 ∧ Books D κ K z'.1 z'.2
def Mid (sets : List (Finset (Party G))) (D : Owed) (z z' : Kept G × Box.State G × Book) : Prop :=
  ∃ κ, z.1 = merge κ z'.1 ∧ z'.1.1 = sets ∧ z'.2.1.runs.map Run.parties = sets ∧ Low D κ z'.1.2 z.2 z'.2
def Easy (D : Owed) : Call G → Prop
  | .keygen _ | .batch .. | .reshare .. | .turn _ (.four _) => False
  | .turn c _ => D c = none
  | _ => True
def Plain (D : Owed) : Ask G → Prop
  | .up x => Easy D x.1 ∧ x.1 ≠ .look | .coin .. => True | .gate .. => False
end MoulinUnaided.Whole.StrongWin
