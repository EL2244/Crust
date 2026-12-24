import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Majority.Link.ComCoin
import Moulin.Proof.Signer.U.GSpec
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Commit.Check
open Moulin.Engine MoulinUnaided.Layout MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Real.Firm.Scribe
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Top)
open Moulin.Proof.FirmUp (Book Plea Entry verdict)
open Moulin.Proof.Box (X)
variable {G : MoulinUnaided.Box.Setup}

abbrev Ties := Tn → TestMask → Fp
def tiesOf {S : Type} (b : Batch S) : Ties := fun i => (b.attempts i).elim 0 (·.test.tie)
structure Notes (G : MoulinUnaided.Box.Setup) where
  (runs : ℕ) (ties : ℕ → MoulinUnaided.Box.Party G → Ties) (order : List ℕ) (marks : List (ℕ × Set (MoulinUnaided.Box.Party G)))
def Notes.empty : Notes G := ⟨0, 0, [], []⟩
def Notes.counts (n : Notes G) (c : ℕ) (u : MoulinUnaided.Box.Run G) : Prop := ∃ T, (c, T) ∈ n.marks ∧ ∀ i ∈ u.parties \ G.C, i ∈ T
def Notes.began (n : Notes G) (τ : MoulinUnaided.Box.Party G → Ties) : Notes G := { n with runs := n.runs + 1, ties := update n.ties n.runs τ }
def AtWave : MoulinUnaided.Box.Seen G → Prop | .request .. :: _ => True | _ => False
def AtThree : MoulinUnaided.Box.Seen G → Prop | .three _ :: _ => True | _ => False
abbrev View (G : MoulinUnaided.Box.Setup) := (Call.look : Call G).Reply
def senders (tags : List (MoulinUnaided.Box.Tag G)) (r : ℕ) (L : MoulinUnaided.Box.Seen G) : Set (MoulinUnaided.Box.Party G) :=
  {i | (i, r, L.tail.tail, none) ∈ tags ∧ (i, r, L.tail, none) ∈ tags ∧ (i, r, L, none) ∈ tags}
def Notes.turned (n : Notes G) (c : ℕ) (v : View G) : Item G → Notes G
  | .two _ => if ∃ b ∈ v.2.1[c]?, AtWave b.2.2 then { n with order := n.order ++ [c] } else n
  | .four _ => v.2.1[c]?.elim n fun b => if AtThree b.2.2 then { n with marks := (c, senders v.2.2 b.2.1 b.2.2) :: n.marks } else n
  | _ => n
def gateTies (a : Account (eng G)) (u : Secrets) (out : Results) : MoulinUnaided.Box.Party G → Ties := match a.t.kind with
  | .batch _ _ no K => fun _ =>
    ((script a u out (placing (kindOf a.t))).out (MoulinUnaided.Box.batch (G.cls (recOf no).home).row (K / 4))).elim 0 tiesOf
  | _ => 0
def enterTies (e : Entered G) : MoulinUnaided.Box.Party G → Ties := match e.t.kind with
  | .batch _ _ _ K => fun j => tiesOf (batchOf (K / 4) e j)
  | _ => 0
def note : (x : MoulinUnaided.Join.Ask G) → Reply (look (G := G)) → Reply x → Notes G → Notes G
  | .up ⟨.turn c y, _⟩, v, _, n => n.turned c v.1.1 y
  | .gate _ a u out, _, r, n => if r.1.isSome then n.began (gateTies a u out) else n
  | _, _, _, n => n

def sheet (τ : ℕ → MoulinUnaided.Box.Party G → Ties) (F : ℕ → MoulinUnaided.Box.Run G → Prop) (c : ℕ) (x : MoulinUnaided.Box.Run G × Request G) : Book :=
  (univ : Finset Tn).toList.filterMap fun i => if i ∈ x.2.took then some ⟨c, i, x.1.of, x.1.row, x.2.A, x.2.mu, x.2.m,
    wTilde x.1.row x.2.A (τ x.2.run x.2.party i) (x.2.W i), decide (F c x.1 ∧ (x.2.picks i).isSome)⟩ else none
def cook (s : State G) (n : Notes G) (F : ℕ → MoulinUnaided.Box.Run G → Prop) : Book :=
  n.order.flatMap fun c => (s.led c).elim [] (sheet n.ties F c)
def judged (byMsg : Bool) (o : Plea × Notes G) (s : State G) : X Bool := FirmUp.verdict byMsg o.1 s (cook s o.2 o.2.counts)

def poolAfter : Then G → Option Pool | .serve _ _ p => some p | _ => none
def poolOf : Stage G → Option Pool
  | .entered _ p | .serving _ _ p => some p
  | .sums _ _ k | .coms _ _ k | .opens _ _ k => poolAfter k
  | _ => none
def Tied (τ : Ties) (x : Tn → Option Ready) : Prop := ∀ i, ∀ t ∈ x i, t.rows.test.tie = τ i
def Pooled (τ : Ties) (st : Stage G) : Prop := ∀ p ∈ poolOf st, Tied τ p.attempts
def Shaped (τ : Ties) (a : Request G) : Prop := match a.attempts with
  | .two ts => a.seen = a.start ∧ AtWave a.seen ∧ Tied τ ts ∧ ∀ i, (ts i).isSome ↔ i ∈ a.took
  | .three ts => (∃ y, a.seen = .two y :: a.start) ∧ ∀ i ∈ a.took, (ts i).isSome ↔ (a.picks i).isSome
  | .four ts => (∃ y y', a.seen = .three y' :: .two y :: a.start) ∧ ∀ i ∈ a.took, (ts i).isSome ↔ (a.picks i).isSome
  | .done => ¬ AtWave a.seen ∧ ¬ AtThree a.seen
def Turned (s : State G) (c : ℕ) : Prop := ∃ a ∈ s.requests[c]?, ∀ ts, a.attempts ≠ .two ts
structure Kept (s : State G) (n : Notes G) (F : ℕ → MoulinUnaided.Box.Run G → Prop) (l : Book) : Prop where
  runs : n.runs = s.runs.length
  pools : ∀ r j, Pooled (n.ties r j) (s.place r j).stage
  waves : ∀ a ∈ s.requests, a.run < s.runs.length ∧ Shaped (n.ties a.run a.party) a
  turned : ∀ c, c ∈ n.order ∨ (∃ u, F c u) → Turned s c
  book : l = cook s n F
def Began (τ : MoulinUnaided.Box.Party G → Ties) (s : State G) (r : Firsts G × State G) : Prop := r.1 = none ∧ r.2 = s ∨
  r.1.isSome ∧ ∃ u m, r.2.runs = s.runs ++ [u] ∧ r.2.requests = s.requests ∧ r.2.place = update s.place s.runs.length m ∧
    ∀ j, Pooled (τ j) (m j).stage
def Waits (s : State G) (u : MoulinUnaided.Box.Run G) (r : ℕ) (o : Option (MoulinUnaided.Box.Seen G × (Tn → Option Moulin.F))) (L : MoulinUnaided.Box.Seen G) : Prop :=
  (o = none → s.Tagged u.parties r L) ∧ ∀ p ∈ o, p.1 = L
def Shown (s : State G) : Prop := ∀ a ∈ s.requests, ∃ u ∈ s.runs[a.run]?, (a.out2 = none → s.Tagged u.parties a.run a.start) ∧
  match a.attempts with
  | .three _ => Waits s u a.run a.out3 a.seen
  | .four _ => Waits s u a.run a.out3 a.seen.tail ∧ Waits s u a.run a.out4 a.seen
  | _ => True
end Moulin.Proof.Real.Firm.Scribe
