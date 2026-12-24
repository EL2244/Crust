import Graupel.Proof.Top.MirRel
/-! # Graupel: both games at one family of tables, and the relation between their states -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
namespace Ground
variable (G : Ground F T N C)
/-- The table of the ideal game. -/
def cells : (c : Cell) → c.Ans | .inl z => G.ora z | .inr c => G.cell c
def leftGame := (ideal F T N .opened C true).fix G.cells
def rightGame := G.low.beneath.under (toWide F T N C) G.side
/-- What the first step fixes: the shares below, no list of weights, and short rows. -/
structure Dealt : Prop where
  (sound : G.Sound) (lists : G.store.1.lists = 0) (short : (rosters E T N C).Short G.keys G.low.T)
/-- The entry e of the list of signing runs below stands for a step W1 in the log. -/
def Logged (events : List (Event (scheme F T N))) (l : Seen E) (e : Party × Wide.Content (setup E T N C)) : Prop :=
  let rid := e.2.rid (links F T N C); let view := (links F T N C).hash (e.2.requestIn (links F T N C))
  ∃ t msg run o k, Event.step (S := scheme F T N) e.1 run (.inl (.sign ⟨⟨G.table.pk, committee T N⟩, t.signers, msg, .inr (rid, e.2.tries)⟩))
    (Output.openers view o k) [.release view] ∈ events ∧ e.2.mu = G.mu msg ∧ G.Batched l t rid e.2.toFixed ∧ Takes T N t
/-- A party outside the committee starts nothing. -/
def _root_.Graupel.Mirror.Outside (N : ℕ) (i : Party) (s : State E) : Prop :=
  N ≤ i.val ∧ s.secrets.id = i ∧ s.secrets.N = N ∧ (∀ r, s.run r = .idle) ∧ ∀ rid, s.batch rid = none
/-- The ideal game is in the state c with the list l, the layer in the state H, and the game below in the state w. -/
structure Rel (c : Config (scheme F T N)) (l : Seen E) (H : Holding F T N) (w : Under E T N C) : Prop where
  log : H.log = c.log
  pub : c.log.pub = G.table
  corrupt : ∀ i : Party, c.log.Corrupt i ↔ i ∈ C
  noted : ∀ i r x o n, Event.step i r x o n ∈ c.log.events → n = notes o
  once : ∀ i r t t', c.log.Started i r t → c.log.Started i r t' → t = t'
  released : ∀ i r x o n y, Event.step i r x o n ∈ c.log.events → .release y ∈ n → ∃ q, x = .inl (.sign q) ∧ i ∈ q.signers
  count : (attempts F T N c.log).ncard ≤ 2 ^ 60
  next : w.mem.next ≤ blocks F T N c.log
  global : G.Global l w
  members : ∀ i : Party, i ∉ C → H.state i = State.bare (c.state i) ∧
    (G.Member l w i (c.state i) (H.numbers i) ∨ Outside N i (c.state i))
  logged : ∀ e ∈ w.mem.log, G.Logged c.log.events l e
end Ground
end Graupel.Mirror
