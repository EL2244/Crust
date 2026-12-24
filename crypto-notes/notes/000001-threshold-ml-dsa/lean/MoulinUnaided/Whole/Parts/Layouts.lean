import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Layout.Join
import MoulinUnaided.Whole.Commit.IdealToss
/-! # The rules, the relay and the call profile around the final check
This module defines `rules`, the rules of the game that runs the engine's steps, the protocol's programs and
the steps after the final check, under a cap nb on the runs at honest parties. That game draws tosses from
the parties' pieces and from the oracle G. The adversary acts as the coordinator and holds the parties of C.
Channels, digests, session identifiers, the lattice commitment, tags, encryptions to one receiver, pads,
pairwise keys, the keys of draws, and the readings of G's streams for tosses are ideal. The tosses
themselves are not ideal here.

The ideal preprocessing F_prep is not part of this game. A simulator supplies the calls of F_prep, and
`relay` writes them as calls of the game with F_prep.

`Profiles` states how the simulator and the relay read calls of oracles and caps the calls that each of
their steps makes below. -/
open MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Rules Act Move Code After Point Val Reader Opened plain simulator)
open Common (Layer Gains Nothing Sends onBelow)
open Moulin.Proof.Box (X)
variable (G : Setup) (nb : ℕ) {α : Type}

/-- The rules of the game. `nb` caps the runs at honest parties, and the layouts are those of section 5.3 of the engine's specification (specs/moulin-unaided-engine.md) for the
parameter row of the committee that each task writes for or signs under. -/
def rules : Rules (eng G) := ⟨nb, layoutOf placing G.cls⟩
def relay : Layer Unit (Ask.Reply (G := G)) α Unit (Call.Reply (G := G)) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first _ := pure ((), ())
  host x u := (·, u) <$> (Join.translate x).via fun y => call (Sum.inl y)
  last a _ := pure a
variable {G}

def Profiles : Prop := ∀ (G : Setup) nb (α : Type), let S := simulator (F := face G) (α := α) (rules G nb)
  (∃ ans, S.Reads (Move.isOra Ask.isOra) Ask.isOra (fun _ => ()) ans id) ∧
  S.Steps (Move.isOra Ask.isOra) (Sum.elim Ask.isOra fun _ => true) (fun _ => True) 0 ∧
  S.Steps (Move.isOra Ask.isOra) (onBelow (!Ask.isOra ·)) (fun _ => True) 1 ∧
  (∃ ans, (relay G (α := α)).Reads Ask.isOra Call.isOra (fun _ => ()) ans id) ∧
  (relay G (α := α)).Steps Ask.isOra (Sum.elim Call.isOra fun _ => true) (fun _ => True) 0 ∧
  (relay G (α := α)).Steps Ask.isOra (onBelow (!Call.isOra ·)) (fun _ => True) 1
end MoulinUnaided.Whole.Parts.Layouts
