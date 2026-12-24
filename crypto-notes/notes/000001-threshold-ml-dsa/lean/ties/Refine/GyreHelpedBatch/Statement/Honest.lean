import Refine.GyreHelpedBatch.Statement.Relay
/-! # An honest batch passes

All helpers follow `Statement/Engine` and the coordinator follows `Statement/Relay`. The claim is on these two specifications, which
`Follows`, `Prepares` and `Relays` tie to the crate call by call. It bounds no chance. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable (O : Oracles) {g : Geometry} {α : Type} (w : Fin g.M → Part g α)
/-- The messages that the coordinator makes of the replies `r`. -/
def relayed (r : Fin g.M → Bytes) (a : Fin g.M) : Bytes := ((relayBatch (fun i => if h : i < g.M then r ⟨i, h⟩ else []) g).getD []).getD a []
/-- The helpers with the messages that they get next. -/
abbrev Meeting (g : Geometry) := (Fin g.M → Helper g) × (Fin g.M → Bytes)
/-- One round of all helpers, and the coordinator's step. -/
def together (s : Meeting g) : Meeting g :=
  (fun a => ((s.1 a).round O (w a) (s.2 a)).2, relayed fun a => ((s.1 a).round O (w a) (s.2 a)).1.toOption.getD [])
/-- After some rounds all helpers have passed, or the coin that a helper draws next is one of the nodes `0, …, 32`. -/
def Passing (s : Meeting g) : Prop := ∃ n, let s' := (together O w)^[n] s
  (∀ a, (s'.1 a).stage = .passed) ∨
    ∃ a y t k, (s'.1 a).hear O (w a) (s'.2 a) = .ok y ∧ y.node O (w a) = .coin t k ∧ ∃ j : ℕ, j ≤ 32 ∧ y.coin O t = Ext.of (j : Fq)

/-- **An honest batch** of `B` groups, on pair keys that agree, within the cap on sharings and a rough bound on the pairs shown (two groups
meet it at each shape, and at most 2, 17 and 48 at 32, 4 and 1 lanes, where the cap admits 61 or 70). -/
def HonestPasses : Prop := ∀ O g, Valid g → ∀ (K : Fin g.M → Fin g.M → Bytes) kid task (seed : Fin g.M → Bytes) z (B : ℕ) (A : Mat),
  (∀ i j, K i j = K j i) → z.randoms = B * Circuit.size g.κ → z.covers = B * Circuit.shows g.κ → z.randoms + z.covers ≤ 2 ^ 24 →
  z.covers * (23 * g.κ + 23) ≤ 2 ^ 28 →
  Passing O (fun a => ⟨a, K a, kid, task, seed a, z, Circuit.groups (At g.κ (helperPt a)) B A⟩) (fun _ => .new g, fun _ => task)
end Refine.GyreHelpedBatch
