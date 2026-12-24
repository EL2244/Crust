import MoulinHelped.Adaptive.Proof.WrapBase
import MoulinHelped.Adaptive.Proof.WrapOnline
/-! # A pass of the commit point: terms -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

/-- The run a after the reply on which it passes. -/
def passed (F : Finset (Party G)) (a : PrepRun G) (r : Broadcast G) (p : Private G) (κ : PrepResult G) : PrepRun G :=
  { @heard (Bad.of F) G a r p a.own.2 with result := some κ }
/-- The state in which run c is a and session I counts as passed. -/
def marked (w : World G) (c : ℕ) (a : PrepRun G) (I : SessionId G) : World G :=
  { w with runs := w.runs.set c a, committed := if (w.committed.lookup I).isSome then w.committed else w.committed ++ [(I, 0)] }
/-- Run c, which is a, passes in session I on the reply r. -/
structure Passing (z : Stand G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) : Prop where
  sane : z.Sane
  run : z.w.runs[c]? = some a
  hears : hearsAt z c r p = some (.inr (.done κ))
  long : 2 ≤ a.transcript.past.length
  sid : a.transcript.sid = some I
  after : Stand.Sane { z with w := marked z.w c (passed z.fallen a r p κ) I }
/-- The static game holds an entry of the session, and that of run c waits if its party lies outside C. -/
structure Ready (C F : Finset (Party G)) (w w' : World G) (slots : List ℕ) (h : Held G) (c : ℕ) (a : PrepRun G) : Prop where
  near : Near C F w w' slots
  buffer : Buffer C w w' slots h
  mine : a.party ∉ C → c ∈ slots ∧ slots.idxOf c ∉ h.used ∧ ∀ a' ∈ w'.runs[c]?, ownAt C w' a' = ownAt F w a
end MoulinHelped.Adaptive.Wrap
