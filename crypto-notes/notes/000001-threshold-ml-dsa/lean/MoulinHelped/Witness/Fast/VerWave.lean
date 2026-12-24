import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.Fast.ShortKeeper
import MoulinHelped.Witness.Runs.HandNfZ
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem lookup_mem {α β : Type} [DecidableEq α] : ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (x, y) :: l, a, b, h => by
    by_cases e : a = x
    · subst e; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · simp only [List.lookup, show (a == x) = false from beq_false_of_ne e] at h; exact List.mem_cons_of_mem _ (lookup_mem h)

theorem padsAt_zero {s : State G} (hpad : ∀ v ∈ s.fast.pads, v.2 = 0) (d : Transcript G) : padsAt s d = 0 := by
  unfold padsAt
  cases h : s.fast.pads.lookup d with
  | none => funext j; simp [padOver, Witness.nth_zero']
  | some v => exact hpad _ (lookup_mem h)

theorem formed_zero {s : State G} (hpad : ∀ v ∈ s.fast.pads, v.2 = 0) (a : OnlineRun G) (f : Outgoing G OutputShares)
    (hb : (f.body (additiveShares a.transcript.task a.party a.own.2)).sum = 0) : formedAt s a f 0 = 0 := by
  simp only [formedAt, hb, padsAt_zero hpad, Pi.zero_apply, add_zero]

theorem briefed_pads {s : State G} (hpad : ∀ v ∈ s.fast.pads, v.2 = 0) (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) k x :
    ∀ v ∈ (briefed s c a f k x).fast.pads, v.2 = 0 := by
  intro v hv
  simp only [briefed, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact padsAt_zero hpad _
  · exact hpad v hv

theorem shares_zero (t : Task G) (i : Party G) {o : OutputShares} {x : Output} (h : o x = 0) : additiveShares t i o x = 0 := by
  unfold additiveShares; split_ifs <;> simp [h]
end MoulinHelped.Fast.Witness
