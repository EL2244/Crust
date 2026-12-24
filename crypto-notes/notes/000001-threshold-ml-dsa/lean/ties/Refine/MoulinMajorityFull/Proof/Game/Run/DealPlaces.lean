import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinMajorityFull.Proof.Game.Run.Tab
import Shared.Gauss.Hints.HintRing
import MoulinMajority.Model.Bytes.Encoding
open MoulinMajority.Check MoulinMajority.Packed
namespace MoulinMajority.Exec
open Finset Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

def turn (l : List α) (f : List α → β) : Array β := tab' l.length fun a => f (l.rotate a)
def turnAt (a : Array β) (d : β) (g : ℕ) : β := a.getD (g % a.size) d
theorem turnAt_turn (l : List α) (f : List α → β) (g : ℕ) : turnAt (turn l f) (f []) g = f (l.rotate g) := by
  unfold turnAt turn
  rcases Nat.eq_zero_or_pos l.length with h | h
  · rw [List.length_eq_zero_iff.1 h]; simp [tab']
  · have : g % l.length < l.length := Nat.mod_lt _ h
    simp [tab', Array.getD, this, List.rotate_mod]
variable (t : Task G)
def openOn (b : Bool) (r : List (Party G)) : List (Party G) := r.take ((holders t b).length - degree t b - 1)
def toldOn (b : Bool) (i : Party G) (r : List (Party G)) : List (Party G) := let O := openOn t b r
  if i ∉ holders t b then O else if i ∈ O then O.erase i else O.tail
theorem toldOn_eq (b : Bool) (i : Party G) (g : ℕ) : toldOn t b i ((holders t b).rotate g) = toldParties t b i g := by
  unfold toldOn toldParties openOn openParties; congr
def toldMarks (b : Bool) (i j : Party G) : Array Bool := turn (holders t b) fun r => decide (j ∈ toldOn t b i r)
theorem toldMarks_at (b : Bool) (i j : Party G) (g : ℕ) : turnAt (toldMarks t b i j) false g = decide (j ∈ toldParties t b i g) := by
  have e : (false : Bool) = decide (j ∈ toldOn t b i []) := by unfold toldOn openOn; split_ifs <;> simp
  rw [toldMarks, e, turnAt_turn _ fun r => decide (j ∈ toldOn t b i r), toldOn_eq]

def toldAtC (i : Party G) (x : Bool × Bool × ℕ) : List (Party G × ℕ) := let D := List.range (ceilDiv x.2.2 (Packed.width t))
  (holders t x.1).flatMap fun j => let m := toldMarks t x.1 i j; (D.filter (turnAt m false)).map (j, ·)
def toldLen (i : Party G) (x : Bool × Bool × ℕ) : ℕ := let D := List.range (ceilDiv x.2.2 (Packed.width t))
  ((holders t x.1).map fun j => let m := toldMarks t x.1 i j; D.countP (turnAt m false)).sum
theorem toldAtC_eq (i : Party G) (x : Bool × Bool × ℕ) : toldAtC t i x = toldAt t i x := by
  unfold toldAtC toldAt
  refine congrArg (List.flatMap · _) (funext fun j => congrArg _ (List.filter_congr fun g _ => ?_))
  rw [toldMarks_at]
theorem toldLen_eq (i : Party G) (x : Bool × Bool × ℕ) : toldLen t i x = (toldAt t i x).length := by
  rw [← toldAtC_eq, toldLen, toldAtC, List.length_flatMap]
  simp only [List.length_map, List.countP_eq_length_filter]

end MoulinMajority.Exec
