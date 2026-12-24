import HelpedWhiteout.Statement.Book
/-! # The ledger's rules are needed, and its premises can be met and are tight: the claims -/
noncomputable section
namespace HelpedWhiteout.Book
open Finset
variable {n : ℕ}

/-- All rules but one. -/
def off (r : Rule) : Rule → Bool := fun x => decide (x ≠ r)
/-- **The rules are needed.** Without the comparison at a write, or without the rule that no request listed a nonce before it was drawn,
the rules of an operator do not give the premise on disks. Without any other rule the count fails under the premise. Without two
digests for two requests, or without true tags, a party can also be sure of a batch that is not dealt. The rule `stored` has no control:
it doubles the test of Close, by which only signers report. -/
def Controls : Prop :=
  (∀ r ∉ [Rule.compare, .unlisted, .stored], ¬ Counts (off r)) ∧ ¬ Shares (off .compare) ∧ ¬ Shares (off .unlisted) ∧
    ¬ Knows (off .apart) ∧ ¬ Knows (off .helpers)

/-- A history with numbers for digests and one root. -/
abbrev History (n : ℕ) := List (Event n ℕ Unit Unit Unit)
/-- Parties `0` to `n`, of which the last is corrupt, with `T = 2`, `f = 1`, batches of at most two places and the unit 1. -/
def board (n m E cap : ℕ) : Board (n + 1) := ⟨2, 1, m, 2, E, cap, 1, {Fin.last n}⟩
section
variable (B : Board n)
/-- The board is sound, and a run with all rules ends in a history with the property. -/
def Runs (P : History n → Prop) : Prop := B.Sound ∧ ∃ s, Reach B all s ∧ P s.log
variable (l : History n)
/-- There are `c` dealt batches. -/
def Batches (c : ℕ) : Prop := ∃ A : Finset (Batch n ℕ Unit), #A = c ∧ ∀ b ∈ A, Dealt B l b
/-- Complete requests were answered, and the loads of their challenges, as `Within` counts them, sum to the limit. -/
def Fills : Prop := ∃ (F : Finset (Request n ℕ Unit)) (w : Request n ℕ Unit → ℕ),
  (∀ rq ∈ F, Complete B l rq ∧ ∃ i, .answered i rq (fun _ => w rq) ∈ l) ∧ (∀ rq, w rq ≤ B.E) ∧
    (∀ i rq e, .answered i rq e ∈ l → w rq ≤ e ()) ∧ ∑ rq ∈ F, w rq = B.cap
/-- The disk of `j` lost a state: of two states that it wrote in Deals, neither descends from the other. -/
def Forked (j : Fin n) : Prop := ∃ b sv o b' sv' o', .dealt j b sv o ∈ l ∧ .dealt j b' sv' o' ∈ l ∧ ¬ sv <:+ sv' ∧ ¬ sv' <:+ sv
end

/-- The limit is reached. Two batches reserve the peak 2 each under the limit 3, so the first is settled at its load 1. -/
def Full : Prop := let B := board 2 3 2 3
  Runs B fun l => Lined B l ∧ Batches B l 2 ∧ Fills B l
/-- Both honest disks lose a state, one after the other. The rule of recovery holds at `g = 1`, where `n + f + g < 2 m`, and the other rule does not.
Three batches are dealt, and they fill the limit. -/
def Recovered : Prop := let B := board 2 3 1 3
  3 + B.f + 1 < 2 * B.m ∧ Runs B fun l => Recovers B l 1 ∧ ¬ Steady B l 1 ∧ Forked l 0 ∧ Forked l 1 ∧ Batches B l 3 ∧ Fills B l
/-- At `n + f < 2 m`, where steady disks give the premise, one disk is set back. The premise fails and the limit is passed. -/
def SetBack : Prop := let B := board 3 3 1 1
  4 + B.f < 2 * B.m ∧ Runs B fun l => (∀ j, .restore j ∈ l ↔ j = 1) ∧ ¬ Lined B l ∧ ¬ Within B l
/-- At `2 m = n + f + g` both rules of an operator hold and the limit is passed, for `g = 0` and `g = 1`. -/
def Even : Prop := ∀ g ≤ 1, let B := board (2 + g) (2 + g) 1 1
  2 + g + 1 + B.f + g = 2 * B.m ∧ Runs B fun l => Steady B l g ∧ Recovers B l g ∧ ¬ Within B l
open Classical in
/-- At `n + f + g < 2 m` at most `g = 1` party recovers at any time, but an old process deals, and the limit is passed. -/
def Old : Prop := let B := board 2 3 1 1
  3 + B.f + 1 < 2 * B.m ∧ Runs B fun l => (∀ l', l' <:+ l → #{j | j ∉ B.C ∧ Recovering B l' j} ≤ 1) ∧ ¬ Within B l
/-- **The premises can be met, and they are tight.** -/
def Tight : Prop := Full ∧ Recovered ∧ SetBack ∧ Even ∧ Old
end HelpedWhiteout.Book
