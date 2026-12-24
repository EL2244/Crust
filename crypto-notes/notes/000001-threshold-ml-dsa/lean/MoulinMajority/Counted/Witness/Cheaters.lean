import MoulinMajority.Counted.Cheaters
import MoulinMajority.Counted.Witness.Library
/-! # Witnesses for the replies of cheaters and for searches -/
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Cheaters.Witness
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
open Cost.Data (code)
open MoulinMajority.OnBytes (Aim)
open MoulinMajority.Counted (Caps)
open MoulinMajority.Counted.Witness (Hyps Opens Inj)

/-- The hypotheses and the counts are met together, with a search and a pair that meets Near. -/
def Figure : Prop := ∃ (G : Setup) (k : Kit G) (D : _root_.Cost.Val → PMF ℤ), G.maxRuns = 2 ^ 64 ∧ G.maxKeys = 2 ^ 23 ∧ G.maxBatches = 2 ^ 64 ∧ G.maxAttempts = 2 ^ 60 ∧
  G.n = 3 ∧ #(G.members 0 ∩ G.corrupt) = 1 ∧ k.m = 2 ^ 39 ∧ OnBytes.Caps k (2 ^ 73) ∧ Nonempty (Search G) ∧
  (∃ e : Finset (Party G), #e = 2 ∧ Near [e]) ∧ ∀ B < 2 ^ 255, Hyps k D ⟨2 ^ 73, B, 1 / 2 ^ 1000⟩
/-- A list that meets Near lies on at most 128 parties. -/
def Few : Prop := ∀ G : Setup, G.Ok → ∀ l : List (Finset (Party G)), Near l → #(l.foldr (· ∪ ·) ∅) ≤ 128
/-- Each code is one to one. -/
def Apart : Prop := ∀ G : Setup, (Inj (Call G) ∧ (∀ u : Call G, Inj (Reply u)) ∧ Inj Aim) ∧
  (Inj (ℕ × List (Finset (Party G)) × ℤ) ∧ Inj (Option (Finset (Party G)))) ∧
  Inj (ℕ × Finset (Party G) × List (Finset (Party G))) ∧ Inj (List (Finset (Party G)))
end MoulinMajority.Counted.Cheaters.Witness
