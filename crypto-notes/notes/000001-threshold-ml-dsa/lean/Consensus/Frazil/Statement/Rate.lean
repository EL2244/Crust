import Mathlib
/-! # The count for a coordinator

A place keeps a count for coordinator i by the rule `step`, and i keeps its own by the same rule and starts a batch only if its count less a margin covers it. A log lists the acts of one of
them in their order, each with its time. Heights and requests are named by numbers. Both logs start when the count
starts and hold no restart. Requests may reach the place in any order, or not at all. A request that another test
refuses leaves the count as it is, so the log without it is again a log. That each request under i comes from i, and
that nothing else touches the count, the logs take as given. -/
noncomputable section
namespace Consensus.Frazil.Rate
open Classical

/-- A final height of i above the turn into its term, or the request of a batch. -/
inductive Act | gain (height : ℕ) | batch (request : ℕ)
  deriving DecidableEq
abbrev Log := List (ℝ × Act)
/-- The gain g, the cap g₀, the size of each request, the lag τ, the deadline δ, and the number m of heights of i that its
place can see within τ + δ. -/
structure Sizes where
  (g g₀ τ δ : ℝ) (m : ℕ) (size : ℕ → ℝ)
def Sizes.Ok (z : Sizes) : Prop := 0 ≤ z.g ∧ 0 ≤ z.τ ∧ 0 ≤ z.δ ∧ ∀ r, 0 ≤ z.size r

variable (z : Sizes)
/-- The rule: the count gains g and never passes g₀, and a request is tested and lowers it in one act. -/
def step (c : ℝ) : Act → ℝ
  | .gain _ => min z.g₀ (c + z.g)
  | .batch r => if z.size r ≤ c then c - z.size r else c
def count (l : Log) : ℝ := l.foldl (fun c x => step z c x.2) z.g₀
/-- At each request of the log, the count less the margin covers the size. -/
def Covers (margin : ℝ) (l : Log) : Prop :=
  ∀ before t r after, l = before ++ (t, .batch r) :: after → z.size r ≤ count z before - margin

/-- The logs of the coordinator and of the place. Each is in the order of time and holds an act once. The place takes a
request within δ of its sending. It sees each height within τ of the place of i, unless its log ends before then. -/
structure Timely (lead place : Log) : Prop where
  ordered : lead.Pairwise (·.1 ≤ ·.1) ∧ place.Pairwise (·.1 ≤ ·.1)
  once : (lead.map (·.2)).Nodup ∧ (place.map (·.2)).Nodup
  sent : ∀ v r, (v, .batch r) ∈ place → ∃ u, (u, .batch r) ∈ lead ∧ u ≤ v ∧ v ≤ u + z.δ
  seen : ∀ t h, (t, .gain h) ∈ lead → (∀ s, (s, .gain h) ∈ place → |s - t| ≤ z.τ) ∧
    ((∃ s, (s, .gain h) ∈ place) ∨ ∀ x ∈ place, x.1 ≤ t + z.τ)

/-- **The count covers each batch.** If the place of i sees two heights of i more than τ + δ apart, and i keeps the margin 2g, the count of the
place covers each batch that i starts. -/
def One : Prop := ∀ (z : Sizes) (lead place : Log), z.Ok → Timely z lead place →
  (∀ t h t' h', (t, .gain h) ∈ lead → (t', .gain h') ∈ lead → h ≠ h' → z.τ + z.δ < |t - t'|) →
  Covers z (2 * z.g) lead → Covers z 0 place

/-- The gains of a log from time a to time a + τ + δ. -/
def window (l : Log) (a : ℝ) : ℕ := l.countP fun x => (∃ h, x.2 = .gain h) ∧ a ≤ x.1 ∧ x.1 ≤ a + z.τ + z.δ
/-- **The same with m heights** within τ + δ and the margin 2mg. -/
def Many : Prop := ∀ (z : Sizes) (lead place : Log), z.Ok → Timely z lead place → (∀ a, window z lead a ≤ z.m) →
  Covers z (2 * z.m * z.g) lead → Covers z 0 place

/-- **Values of m,** under one reading that consensus does not give:
blocks are evenly spaced, so height h is final at the time h / 7.5 s, and the place of i sees it at most τ = 0.5 s later.
With δ = 0.5 s, line i of N then sees at most ⌊11 / N⌋ + 1 heights of its own within τ + δ: one from N = 12 on, two from
six to eleven, and three among four or five. Faster blocks, or finality that comes in bursts, need a larger m. -/
def Table : Prop := ∀ (z : Sizes) (N i : ℕ) (lead : Log), 0 < N → z.τ = 0.5 → z.δ = 0.5 → (lead.map (·.2)).Nodup →
  (∀ t h, (t, .gain h) ∈ lead → h % N = i ∧ h / 7.5 ≤ t ∧ t ≤ h / 7.5 + z.τ) → ∀ a, window z lead a ≤ 11 / N + 1

end Consensus.Frazil.Rate
