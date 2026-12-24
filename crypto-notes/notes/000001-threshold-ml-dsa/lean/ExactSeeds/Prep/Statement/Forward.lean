import ExactSeeds.Statement.Redraw
/-! # The openings of a batch as a function of its residues

A simulator that plays a batch on values of its own draws the residues of all lines, and computes from them what opens. This file
writes that function out. It makes no draw and no search. The coins of the rule of `Statement.Rounds` are a conditional draw, and
`Statement.Redraw` has a second rule that draws them line by line. The last claim compares the two. No claim counts steps. -/
noncomputable section
namespace ExactSeeds.Prep
open Classical Finset Function Batch Lines
open Common hiding shown
open scoped BigOperators

variable {N : ℕ} {B : Batch.Program N}
/-- What opens on the residues `ξ`: the tops of nonce lines and of digits, the differences, the sums `ϑ` of a place and a digit, and
the sums of gates. -/
def opensOn (s : Start B) (ξ : Residues) : Opened :=
  let o : Opened := { Opened.blank with
    top := fun l => if l < B.lines s.r then window B.k (ξ.nonce l) else 0
    digit := fun u l => if l < B.digits s.r u then shown u.bits ((ξ.digit u l).val + 3) else none }
  let summand (g : ℕ) (k : Fin (6 * 256)) := update (s.known.summand g k) (s.known.lacks g k) (ξ.hidden g k)
  { o with
    diff := fun a => if a < s.r.attempts.length then
      fun k => 4190208 - 16 * s.A.app (modq (nonceAt s o ξ.nonce a)) k - ξ.round a k else 0
    theta := fun u i j => (digitAt B s.r o.digit u i j).map fun l =>
      placeAt s o ξ.nonce u i j ^^^ ((ξ.digit u l).val + 3) % 2 ^ u.bits
    sum := fun g => if g < s.r.gates then fun k => ∑ d, ((summand g k (some d)).val : Fq) - ξ.drawn g k else 0 }

/-- **The function gives the openings.** Each run of a sound program with true ties opens these values. On uniform residues they
have the distribution `openings`, whatever the carried parts are. -/
def Forward : Prop := ∀ (N : ℕ) (B : Batch.Program N) (s : Start B), B.Sound →
  (∀ ξ T, (∀ F, Run.True ⟨s, ξ, T⟩ F) → Run.opened ⟨s, ξ, T⟩ = opensOn s ξ) ∧ (draw B s.r).map (opensOn s) = openings B s.r
/-- **The coins can be drawn line by line,** for openings that this function can give, and for new parts and hidden summands that
the preparation can draw. -/
def CoinsWritten : Prop := ∀ (N : ℕ) (B : Batch.Program N) (Δ : Dealing B) (z : Note Δ) (o : Opened) (m : Made), B.Sound →
  o ∈ (openings B z.r).support → (∃ ζ, (m.kept, m.fresh, m.gates, ζ) ∈ (ideal B z.r).support) →
  Δ.rule.coins (z, o) m = Δ.written.coins (z, o) m
end ExactSeeds.Prep
