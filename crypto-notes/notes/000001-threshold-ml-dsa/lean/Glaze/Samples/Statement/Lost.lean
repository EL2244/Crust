import Glaze.Samples.Statement

/-!
# Commitments by one sample: lost marks

This file holds Lemma X7 (b) of proofs/glaze-lasting-samples.md, on what a corrupt prover gains if its first `F` failed tests leave no mark, and a sharper count.

What the model takes and leaves. The list in the file on lines, claims and digits holds, but that a failure marks at once.
* The game is on one pair, under static corruption. The digits of other pairs are coins that are independent of the digits
  of this pair. The number of pairs (`2^17.2` at 17 of 25 and `2^10` set-ups) is a further factor, which no claim here holds.
  `F` is fixed ahead and counts over the whole life of the digits. Both bounds are void from `F = 8` on, and all figures lie far under the 192-bit level.
* The strategy sees each verdict, and it is not told more at a failure.
* The game stops with no abort at a message whose columns all fit, if one of its claims passes at over `2^120` vectors of
  `G`, as this message narrows it, but not at every one. No claim bounds the chance of the stop. Lemmas LT3 to LT5 of proofs/glaze-lasting-steps.md charge it to the
  events of Lemmas X1 (b) and X5, on two premises. The set of a claim is the set at which a check of Lemma X6 passes, with
  `D ≤ 32`, so by `AllOrFewClaim` the claim reads a place that is not straight. And each place that a claim reads lies in the
  column test of this message or of one that passed. `LossyPassedClaim` gives the premises on `G` of `ColumnClaim` at a
  stop, if the sets of the tested message hold only digits that meet its sums.
* A polynomial claim that passes at every vector need not be true. If it and the samples that it reads are fixed before the weights, its places
  and masks are straight on `G`, and `G` holds over `32 D` vectors, it is true off the event of Lemma X6 (b), of chance at most `P^-5` for each draw. While `G` holds over `2^120`
  vectors, such a claim meets no abort and no stop.
-/

noncomputable section

namespace Glaze.Samples

open Finset
open Glaze.Lasting (chance)
open scoped Classical

/-- **All or few.** On straight places a linear claim, true or false and with any sum, passes at every vector of `G` or at
`2^88 + 1` at most. The check of polynomials of degree at most `D`, under any weights and coefficients, passes at every vector
or at `32 D` at most. -/
def AllOrFewClaim : Prop :=
  (∀ (V : ℕ) (a : Fin V → Place Q) (θ : Fin V → Column → ℝ) (G : Column → Finset Digit) (γ : Fin V → ZMod Q) (ρ y : ZMod Q),
    (∀ v, ∃ w, (a v).Straight (θ v) G w) →
    let pass := (Fintype.piFinset G).filter fun Δ =>
      ∑ v, γ v * joinQ (fun c => (a v).key (θ v c) (Δ c)) - joinQ (fun c => dig (Δ c)) * ρ = y
    pass = Fintype.piFinset G ∨ pass.card ≤ 2 ^ 88 + 1) ∧
  ∀ (V n D : ℕ) (a : Fin V → Place P) (f : Fin n → MvPolynomial (Fin V) (ZMod P)) (χ : Fin n → K) (θ : Fin V → Column → ℝ)
    (a' : Fin (D - 1) → Fin 5 → Place P) (θ' : Fin (D - 1) → Fin 5 → Column → ℝ) (G : Column → Finset Digit) (U : Fin D → K),
    (∀ l, (f l).totalDegree ≤ D) → (∀ v, ∃ w, (a v).Straight (θ v) G w) → (∀ s i, ∃ μ, (a' s i).Straight (θ' s i) G μ) →
    let pass := (Fintype.piFinset G).filter fun Δ =>
      side D f χ (joinK fun c => dig (Δ c)) (fun v => joinK fun c => (a v).key (θ v c) (Δ c))
        (fun s i => joinK fun c => (a' s i).key (θ' s i c) (Δ c)) = ∑ e, U e * (joinK fun c => dig (Δ c)) ^ e.val
    pass = Fintype.piFinset G ∨ pass.card ≤ 32 * D

/-- The verdicts so far (newest first), the sets `G`, and whether the game has aborted or stopped. -/
structure Lossy where
  verdicts : List Bool
  G : Column → Finset Digit
  abort : Prop
  stop : Prop

/-- No verdict, all digits fit, no abort and no stop. -/
def Lossy.start : Lossy := ⟨[], fun _ => univ, False, False⟩

/-- One message against the digits `Δ`. After a stop, or after more than `F` failures, nothing is tested. If all columns
fit and a claim passes at neither few vectors nor every one, the game stops. A pass narrows `G` and aborts as in the game
with marks, and a failure leaves `G` as it is. -/
def Lossy.step (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (s : Lossy) : Lossy :=
  let m := plan s.verdicts
  let G := fun c => s.G c ∩ m.column c
  if s.stop ∨ F < s.verdicts.count false then s
  else if (∀ c, Δ c ∈ m.column c) ∧ ∃ C ∈ m.claims, 2 ^ 120 < (Fintype.piFinset G ∩ C).card ∧ ¬ Fintype.piFinset G ⊆ C then
    ⟨s.verdicts, s.G, s.abort, True⟩
  else if (∀ c, Δ c ∈ m.column c) ∧ ∀ C ∈ m.claims, Δ ∈ C then
    ⟨true :: s.verdicts, G, s.abort ∨ ∏ c, (G c).card ≤ 2 ^ 120 ∨ ∃ C ∈ m.claims, (Fintype.piFinset G ∩ C).card ≤ 2 ^ 120, False⟩
  else ⟨false :: s.verdicts, s.G, s.abort, False⟩

/-- The bound `(F + 2) (1 - a)^-F 2^(-a (100 - 11 F))`. -/
def lostBound (F : ℕ) (a : ℝ) : ℝ := (F + 2) / (1 - a) ^ F * 2 ^ (-a * (100 - 11 * F))

/-- **Lemma X7 (b).** If `F` failed tests leave no mark, the game ever aborts with chance at most this bound, for each
`0 < a < 1`. Some `a` gives at most `2^-80` at `F = 1` and `2^-63.6` at `F = 2`. From `F = 8` on the bound is over 1. -/
def LostClaim : Prop :=
  (∀ (F : ℕ) (a : ℝ) (plan : List Bool → Message Unit), 0 < a → a < 1 →
    chance (fun Δ : Column → Digit => ∃ t, ((Lossy.step F plan Δ)^[t] Lossy.start).abort) ≤ lostBound F a) ∧
  (∃ a, 0 < a ∧ a < 1 ∧ lostBound 1 a ≤ 2 ^ (-80 : ℝ)) ∧ (∃ a, 0 < a ∧ a < 1 ∧ lostBound 2 a ≤ 2 ^ (-63.6 : ℝ)) ∧
  ∀ F a, 8 ≤ F → 0 < a → a < 1 → 1 < lostBound F a

/-- **A count.** A pass with no abort that could have failed takes a digit out of `G`. So `C(40961 + F, F)` strings of verdicts at
most end in an abort, each on `2^120` vectors at most. This gives at most `2^-84.6` at `F = 1` and `2^-70.3` at `F = 2`, and over 1
from `F = 8` on. -/
def CountedClaim : Prop :=
  (∀ (F : ℕ) (plan : List Bool → Message Unit),
    chance (fun Δ : Column → Digit => ∃ t, ((Lossy.step F plan Δ)^[t] Lossy.start).abort) ≤
      ((40961 + F).choose F : ℕ) / 2 ^ 100) ∧
  (((40961 + 1).choose 1 : ℕ) / 2 ^ 100 : ℝ) ≤ 2 ^ (-84.6 : ℝ) ∧ (((40961 + 2).choose 2 : ℕ) / 2 ^ 100 : ℝ) ≤ 2 ^ (-70.3 : ℝ) ∧
  ∀ F, 8 ≤ F → 2 ^ 100 < (40961 + F).choose F

/-- **After a pass or a stop.** In a play the digits lie in `G`, and the sets `G` only shrink. At a new stop all columns fit,
and the narrowed sets hold over `2^120` vectors. After a pass `G` lies in the sets of the message. If there is no abort, it holds
over `2^120` vectors, and each claim of the message passes at every one. -/
def LossyPassedClaim : Prop :=
  ∀ (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (t : ℕ),
    let s := (Lossy.step F plan Δ)^[t] Lossy.start
    let m := plan s.verdicts
    let s' := Lossy.step F plan Δ s
    (∀ c, Δ c ∈ s.G c ∧ s'.G c ⊆ s.G c) ∧
    (¬ s.stop → s'.stop → (∀ c, Δ c ∈ m.column c) ∧ 2 ^ 120 < ∏ c, (s.G c ∩ m.column c).card) ∧
    (s'.verdicts = true :: s.verdicts → (∀ c, s'.G c ⊆ m.column c) ∧
      (¬ s'.abort → 2 ^ 120 < ∏ c, (s'.G c).card ∧ ∀ C ∈ m.claims, Fintype.piFinset s'.G ⊆ C))

end Glaze.Samples

end
