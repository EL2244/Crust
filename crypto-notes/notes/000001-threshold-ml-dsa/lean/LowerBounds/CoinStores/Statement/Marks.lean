import Mathlib

/-!
# Checks on punctured seeds need a mark

In each *column* a prover holds one seed for each digit, and the verifier holds all seeds but the one with the secret
number `Δ`. `ColumnClaim` says what one column tests, and `SessionClaim` that a test of all columns is a move in a game of
verdicts. The other claims are on this game.

What the model takes and leaves.
* The set-up is ideal: the verifier's seeds are the prover's, whatever its digit. Digits are uniform and independent,
  from `K` values (`K = 2^k`), and the prover sees them through verdicts alone.
* Each column is tested apart. A hash on the list of all tags is read as this list, and weights that a toss gives lie in
  the residues `r`. The upper bound is false for a verifier that adds up the equations of several columns.
* There is one prover and one key. Sessions run one after another, `F` counts refusals that show, and no restore undoes
  the count.
* A prover has no coins. One with coins is a mixture of these, so the upper bound holds for it too.
* A replaced seed fails unless it is the missing one or its new stream gives the same residue (`ColumnClaim`). In the
  second case the column is not altered.
* Not in Lean: the chance that a toss cancels false values or that a hash collides, verdicts that forgive some columns or
  test a random part of them, and why a false claim in a given protocol takes `d` columns.
-/

noncomputable section

namespace LowerBounds.CoinStores

open Finset
open scoped Classical

/-- The chance of an event under the uniform distribution. -/
def chance {α : Type} [Fintype α] (E : α → Prop) : ℝ := (univ.filter E).card / Fintype.card α

/-- The mean of a function under the uniform distribution. -/
def average {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

/-! ## One column -/

/-- Under a label, seed `x` gives the residue `r x`, and `ι x` is the number of the seed in the field. A claimed value `u`
with the tag `t` *agrees* at the digit `Δ` if `Δ u - t` equals the weighted sum that the verifier forms from all seeds but
its own. -/
def Agrees {F D : Type} [Field F] [Fintype D] (ι : D → F) (r : D → F) (u t : F) (Δ : D) : Prop :=
  ι Δ * u - t = ∑ x ∈ univ.erase Δ, (ι Δ - ι x) * r x

/-- **One column.** Let digits differ in the field. The honest value and tag agree at each digit. A false value agrees
at one digit at most, whatever its tag. A prover that knows the digit has a tag for each value. The honest code on a
replaced seed `g` agrees just if `g` is the digit or the residue stays. -/
def ColumnClaim : Prop :=
  ∀ (F D : Type) [Field F] [Fintype D] (ι : D → F) (r : D → F), Function.Injective ι →
    (∀ Δ, Agrees ι r (∑ x, r x) (∑ x, ι x * r x) Δ) ∧
    (∀ u t Δ Δ', u ≠ ∑ x, r x → Agrees ι r u t Δ → Agrees ι r u t Δ' → Δ = Δ') ∧
    (∀ u Δ, Agrees ι r u (∑ x, ι x * r x + ι Δ * (u - ∑ x, r x)) Δ) ∧
    ∀ g ρ Δ, Agrees ι r (∑ x, Function.update r g ρ x) (∑ x, ι x * Function.update r g ρ x) Δ ↔ Δ = g ∨ ρ = r g

/-! ## Sessions -/

/-- A session names the columns that the prover alters, and for each the digit at which it agrees, if any. -/
structure Session (Col : Type) (K : ℕ) where
  altered : Finset Col
  agrees : Col → Option (Fin K)

/-- The verifier with digits `Δ` accepts if each altered column agrees. -/
def Session.Passes {Col : Type} {K : ℕ} (s : Session Col K) (Δ : Col → Fin K) : Prop :=
  ∀ c ∈ s.altered, s.agrees c = some (Δ c)

/-- **A test of all columns is a session.** Let a prover send any value and tag in each column. Some session alters just
the columns where these are not the honest ones, and passes at just the digits where all columns agree. -/
def SessionClaim : Prop :=
  ∀ (F Col : Type) [Field F] [Fintype Col] (K : ℕ) (ι : Fin K → F) (r : Col → Fin K → F) (u t : Col → F),
    Function.Injective ι → ∃ s : Session Col K,
      (∀ c, c ∈ s.altered ↔ ¬ (u c = ∑ x, r c x ∧ t c = ∑ x, ι x * r c x)) ∧
      ∀ Δ, s.Passes Δ ↔ ∀ c, Agrees ι (r c) (u c) (t c) (Δ c)

/-- A prover picks each session from the verdicts so far, newest first. -/
abbrev Prover (Col : Type) (K : ℕ) : Type := List Bool → Session Col K

section
variable {Col : Type} {K : ℕ} (σ : Prover Col K) (Δ : Col → Fin K)

/-- The verdicts of the first `n` sessions, newest first, from a verifier that keeps no record. -/
def verdicts : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((σ (verdicts n)).Passes Δ) :: verdicts n

/-- The columns that were altered in a session that passed, among the first `n`. -/
def passed : ℕ → Finset Col
  | 0 => ∅
  | n + 1 => if (σ (verdicts σ Δ n)).Passes Δ then passed n ∪ (σ (verdicts σ Δ n)).altered else passed n

/-- One session with `d` altered columns passes before the `F`-th refusal. -/
def PassesAtOnce (d F : ℕ) : Prop :=
  ∃ n, (verdicts σ Δ n).count false < F ∧ d ≤ (σ (verdicts σ Δ n)).altered.card ∧ (σ (verdicts σ Δ n)).Passes Δ

/-- Sessions that pass before the `F`-th refusal alter `d` columns in all. -/
def PassesInAll (d F : ℕ) : Prop :=
  ∃ n, (verdicts σ Δ n).count false < F ∧ d ≤ (passed σ Δ n).card

end

/-- The number of refusals after `i` passes and before the next one. -/
def refused : List Bool → ℕ → ℕ
  | [], _ => 0
  | true :: h, i => refused h i
  | false :: h, i => refused h i + if i = h.count true then 1 else 0

/-- The prover that guesses on the columns `col 0, .., col (d - 1)` in turn. After `j < d` passes it alters `col j` alone,
and after `d` passes it alters all `d`. Its guess at `col i` is `refused h i`, so it tries the digits 0, 1, 2, .. -/
def guesser {Col : Type} (K : ℕ) {d : ℕ} (col : Fin d ↪ Col) : Prover Col K := fun h =>
  { altered := if hj : h.count true < d then {col ⟨_, hj⟩} else univ.map col
    agrees := Function.extend col (fun i => if hr : refused h i < K then some ⟨_, hr⟩ else none) fun _ => none }

/-- **Proposition 6 of proofs/lower-bounds/coin-stores.md, with no mark.** Put `τ = ∑ (Δ (col i) + 1)`, whose mean is `d (K + 1)/2`. From session `τ` on the guesser
holds the `d` digits, and each of its sessions alters all `d` columns and passes. It knows when this time has come, by
its count of passes. With the digits it has a tag for any values in these columns (`ColumnClaim`). So this many
sessions suffice. The mean is not a lower bound, since the last guess in a column can be skipped. -/
def NoMarkClaim : Prop :=
  ∀ (Col : Type) [Fintype Col] (K d : ℕ) (col : Fin d ↪ Col), 1 ≤ K →
    let τ (Δ : Col → Fin K) : ℕ := ∑ i, (Δ (col i) + 1)
    average (fun Δ => (τ Δ : ℝ)) = d * (K + 1) / 2 ∧
    ∀ Δ n, let h := verdicts (guesser K col) Δ n
      (τ Δ ≤ n ↔ d ≤ h.count true) ∧
      (τ Δ ≤ n → (∀ i : Fin d, refused h i = Δ (col i)) ∧ (guesser K col h).altered = univ.map col ∧
        (guesser K col h).Passes Δ)

/-- The number `C(F - 1 + d, d) K^-d`. -/
def best (K d F : ℕ) : ℝ := (F - 1 + d).choose d / (K : ℝ) ^ d

/-- **Proposition 6 of proofs/lower-bounds/coin-stores.md, with a stop at the `F`-th refusal.** A pass at once is a pass in all. No prover passes on `d`
columns in all with chance over `best K d F`. If `F ≤ K`, the guesser passes on `d` columns of its choice at once with just
this chance. So it is the best chance for both events. -/
def StopClaim : Prop :=
  ∀ (Col : Type) [Fintype Col] (K d F : ℕ), 1 ≤ K → 1 ≤ F →
    (∀ (σ : Prover Col K) Δ, PassesAtOnce σ Δ d F → PassesInAll σ Δ d F) ∧
    (∀ σ : Prover Col K, chance (fun Δ => PassesInAll σ Δ d F) ≤ best K d F) ∧
    (F ≤ K → ∀ col : Fin d ↪ Col, chance (fun Δ => PassesAtOnce (guesser K col) Δ d F) = best K d F)

/-- **The figures** for nine columns of 11 bits, by arithmetic: 9,220.5 sessions with no mark, and best chances of `2^-99`,
`2^-79` and `2^-27`, to the nearest bit, at `F = 1`, 16 and 1,024. Sixteen times the chance at `F = 1`, the union bound for
sixteen keys, is `2^-95`, and the chance at `F = 16` is 16 bits larger, to the nearest bit. -/
def MarkFigures : Prop :=
  (9 : ℝ) * (2 ^ 11 + 1) / 2 = 9220.5 ∧ best (2 ^ 11) 9 1 = 2 ^ (-99 : ℝ) ∧
  ((2 : ℝ) ^ (-79.5 : ℝ) < best (2 ^ 11) 9 16 ∧ best (2 ^ 11) 9 16 < 2 ^ (-78.5 : ℝ)) ∧
  ((2 : ℝ) ^ (-27.5 : ℝ) < best (2 ^ 11) 9 1024 ∧ best (2 ^ 11) 9 1024 < 2 ^ (-26.5 : ℝ)) ∧
  16 * best (2 ^ 11) 9 1 = 2 ^ (-95 : ℝ) ∧
  ((2 : ℝ) ^ (-95 + 15.5 : ℝ) < best (2 ^ 11) 9 16 ∧ best (2 ^ 11) 9 16 < 2 ^ (-95 + 16.5 : ℝ))

end LowerBounds.CoinStores

end
