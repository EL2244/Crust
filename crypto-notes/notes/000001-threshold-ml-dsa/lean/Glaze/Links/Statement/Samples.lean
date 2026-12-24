import Glaze.Samples.Statement
import Glaze.Links.Statement.Lost

/-!
# Lost marks on samples, by a count over the columns that miss

This file holds the aborts on digits for one pair on `n` columns of 11 bits, if its digits meet at most `F` failures
that are followed by further tests, and the column test for the sets that these aborts leave.

What the model takes and leaves. The lists in `Samples.Statement` and `Samples.Statement.Lost` hold, with these changes.
* The game is on one pair or link, under static corruption. The number of pairs or links is a further factor, which no claim
  here holds but one figure. `F` is fixed ahead and counts over the whole life of the digits.
* *Early* messages come before keys are stored. A failure ends the tests, and the abort is that of Lemma X7 (a) of proofs/glaze-lasting-samples.md, with `2^(6 n)`
  for `2^120`. *Late* messages read stored keys, and the tests end at failure number `F + 1`. No early message follows a late one.
* The late abort on sets is another event than that of `Samples.Statement.Lost`. It asks that each set holds 64 digits at most,
  and not that `G` holds `2^120` vectors at most. So it is rarer, and the `2^-84.8` of the scan there at `F = 1` is no clash. The price is
  `2^23.7` for `2^19.4` in the column test.
* A failure shows the first column that missed, with its digit, or that all columns fit and
  some claim failed. A strategy that reads verdicts alone is a special case.
* `B` is also written `2^(11 n - w')`. The game aborts where a late message passes with a claim on `B` vectors of `G` at most, be the
  claim false or true.
* The game stops with no abort at a late message whose columns all fit and keep over 64 digits in some set, if a claim passes
  at over `B` vectors of `G` but not at every one. No claim bounds the chance of the stop, and with free sets one message stops the
  game at all digits. So `MissClaim` alone bounds no false value. Section 3 of proofs/glaze-lasting-steps.md charges the stop to the events of Lemmas X1 (b) and
  X5 of proofs/glaze-lasting-samples.md, on the two premises that `Samples.Statement.Lost` names. At 20 columns `AllOrFewClaim` gives `B = 2^88 + 1`.
  At other numbers of columns the count of Lemma X6 is not in Lean, and the column test is for 20 columns alone.
* A polynomial claim that passes at every vector need not be true, as there. The figures on aborts lie far under the 192-bit level.
-/

noncomputable section

namespace Glaze.Links

open Finset
open Glaze.Lasting (chance)
open Glaze.Samples (Digit Column Place dig P Q)
open scoped Classical

/-- A message is early or late. It passes if each digit lies in the set of its column and the vector of digits lies in the set
of each claim. All sets are free. -/
structure Note (n : ℕ) where
  late : Prop
  column : Fin n → Finset Digit
  claims : List (Finset (Fin n → Digit))

/-- What a message shows. -/
inductive Reply (n : ℕ)
  | refused
  | pass
  | miss (c : Fin n) (δ : Digit)
  | claim

/-- The replies so far (newest first), whether keys are stored, the count of failures, the sets `G`, and whether the game has
aborted or stopped. -/
structure Stage (n : ℕ) where
  view : List (Reply n)
  stored : Prop
  fails : ℕ
  G : Fin n → Finset Digit
  abort : Prop
  stop : Prop

/-- No reply, no failure, all digits fit, no abort and no stop. -/
def Stage.start {n : ℕ} : Stage n := ⟨[], False, 0, fun _ => univ, False, False⟩

/-- One message against the digits `Δ`, in this order.
1. After an abort, a stop or over `F` failures nothing is tested.
2. An early message after a late one is refused.
3. A column misses, and the message fails. A late failure counts one, an early one ends the tests, and `G` stays.
4. A late message whose columns all fit aborts if it leaves 64 digits at most in each set, be the verdict a pass or not.
5. Else a late message stops the game if a claim passes at neither few vectors nor every one.
6. All claims pass. The pass narrows `G`, and it aborts if a claim, or for an early message `G`, holds few vectors.
7. A claim fails, and the message fails. -/
def Stage.step {n : ℕ} (F B : ℕ) (plan : List (Reply n) → Note n) (Δ : Fin n → Digit) (s : Stage n) : Stage n :=
  let m := plan s.view
  let G := fun c => s.G c ∩ m.column c
  let fail := fun r : Reply n => { s with view := r :: s.view, stored := m.late, fails := if m.late then s.fails + 1 else F + 1 }
  if s.abort ∨ s.stop ∨ F < s.fails then s
  else if s.stored ∧ ¬ m.late then { s with view := .refused :: s.view }
  else match firstMiss m.column Δ with
    | some c => fail (.miss c (Δ c))
    | none =>
      if m.late ∧ ∀ c, (G c).card ≤ 64 then { s with abort := True }
      else if m.late ∧ ∃ C ∈ m.claims, B < (Fintype.piFinset G ∩ C).card ∧ ¬ Fintype.piFinset G ⊆ C then { s with stop := True }
      else if ∀ C ∈ m.claims, Δ ∈ C then
        { s with
          view := .pass :: s.view, stored := m.late, G := G
          abort := if m.late then ∃ C ∈ m.claims, (Fintype.piFinset G ∩ C).card ≤ B
            else ∏ c, (G c).card ≤ 2 ^ (6 * n) ∨ ∃ C ∈ m.claims, (Fintype.piFinset G ∩ C).card ≤ 2 ^ (6 * n) }
      else fail .claim

/-- The bound `2^(-5 n) + ∑ C(n, i) (2^(-5 (n - i)) + (F + 1) 2^(11 i - w'))` over `i ≤ F`, for `B = 2^(11 n - w')`. -/
def missBound (n F B : ℕ) : ℝ :=
  1 / 2 ^ (5 * n) + ∑ i ∈ range (F + 1), (n.choose i : ℝ) * (1 / 2 ^ (5 * (n - i)) + (F + 1) * (B / 2 ^ (11 * (n - i))))

/-- **The aborts.** The game ever aborts with chance at most this bound. -/
def MissClaim : Prop :=
  ∀ (n F B : ℕ) (plan : List (Reply n) → Note n),
    chance (fun Δ : Fin n → Digit => ∃ t, ((Stage.step F B plan Δ)^[t] Stage.start).abort) ≤ missBound n F B

/-- **After a pass or a stop.** In a play the digits lie in `G`, and the sets `G` only shrink. At a new stop all columns fit, and some
narrowed set holds over 64 digits. After a pass `G` lies in the sets of the message. If there is no abort, some set holds over 64
digits. After an early pass `G` and each claim then hold over `2^(6 n)` vectors, and after a late one each claim passes at every
vector of `G`, and at over `B`. -/
def MissPassedClaim : Prop :=
  ∀ (n F B : ℕ) (plan : List (Reply n) → Note n) (Δ : Fin n → Digit) (t : ℕ),
    let s := (Stage.step F B plan Δ)^[t] Stage.start
    let m := plan s.view
    let s' := Stage.step F B plan Δ s
    (∀ c, Δ c ∈ s.G c ∧ s'.G c ⊆ s.G c) ∧
    (¬ s.stop → s'.stop → (∀ c, Δ c ∈ m.column c) ∧ ∃ c, 64 < (s.G c ∩ m.column c).card) ∧
    (s'.view = .pass :: s.view → (∀ c, s'.G c ⊆ m.column c) ∧ (¬ s'.abort → (∃ c, 64 < (s'.G c).card) ∧
      (¬ m.late → 2 ^ (6 * n) < ∏ c, (s'.G c).card ∧ ∀ C ∈ m.claims, 2 ^ (6 * n) < (Fintype.piFinset s'.G ∩ C).card) ∧
      (m.late → ∀ C ∈ m.claims, Fintype.piFinset s'.G ⊆ C ∧ B < (Fintype.piFinset s'.G ∩ C).card)))

/-- **The column test.** This is `Samples.ColumnClaim` for sets `G` of which one holds over 64 digits, in place of
over `2^120` vectors in all, with `2^23.7` for `2^19.4`. -/
def NarrowColumnClaim : Prop :=
  ∀ (p V n : ℕ) [Fact p.Prime], 2 ^ 22 < p →
    ∀ (a : Fin V ⊕ Fin n → Place p) (θ : Fin V ⊕ Fin n → Column → ℝ) (Δ : Column → Digit),
    chance (fun χ : Fin n → Fin V → ZMod p =>
      ∃ (u : Fin n → ZMod p) (y : Column → Fin n → ZMod p) (G : Column → Finset Digit),
        (∀ c, Δ c ∈ G c) ∧
        (∀ c, ∀ δ ∈ G c, ∀ l, ∑ v, χ l v * (a (.inl v)).key (θ (.inl v) c) δ + (a (.inr l)).key (θ (.inr l) c) δ
          - dig δ * u l = y c l) ∧
        (∃ c, 64 < (G c).card) ∧
        ¬ ∃ w : Fin V ⊕ Fin n → ZMod p,
          (∀ i, (a i).Straight (θ i) G (w i)) ∧ ∀ l, u l = ∑ v, χ l v * w (.inl v) + w (.inr l)) ≤
      2 ^ (23.7 : ℝ) / p ^ n

/-- **The figures.** At 20 columns and `B = 2^88 + 1` the bound for a pair is under `2^-90.6`, `2^-82.4`, `2^-67.7` and `2^-23.8` at
`F = 1, 2, 4, 8`, and over 1 from `F = 11` on. At `F = 1` it sums to under `2^-63` over `2^20` links for each of 144 pairs. With `w' = 131`,
which is taken as given here and lies under the 131.99 of Lemma LT4 of proofs/glaze-lasting-steps.md, 22 columns keep `2^-99` at `F = 1` and 24 at `F = 2`. For
each draw the column test errs with under `2^-195.8` on five lanes at `P` and `2^-240.2` on two at `Q`. -/
def MissFigures : Prop :=
  missBound 20 1 (2 ^ 88 + 1) < 2 ^ (-90.6 : ℝ) ∧ missBound 20 2 (2 ^ 88 + 1) < 2 ^ (-82.4 : ℝ) ∧
  missBound 20 4 (2 ^ 88 + 1) < 2 ^ (-67.7 : ℝ) ∧ missBound 20 8 (2 ^ 88 + 1) < 2 ^ (-23.8 : ℝ) ∧
  (∀ F, 11 ≤ F → 1 < missBound 20 F (2 ^ 88 + 1)) ∧ 144 * 2 ^ 20 * missBound 20 1 (2 ^ 88 + 1) < 1 / 2 ^ 63 ∧
  missBound 22 1 (2 ^ (11 * 22 - 131)) < 1 / 2 ^ 99 ∧ missBound 24 2 (2 ^ (11 * 24 - 131)) < 1 / 2 ^ 99 ∧
  (2 : ℝ) ^ (23.7 : ℝ) / P ^ 5 < 2 ^ (-195.8 : ℝ) ∧ (2 : ℝ) ^ (23.7 : ℝ) / Q ^ 2 < 2 ^ (-240.2 : ℝ)

end Glaze.Links

end
