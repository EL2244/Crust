import Mathlib

/-!
# Known columns: what verdicts on digits give away

An honest verifier holds, toward each corrupt prover, one secret digit for each column. A test that fails marks the pair,
and a marked pair is never tested again. This file bounds how many columns a prover can come to know, and what it gains
by choosing these columns after a fresh value shows. These are the first claim of part (c) and part (d) of Lemma 1 on
the lasting pool.

Corruption is static. A set of `T - 1` parties is fixed before the run and holds all corrupt ones. Its members are the
*provers*, and the other `m = N - T + 1` parties are honest. A *verifier* is one of these `m` in one set-up that was
started, whether or not it left a store, so `R` starts give `m R` verifiers. A *pair* is a verifier and a prover.

What the model takes and leaves.
* Digits are uniform and independent across pairs and columns, and all else reads them through verdicts alone. This comes from Lemma T (d) of
  proofs/glaze-lasting-pool-setup.md and from the events behind `ε_leaf` in Lemma 1 of proofs/glaze-lasting-pool.md, which are not in Lean.
* A test passes if the digit of each column lies in a set that the test names. The check of the trees in a set-up may
  name any sets (Lemma T4 (b) of proofs/glaze-lasting-pool-setup.md cites this form), and a column test names all digits, one or none (`Statement.Sums`).
* Tests run one after another, and a failure marks at once. This is a duty of the parties in proofs/glaze-lasting-pool.md. A failed test in
  a set-up counts as a mark.
* The adversary and all honest code but the tests are one strategy. It sees each verdict, and all its coins are fixed.
  Coins that are independent of the digits and of the fresh value make a mixture of such strategies.
* The fresh value shows after a fixed number of tests. A strategy that is ready earlier fills the time with tests that
  name all digits, which change nothing.
* The events `B` read the past through earlier verdicts, and do not read digits. The bound is false if they do.
* The factor for failed tests that leave no mark is in `Links.Statement.Lost`. `Families` has a form of part (d) against quantum queries, and `Falls` simulates
  rows, covers and pads on ideal leaves and edges. Not in Lean: the rest of parts (a) and (b) and part (e) of the lemma
  (hiding, pads, no false mark), the events `B` of the later lemmas, any game of sessions, and (c) and (d) under adaptive corruption.
-/

noncomputable section

namespace Glaze.Lasting

open Finset
open scoped Classical

/-- The chance of an event under the uniform distribution (0 on an empty type). -/
def chance {α : Type} [Fintype α] (E : α → Prop) : ℝ := (univ.filter E).card / Fintype.card α

section
variable {Pair Col Digit : Type}

/-- A test names a pair, and for each column the digits at which it passes. -/
structure Test (Pair Col Digit : Type) where
  pair : Pair
  pass : Col → Finset Digit

/-- The verdicts so far (newest first), the marked pairs, and for each pair and column the digits `G` that fit all tests
that passed. For an unmarked pair these are the digits that fit all verdicts. -/
structure State (Pair Col Digit : Type) where
  verdicts : List Bool
  marked : Set Pair
  fits : Pair → Col → Finset Digit

/-- No verdict, no mark, and all digits fit. -/
def start [Fintype Digit] : State Pair Col Digit := ⟨[], ∅, fun _ _ => univ⟩

/-- One test, picked by the strategy `σ` from the verdicts so far, against the digits `Δ`. A marked pair is refused with no
test. A pass narrows the digits that fit, and a failure marks the pair. -/
def step (σ : List Bool → Test Pair Col Digit) (Δ : Pair → Col → Digit) (s : State Pair Col Digit) :
    State Pair Col Digit :=
  let t := σ s.verdicts
  if t.pair ∈ s.marked then ⟨false :: s.verdicts, s.marked, s.fits⟩
  else if ∀ c, Δ t.pair c ∈ t.pass c then
    ⟨true :: s.verdicts, s.marked, Function.update s.fits t.pair fun c => s.fits t.pair c ∩ t.pass c⟩
  else ⟨false :: s.verdicts, insert t.pair s.marked, s.fits⟩

/-- The state after `n` tests from `s`. -/
def play (σ : List Bool → Test Pair Col Digit) (Δ : Pair → Col → Digit) (s : State Pair Col Digit) (n : ℕ) :
    State Pair Col Digit := (step σ Δ)^[n] s

/-- The *known* columns of a pair: those at which one digit fits. -/
def State.known [Fintype Col] (s : State Pair Col Digit) (p : Pair) : Finset Col :=
  univ.filter fun c => (s.fits p c).card = 1

end

/-- All digits, for `V` verifiers, `f` provers, `n` columns and `b` bits. -/
abbrev Digits (V f n b : ℕ) : Type := Fin V × Fin f → Fin n → Fin (2 ^ b)

/-- A strategy on these pairs. -/
abbrev Strategy (V f n b : ℕ) : Type := List Bool → Test (Fin V × Fin f) (Fin n) (Fin (2 ^ b))

/-- **Lemma 1 (c), first claim.** The chance that some unmarked pair ever has `g` known columns is at most `V f 2^(-g b)`.
The lemma in proofs/glaze-lasting-pool.md takes `V = m R`, `f = T - 1` and `g = d + 1`. -/
def KnownClaim : Prop :=
  ∀ (V f n b g : ℕ) (σ : Strategy V f n b),
    chance (fun Δ : Digits V f n b => ∃ t p, p ∉ (play σ Δ start t).marked ∧ g ≤ ((play σ Δ start t).known p).card) ≤
      V * f / 2 ^ (g * b)

/-- **After a pass.** If a test of a play passes, its pair is unmarked, each digit lies in the old set `G` and in the set of
the test, and the known columns are those where the two sets meet in one digit. These give the two premises
on `G` of `SumClaim` for `J` the known columns. That `J` has at most `d` columns holds off the event of `KnownClaim`. -/
def PassedClaim : Prop :=
  ∀ (V f n b t : ℕ) (σ : Strategy V f n b) (Δ : Digits V f n b),
    let s := play σ Δ start t
    let test := σ s.verdicts
    let s' := play σ Δ start (t + 1)
    s'.verdicts.head? = some true → test.pair ∉ s'.marked ∧ ∀ c, Δ test.pair c ∈ s.fits test.pair c ∩ test.pass c ∧
      (c ∈ s'.known test.pair ↔ (s.fits test.pair c ∩ test.pass c).card = 1)

/-- The number `ϑ = (1 + 2^-b)^n`. -/
def theta (n b : ℕ) : ℝ := (1 + 1 / 2 ^ b) ^ n

/-- The factor `φ`. -/
def phi (V f n b : ℕ) : ℝ :=
  min (1 + V * (theta n b ^ f - 1)) ((V : ℝ) ^ ((1 : ℝ) / b) * (1 + theta n b ^ b) ^ ((f : ℝ) / b))

/-- **Lemma 1 (d).** After `t₀` tests by `σ`, the verdicts `h` name a verifier `v h`, a set `S h` of provers and, for each
family `J` of columns, an event `B h J` of chance at most `ε` on a fresh value. The value shows, and `τ` plays on with it in
view. The chance that at some later time no pair of this verifier with a member of `S h` is marked, and that the event of
the family of known columns holds, is at most `φ ε`. A time at which the verifier passes its column tests is such a time. -/
def ChoiceClaim : Prop :=
  ∀ (V f n b : ℕ) (Fresh : Type) [Fintype Fresh] (ε : ℝ) (σ : Strategy V f n b) (t₀ : ℕ) (v : List Bool → Fin V)
    (S : List Bool → Finset (Fin f)) (B : List Bool → (Fin f → Finset (Fin n)) → Fresh → Prop)
    (τ : Fresh → Strategy V f n b), 1 ≤ b → (∀ h J, chance (B h J) ≤ ε) →
    chance (fun ω : Digits V f n b × Fresh =>
      let s₀ := play σ ω.1 start t₀
      let h := s₀.verdicts
      ∃ t, let s := play (τ ω.2) ω.1 s₀ t
        (∀ j ∈ S h, (v h, j) ∉ s.marked) ∧ B h (fun j => if j ∈ S h then s.known (v h, j) else ∅) ω.2) ≤
      phi V f n b * ε

/-- **The figures** for 31 columns of 11 bits. At 17 of 25, `φ` is under 3.5 after one set-up and under 7.2 after at most
`2^10`, where nine known columns have chance at most `2^-81.8`. For `N ≤ 32` it is under 17, and nine known columns have
chance at most `2^-81`. -/
def ColumnFigures : Prop :=
  phi 9 16 31 11 < 3.5 ∧
  (∀ R ≤ 2 ^ 10, phi (9 * R) 16 31 11 < 7.2 ∧ ((9 * R : ℕ) * (16 : ℕ) / 2 ^ (9 * 11) : ℝ) ≤ 2 ^ (-81.8 : ℝ)) ∧
  ∀ N T R : ℕ, 1 ≤ T → T ≤ N → N ≤ 32 → R ≤ 2 ^ 10 → phi ((N - T + 1) * R) (T - 1) 31 11 < 17 ∧
    (((N - T + 1) * R : ℕ) * (T - 1 : ℕ) / 2 ^ (9 * 11) : ℝ) ≤ 2 ^ (-81 : ℝ)

end Glaze.Lasting

end
