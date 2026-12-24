import Glaze.Links.Statement.Many

/-!
# Lost marks on rows

If marks live in memory, a restart loses them, and stored digits meet further tests after a failure. This file bounds what a prover gains if each list of digits
meets at most `F` failures that are followed by further tests, on the
digits of a set-up and on links.

What the model takes and leaves. The lists in `Lasting.Statement.Columns` and `Statement.Many` hold, with these changes.
* A *list* is the digits of one verifier toward one prover, from one set-up or one link. It has two phases. *Early* tests are those of the set-up or of the making of a link. They may name any sets, and
  a failure ends the list, since nothing is stored. *Late* tests read stored digits. They are column tests, which name all
  digits, one or none for each column (`Lasting.Statement.Sums`), and the list ends at failure number `F + 1`. No early test
  follows a late one. The bounds are false if a failure on other sets may be lost (`Witness.Lost`).
* `F` is fixed ahead, and counts for each list over its whole life. It is a premise on restarts, which no party keeps. The strategy
  may test again at once after a failure, where a process keeps its mark until it ends.
* A failed test shows the first column that missed, and an altered column before it counts as
  known. Strategies and events `B` may read this, and those that read verdicts alone are a special case. On links the family `J`
  is this wider one. Lemma 1 (c) of proofs/glaze-lasting-pool.md asks only that `J` holds the columns that passes have fixed (`LostPassedClaim`) and has at most `d`
  members (`LostKnownClaim`), so the events of a run must be read on this family.
* The digits of set-ups are the case `q = 1`, with `V = m Rs` verifiers for `Rs` started set-ups, and `LostStoredClaim` has the factor that the bounds on sessions use for them. On links `V = m`, and `q` counts starts.
* The bounds on known columns price online guesses, far under the 192-bit level, under the further factor `R` of the theorems (Theorem M5 of proofs/glaze-lasting-links.md for links).
  The bound `φ ε` is for one fresh value.
* Not in Lean: that Lemma 1 (c) on sums is read on these families in a session, the constants of sessions at the lines of `LostFigures`, any game of sessions,
  quantum queries and adaptive corruption.
-/

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

section
variable {Pair Digit : Type} [Fintype Digit] {n : ℕ}

/-- A test names a list of digits, and for each column the digits at which it passes. A late test names all, one or none. -/
structure Probe (Pair Digit : Type) [Fintype Digit] (n : ℕ) where
  pair : Pair
  late : Prop
  pass : Fin n → Finset Digit
  plain : late → ∀ c, pass c = univ ∨ (pass c).card ≤ 1

/-- What a test shows: nothing if it is refused, else the first column that missed, which is `⊤` at a pass. -/
abbrev Shown (n : ℕ) : Type := Option (WithTop (Fin n))

/-- The first column whose digit lies outside its set. -/
def firstMiss (A : Fin n → Finset Digit) (x : Fin n → Digit) : WithTop (Fin n) := (univ.filter fun c => x c ∉ A c).min

/-- What the tests showed (newest first), the lists that met a late test, the count of failures, and for each list and column
the digits that fit all tests at which this column came before the first miss. -/
structure Book (Pair Digit : Type) (n : ℕ) where
  view : List (Shown n)
  stored : Set Pair
  fails : Pair → ℕ
  fits : Pair → Fin n → Finset Digit

/-- No test, no failure, and all digits fit. -/
def Book.start : Book Pair Digit n := ⟨[], ∅, fun _ => 0, fun _ _ => univ⟩

/-- One test, picked by `σ` from the view, against the digits `Δ`. It is refused after over `F` failures, and so is an early test
after a late one. A late failure counts one, and an early failure ends the list. -/
def Book.step (F : ℕ) (σ : List (Shown n) → Probe Pair Digit n) (Δ : Pair → Fin n → Digit) (s : Book Pair Digit n) :
    Book Pair Digit n :=
  let t := σ s.view
  let p := t.pair
  let r := firstMiss t.pass (Δ p)
  if F < s.fails p ∨ (p ∈ s.stored ∧ ¬ t.late) then { s with view := none :: s.view }
  else
    { view := some r :: s.view
      stored := if t.late then insert p s.stored else s.stored
      fails := Function.update s.fails p (if r = ⊤ then s.fails p else if t.late then s.fails p + 1 else F + 1)
      fits := Function.update s.fits p fun c => if (c : WithTop (Fin n)) < r then s.fits p c ∩ t.pass c else s.fits p c }

/-- The state after `t` tests from `s`. -/
def Book.play (F : ℕ) (σ : List (Shown n) → Probe Pair Digit n) (Δ : Pair → Fin n → Digit) (s : Book Pair Digit n) (t : ℕ) :
    Book Pair Digit n := (Book.step F σ Δ)^[t] s

/-- The *known* columns of a list: those at which one digit fits. -/
def Book.known (s : Book Pair Digit n) (p : Pair) : Finset (Fin n) := univ.filter fun c => (s.fits p c).card = 1

end

/-- A strategy on these lists. -/
abbrev Plan (V f q n b : ℕ) : Type := List (Shown n) → Probe (Link V f q) (Fin (2 ^ b)) n

/-- **Known columns.** The chance that some list that has not ended ever has `g` known columns is at most
`V f q C(F + g, g) 2^(-g b)`. `LostFigures` takes `g = d + 1`. -/
def LostKnownClaim : Prop :=
  ∀ (V f q n b F g : ℕ) (σ : Plan V f q n b),
    chance (fun Δ : Digits V f q n b => ∃ t p, let s := Book.play F σ Δ Book.start t
      s.fails p ≤ F ∧ g ≤ (s.known p).card) ≤ V * f * q * (F + g).choose g / 2 ^ (g * b)

/-- **After a test.** In a play the digits fit, and known columns stay known. If a test passes, its list has not ended, each digit
lies in the old set and in the set of the test, and each column at which the test names one digit at most is known. -/
def LostPassedClaim : Prop :=
  ∀ (V f q n b F t : ℕ) (σ : Plan V f q n b) (Δ : Digits V f q n b),
    let s := Book.play F σ Δ Book.start t
    let test := σ s.view
    let s' := Book.play F σ Δ Book.start (t + 1)
    (∀ p, (∀ c, Δ p c ∈ s.fits p c) ∧ s.known p ⊆ s'.known p) ∧
    (s'.view.head? = some (some ⊤) → s'.fails test.pair ≤ F ∧ ∀ c, Δ test.pair c ∈ s.fits test.pair c ∩ test.pass c ∧
      s'.fits test.pair c = s.fits test.pair c ∩ test.pass c ∧ ((test.pass c).card ≤ 1 → c ∈ s'.known test.pair))

/-- Lemma 1 (d) on the choice of columns holds with the factor `φ`. After `t₀` tests by `σ`, the view `h` names a verifier, a set of
provers, a list for each prover and, for each family `J` of columns, an event `B h J` of chance at most `ε` on a fresh value. The
value shows, and `τ` plays on. The chance that at some later time none of the named lists has ended, and that the event of a
family `J` in the relation `rel` to their known columns holds, is at most `φ ε`. -/
def Choice {n : ℕ} (rel : Finset (Fin n) → Finset (Fin n) → Prop) (V f q b F : ℕ) (φ : ℝ) : Prop :=
  ∀ (Fresh : Type) [Fintype Fresh] (ε : ℝ) (σ : Plan V f q n b) (t₀ : ℕ) (v : List (Shown n) → Fin V)
    (S : List (Shown n) → Finset (Fin f)) (pin : List (Shown n) → Fin f → Fin q)
    (B : List (Shown n) → (Fin f → Finset (Fin n)) → Fresh → Prop) (τ : Fresh → Plan V f q n b),
    (∀ h J, chance (B h J) ≤ ε) →
    chance (fun ω : Digits V f q n b × Fresh =>
      let s₀ := Book.play F σ ω.1 Book.start t₀
      let h := s₀.view
      ∃ t J, let s := Book.play F (τ ω.2) ω.1 s₀ t
        (∀ j ∈ S h, s.fails (v h, j, pin h j) ≤ F ∧ rel (J j) (s.known (v h, j, pin h j))) ∧ (∀ j ∉ S h, J j = ∅) ∧
          B h J ω.2) ≤ φ * ε

/-- The number `ψ_F`. -/
def psi (n b F : ℕ) : ℝ := ∑ g ∈ range (n + 1), (n.choose g : ℝ) * (F + g).choose g / 2 ^ (g * b)

/-- **The choice of columns, on the digits of set-ups.** At `q = 1` the factor is `1 + V (ψ_F^f - 1)`. The family `J` may be any
that lies in the known columns. The columns whose digits passes have fixed are such a family. This factor is linear in `V`, and at `2^10` set-ups and `F ≤ 16` it is ten to eleven bits over that of `LostStoredClaim`.
The form for other `q` serves the proof of the next claim where the factor of a pair is small. It is of no use at the lines for links in `LostFigures`. -/
def LostRowsClaim : Prop :=
  ∀ V f q n b F : ℕ, Choice (n := n) (· ⊆ ·) V f q b F (1 + V * ((1 + q * (psi n b F - 1)) ^ f - 1))

/-- The number `ϑ_F`. -/
def thetaLost (n b F : ℕ) : ℝ := (1 + (F + 1) / (2 ^ b - F)) ^ n

/-- The factor `φ_(q,F)`. -/
def phiLost (V f q n b F : ℕ) : ℝ := 1 + V * ((thetaLost n b F * hull (2 ^ b / (2 * F + 1)) q) ^ f - 1)

/-- **The choice of columns, on links.** For `2^b / (2 F + 1) > 2` the factor is `φ_(q,F)`, where `J` is the family of known columns. The claim does not need that the
factor of a pair is at least 1. -/
def LostLinksClaim : Prop :=
  ∀ V f q n b F : ℕ, 2 * (2 * F + 1) < 2 ^ b → Choice (n := n) (· = ·) V f q b F (phiLost V f q n b F)

/-- **The figures** at 17 of 25, for digits of 11 bits. For one set-up: `F`, the exponents for nine known columns of a
pair and for the factor on 31 columns, then `k` and `d`, at which `d + 1` known columns keep `2^-99` for a pair, and the exponent of
the factor on the `2 k - 1 + d` columns. The
144 pairs add 7.2 bits to the bound for a pair, and `2^10` set-ups add ten bits to it and about ten to the factor.
For links: `q`, `F`, `k`, `d` and the exponents for the factor and for `d + 1` known columns on some link. -/
def LostFigures : Prop :=
  (∀ r ∈ [(1, -95.65, 2.75, 12, 9, 2.8), (2, -93.2, 3.4, 12, 9, 3.5), (4, -89.5, 4.45, 13, 9, 4.7), (8, -84.4, 6.1, 13, 10, 6.5),
      (16, -78.0, 8.75, 12, 11, 9.3), (64, -62.5, 21.9, 15, 13, 27.3), (128, -53.95, 35.75, 16, 15, 47.25)],
    let (F, pair, factor, k, d, wide) : ℕ × ℝ × ℝ × ℕ × ℕ × ℝ := r
    ((F + 9).choose 9 / 2 ^ (9 * 11) : ℝ) < 2 ^ pair ∧ 1 + 9 * (psi 31 11 F ^ 16 - 1) < 2 ^ factor ∧
    ((F + (d + 1)).choose (d + 1) / 2 ^ ((d + 1) * 11) : ℝ) ≤ 1 / 2 ^ 99 ∧ 1 + 9 * (psi (2 * k - 1 + d) 11 F ^ 16 - 1) < 2 ^ wide) ∧
  ∀ r ∈ [(2 ^ 20, 1, 13, 9, 36.0, -79.3), (2 ^ 20, 4, 13, 10, 39.1, -83.3), (3652, 31, 13, 12, 50.4, -88.3),
      (3652, 7, 12, 10, 26.3, -86.9)],
    let (q, F, k, d, factor, col) : ℕ × ℕ × ℕ × ℕ × ℝ × ℝ := r
    2 * (2 * F + 1) < 2 ^ 11 ∧ phiLost 9 16 q (2 * k - 1 + d) 11 F < 2 ^ factor ∧
    (9 * 16 * q * (F + (d + 1)).choose (d + 1) / 2 ^ ((d + 1) * 11) : ℝ) < 2 ^ col

/-- The factor `φ_F` of Lemma 1 (c) in proofs/glaze-lasting-marks.md, with `V = m Rs` and `f = T - 1`. -/
def phiStored (V f n b F : ℕ) : ℝ := thetaLost n b F ^ f * (V : ℝ) ^ (1 / Real.logb 2 (2 ^ b / (2 * F + 1)))

/-- **The choice of columns, where no test of the set-up failed.** The game is that of `Choice` at `q = 1`, and `J` is the family of known
columns. The event also asks that no early test of the named verifier failed before the value showed: each of its lists has
not ended or has met a late test. A set-up with a failed test leaves no store, so each verifier that runs a session is
of this kind. For `2^b / (2 F + 1) > 2` the factor is `φ_F`, which grows with a root of `V` where that of `LostRowsClaim` grows
with `V`. -/
def LostStoredClaim : Prop :=
  ∀ (V f n b F : ℕ) (Fresh : Type) [Fintype Fresh] (ε : ℝ) (σ : Plan V f 1 n b) (t₀ : ℕ) (v : List (Shown n) → Fin V)
    (S : List (Shown n) → Finset (Fin f)) (B : List (Shown n) → (Fin f → Finset (Fin n)) → Fresh → Prop)
    (τ : Fresh → Plan V f 1 n b), 2 * (2 * F + 1) < 2 ^ b → (∀ h J, chance (B h J) ≤ ε) →
    chance (fun ω : Digits V f 1 n b × Fresh =>
      let s₀ := Book.play F σ ω.1 Book.start t₀
      let h := s₀.view
      (∀ j, s₀.fails (v h, j, 0) ≤ F ∨ (v h, j, 0) ∈ s₀.stored) ∧
      ∃ t J, let s := Book.play F (τ ω.2) ω.1 s₀ t
        (∀ j ∈ S h, s.fails (v h, j, 0) ≤ F ∧ J j = s.known (v h, j, 0)) ∧ (∀ j ∉ S h, J j = ∅) ∧ B h J ω.2) ≤
      phiStored V f n b F * ε

/-- **The figures for `φ_F`** in Table 1 of proofs/glaze-lasting-marks.md, for 31 columns of 11 bits. At 17 of 25: `F`, and the bounds
after one set-up and after at most `2^10`. For `N ≤ 32` and at most `2^10` set-ups `φ_0` is under 3.3. -/
def StoredFigures : Prop :=
  (∀ r ∈ [(0, 1.56, 2.93), (1, 2.05, 4.29), (2, 2.67, 5.93), (4, 4.45, 10.8), (8, 12.2, 33.3), (16, 90.2, 289),
      (64, 2 ^ (23.9 : ℝ), 2 ^ (26.4 : ℝ))],
    let (F, one, cap) : ℕ × ℝ × ℝ := r
    2 * (2 * F + 1) < 2 ^ 11 ∧ phiStored 9 16 31 11 F < one ∧ ∀ R ≤ 2 ^ 10, phiStored (9 * R) 16 31 11 F < cap) ∧
  ∀ N T R : ℕ, 1 ≤ T → T ≤ N → N ≤ 32 → R ≤ 2 ^ 10 → phiStored ((N - T + 1) * R) (T - 1) 31 11 0 < 3.3

end Glaze.Links

end
