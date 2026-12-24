import Pingo.Statement.Numbers
import Pingo.Statement.Stock
import Pingo.Relation.Statement.Joins

/-! # Pingo: the tilted draw as a loop

At the toss of an attempt, the simulator of the game on attempts draws the strings and the total `v` together, with the weights
`tilt`. In `Statement/Exact` this draw is one step. Here it is a loop of trials with a cap, and each trial is written out.

**The ends.** The scores that a cheater can prove have a closed form: a test of two lengths, one product with the matrix and two
quotients by `2⁶³`. These forms are exact (`ClosedEnds`), so the premises `Scores.Lacks` and `Scores.Tails` stay as they are, and
`Scores.FromRotations` gives them as before.

**A trial** at the depth `k` draws uniform strings and an honest total. With chance `1/M`, for `M = 2^k + 1`, it adds the true coin and
keeps the result. Otherwise it adds `256 K` and two digits from the tables, where `K + k` counts fair bits up to the first zero. It keeps
the result if `K < 0` or `K ≥ n_E` and the sum lies in the range of that part of the lack. So a trial compares integers, and it computes no
mass. It keeps `(ω, v)` with the weight of `tilt` over `M`, but for the terms `K < -k`. These terms need an honest total far in its
tail, and the factor `1 + 2⁻⁹⁰` covers them (`Covers`). Each trial is kept with a chance of at least `1/M`, so the loop makes at most
`M` trials in the mean. The depths of the rows lie between 3 and 14 (`Depths`).

**Cost.** A trial draws a string for each party and expands those of at most `f` cheaters into their matrices and makes one product with each. An attempt takes about
`M` trials. At 17 of 25 and the listed depth this is up to `2¹⁷` matrices for each attempt, and `2⁸⁹` for `2⁷²` attempts. No trial calls
the hash, so no count holds this work, and no figure prices it. The honest total is a sum of exact draws from `π₁`, each still one step.

**Departure.** The solver of `proofs/pingo.md` makes an ordinary draw in most attempts and a heavy draw in a few. The loop here runs in each attempt,
which costs more time and needs no lemma on the rotation behind a string. It reads only that a matrix is near some rotation. -/
noncomputable section
namespace Pingo
open Classical Finset Function Real
open Common Common.Threshold Coin Relation Scores JointTest
open Bound (Printed lines)
open scoped ENNReal

namespace Looped
/-! ## Other forms of the test and of the tilted draw -/
/-- The three parts of a design that are written anew. -/
structure Forms (T : Test) where
  passes : T.Team → T.Entries → T.Toss → Chal → ℤ → T.Proof → Prop
  tilted : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ)
  safe : T.Team → T.Entries → T.Toss → Chal → ℤ → Prop
namespace Forms
variable {T : Test} {α : Type} (F : Forms T)
/-- The design with these parts. -/
@[reducible] def test : Test := { T with passes := F.passes, tilted := F.tilted, safe := F.safe }
/-- The same call, and the same reply. -/
def act : T.Act → F.test.Act
  | .start A => .start A | .toss e => .toss e | .draw i tw => .draw i tw | .last i tw msg x => .last i tw msg x
  | .score i c => .score i c | .release s => .release s
def reply : (x : T.Act) → (F.act x).Reply → x.Reply
  | .start _, r | .toss _, r | .draw .., r | .last .., r | .score .., r | .release _, r => r
/-- The same player, which passes each call on. -/
def player (A : T.Player α) : F.test.Player α := fun o => (A o).via fun
  | .inl y => call (R := Two _ F.test.Reply) (.inl y)
  | .inr (.inl u) => call (R := Two _ F.test.Reply) (.inr (.inl u))
  | .inr (.inr x) => F.reply x.2 <$> call (R := Two _ F.test.Reply) (.inr (.inr (x.1, F.act x.2)))
end Forms

/-! ## The ends in closed form -/
section Ends
variable (r : Row) (c : Challenge) (M : Fin 257 → Fin 257 → ℤ) (σ : ℤ) (x : Early)
/-- The largest score for proper early values. -/
def upperEnd : ℤ := (slack r - r.half + ends (x.top σ) * max (-x.product r c M) 0) / 2 ^ 63
/-- The least score for proper early values. -/
def lowerEnd : ℤ := -((slack r + r.half + ends (x.top σ) * max (x.product r c M) 0) / 2 ^ 63)
/-- A bound on the upper end, for a matrix that is near a rotation. -/
def most : ℤ := (r.theta + 2 ^ 32 - r.half + 98377 * (r.Bt * (2 ^ 13 + 8) * (2 ^ 24 + 504))) / 2 ^ 63
end Ends

variable {Γ : Family} (C : Finset (Party Γ)) (A : Team Γ) (e : Party Γ → Option Early) (ω : Party Γ → Γ.tw.W) (c : Challenge)
/-- The cheater `j` can prove the score `n`. The radius `ϱ` ranges over fewer than `2¹⁷` integers. -/
def Proves (j : Party Γ) (n : ℤ) : Prop := ¬ Γ.tw.void (ω j) ∧ ∃ x ∈ e j, x.Proper Γ.row c ∧
  ∃ ϱ ∈ Icc (0 : ℤ) (ends (x.top (Γ.tw.shift (ω j)))),
    |2 ^ 63 * n + Γ.row.half + ϱ * x.product Γ.row c (Γ.tw.matrix (ω j))| ≤ slack Γ.row
/-- Each cheater of the team has proper early values and a rotation that is not void. -/
def Able : Prop := ∀ j ∈ A.1 ∩ C, ¬ Γ.tw.void (ω j) ∧ ∃ x ∈ e j, x.Proper Γ.row c
/-- `m⁺` and `m⁻`, as sums of the ends. -/
def roof : ℤ := ∑ j ∈ A.1 ∩ C, (e j).elim 0 (upperEnd Γ.row c (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j)))
def ground : ℤ := ∑ j ∈ A.1 ∩ C, (e j).elim 0 (lowerEnd Γ.row c (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j)))
/-- The total lies in the window, moved by the ends. -/
def Safe (v : ℤ) : Prop := Able C A e ω c ∧ Γ.row.v0 - roof C A e ω c ≤ v ∧ v < Γ.row.v1 - ground C A e ω c

/-! ## The loop -/
/-- The count of ones among fair bits, up to the first zero. -/
def halves : PMF ℕ := ⟨fun g => 2⁻¹ ^ (g + 1), ENNReal.summable.hasSum_iff.2 (by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, ENNReal.mul_inv_cancel] <;> simp)⟩
/-- One trial at the depth `k`. -/
def trial (k : ℕ) : PMF (Option ((Party Γ → Γ.tw.W) × ℤ)) := do
  let ω ← unif (Party Γ → Γ.tw.W); let n ← honest C A
  if (← unif (Fin (2 ^ k + 1))) = 0 then pure (some (ω, (← Γ.row.coinLaw) + n))
  else
    let K : ℤ := (← halves) - k
    let v := 256 * K + (← digitsLaw low high) + n
    pure (if Able C A e ω c ∧ (K < 0 ∧ Γ.row.v0 - roof C A e ω c ≤ v ∨ Γ.row.nE ≤ K ∧ v < Γ.row.v1 - ground C A e ω c)
      then some (ω, v) else none)
/-- The ordinary draw: uniform strings, and the true coin plus an honest total. -/
def ordinary : PMF ((Party Γ → Γ.tw.W) × ℤ) := do pure (← unif _, (← Γ.row.coinLaw) + (← honest C A))
/-- The first value that one of at most `n` trials keeps, and a draw from `last` if none does. -/
def capped {β : Type} (p : PMF (Option β)) (last : PMF β) : ℕ → PMF β
  | 0 => last
  | n + 1 => do (← p).elim (capped p last n) pure

/-- The depth is enough. With `j` cheaters and `h` honest signers, a term `K < -k` needs an honest total above
`v₀ - j · most + 256 k`. This value passes `h B²/2` by `√125` times the deviation `√h B`, with room for the rounding. -/
def Deep (r : Row) (k : ℕ) : Prop := ∀ j ≤ r.f, let h : ℝ := r.active - j
  √(125 * h) * dev r + h * (dev r ^ 2 / 2 + 1.001 * delta) ≤ (r.v0 - j * most r + 256 * k : ℤ) * delta
/-- The depth for each row. -/
def depths : List ℕ := [5, 5, 3, 5, 8, 5, 9, 7, 11, 14, 7, 6, 6, 7, 9, 14]
/-- The price of the loop for one attempt: the depth `k`, and the cap `n` on its trials. -/
def price (k n : ℕ) : ℝ := (1 + 2⁻¹ ^ 90) / (1 - exp (-n / (2 ^ k + 1)))
/-- Each matrix that is not void is near its rotation. `Twists.Fit` and `Scores.Rotations` both give this. -/
def Nearby (tw : Twists) : Prop := ∀ w, ¬ tw.void w → Near near (tw.matrix w) (tw.turn w)
end Looped
open Looped

variable {Γ : Family} (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
/-- The closed forms, and the loop at the depth `k` with at most `n` trials. -/
def forms (k n : ℕ) : Forms (test Γ C h some) where
  passes A e ω c v s := (∀ j ∈ A.1 ∩ C, Proves e ω c j (s j)) ∧ Γ.row.InWindow ((v + ∑ j ∈ A.1 ∩ C, s j : ℤ) : Score)
  tilted A e c := capped (trial C A e c k) (ordinary C A) n
  safe A e ω c v := Safe C A e ω c v
/-- What Pingo fixes in the game on attempts, in these forms. -/
abbrev looped (k n : ℕ) : Test := (forms C h some k n).test
/-- The key-only forger of `Statement/Claim`, with this simulator. -/
def forgerLooped (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget) (L k n : ℕ) :=
  (looped C h some k n).forger ⟨N.a, N.r, L⟩ ((forms C h some k n).player (reduction C h some A))

/-! ## Claims -/
/-- **The closed forms are exact**, and `most` bounds the upper end of each cheater. -/
def ClosedEnds : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (A : Team Γ) e ω c, Γ.row ∈ rows →
  (∀ j n, Proves e ω c j n ↔ n ∈ provable e ω c j) ∧ (Able C A e ω c ↔ Open C A e ω c) ∧
  (Able C A e ω c → roof C A e ω c = top C A e ω c ∧ ground C A e ω c = bottom C A e ω c ∧
    (Nearby Γ.tw → roof C A e ω c ≤ #(A.1 ∩ C) * most Γ.row))

/-- **The masses of a trial.** Times `M`, they lie between the true masses and the weights of the tilted draw. At safe values they
cover the ideal masses, up to the factor `1 + 2⁻⁹⁰`. -/
def Covers : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (A : Team Γ) e c (k : ℕ) ω v, Γ.row ∈ rows →
  let m := (2 ^ k + 1) * trial C A e c k (.some (ω, v))
  unif _ ω * Γ.row.upsilon (honest C A) v ≤ m ∧ m ≤ tilt C A e c (ω, v) ∧
  (#C ≤ Γ.row.f → Nearby Γ.tw → Deep Γ.row k → Safe C A e ω c v → unif _ ω * upsilonInf (honest C A) v ≤ (1 + 2⁻¹ ^ 90) * m)

/-- **The figures.** The listed depth is enough on each row, and so is each larger one. A cap of `64 M` trials has a price of
at most `1 + 2⁻⁸⁹`. At the depth 14 this cap is 1,048,640. -/
def Depths : Prop := depths.length = rows.length ∧ (∀ x ∈ rows.zip depths, x.2 ≤ 14 ∧ ∀ k ≥ x.2, Deep x.1 k) ∧
  ∀ k n, 64 * (2 ^ k + 1) ≤ n → 1 ≤ price k n ∧ price k n ≤ 1 + 2⁻¹ ^ 89

/-- **With the loop, Pingo meets the premises of the game on attempts**, at `Z` times the price. -/
def LoopedMeets : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (Z α t : ℝ) (k n : ℕ),
  Γ.row ∈ rows → Γ.draws = exact Γ.row Γ.tw → #C ≤ Γ.row.f → 1 ≤ Z → 2 ≤ α → α ≤ 2 ^ 28 → 0 ≤ t → Lacks Γ C Z → Tails Γ C t →
  Nearby Γ.tw → Deep Γ.row k → 0 < n → (looped C h some k n).Meets (Good Γ C h) (figures Γ.row (Z * price k n) α t)

/-- **The game does not see the forms.** A player keeps its counts of calls, and under an equal test it keeps its chance to forge. -/
def Recast : Prop := ∀ (T : Test) (F : Forms T) (A : T.Player (Bytes × Sig)),
  (∀ q m, A.Calls q m → (F.player A).Calls q m) ∧
  (F.passes = T.passes → ∀ N deal, F.test.forgery N deal (F.player A) = T.forgery N deal A)

/-- **The calls of the forger.** -/
def LoopedCalls : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget) (L k n : ℕ), Γ.row ∈ rows → N.Holds A → ∀ o key,
  Law.Calls (fun _ => true) (forgerLooped C h some A N L k n o key) (N.calls + (64 * (L + 1) + 2) * N.a)

/-- **Forgery reduces to key-only forgery, with the loop.** The bound is that of `ToKeyOnly` at `Z` times the price. -/
def ToKeyOnlyLooped : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t α α' : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget) (L k n : ℕ), Γ.Proper C h (given deal pass) → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Lacks Γ C Z → Tails Γ C t → Deep Γ.row k → 0 < n →
  ∀ x, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forgerLooped C h some A N L k n) ≤ x →
  forgery Γ C A ≤ N.bound Γ.row R (Z * price k n) t α α' L x

/-- **Forgery under a key of stock pieces reduces to the two problems of ML-DSA-65, with the loop.** -/
def StockLooped : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Pieces ρ.N) (C : Finset (Fin ρ.N)) (x : K.ι)
  (some : 0 < ρ.active) (R Z t α α' : ℝ) (N : Budget) (L k n : ℕ),
  ρ ∈ rows → #C ≤ ρ.f → tw.Fit → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → Disjoint (K.holders x) C →
  (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h tw Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ A : Adversary (scheme Γ) (Forgery (types Γ)), N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Lacks Γ C Z → Tails Γ C t → Deep ρ k → 0 < n →
  let B := forgerLooped C (ownParts Γ C ()) some A N L k n
  forgery Γ C A ≤ N.bound ρ R (Z * price k n) t α α' L (World.rom.mlwe65 (planting K C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))

/-- **Forgery in numbers, with the loop.** The caps are read at `Z` times the price. -/
def LoopedInNumbers : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget) (x : Printed) (k n : ℕ), (Γ.row, x) ∈ lines → Γ.Proper C h (given deal pass) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A → 1 ≤ Z → Lacks Γ C Z → Tails Γ C t → Deep Γ.row k → 0 < n →
  let B := forgerLooped C h some A N (2 ^ 18) k n; let seen := deal.map fun d => (h.seen d.1, d.2)
  let y := max (decides seen (accepting B) + World.rom.stmsis65 (solving (seen.map (·.1)) B)) (1 / 2 ^ 192)
  (N.OnLine (Γ.row, x) (Z * price k n) t → forgery Γ C A ≤ 2 ^ (-91.6 : ℝ) + 2 ^ (0.588 : ℝ) * R * y) ∧
  (N.Wide (Γ.row, x) (Z * price k n) t → forgery Γ C A ≤ 2 ^ (-90.8 : ℝ) + 2 ^ (0.688 : ℝ) * R * y)
end Pingo
