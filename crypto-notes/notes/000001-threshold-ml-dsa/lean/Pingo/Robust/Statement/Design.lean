import Pingo.Robust.Statement.Attempts
import Pingo.Robust.Statement.Shells
import Pingo.Rate.Statement

/-! # Robust Pingo on the game on attempts, and its end on a ramp

What the design fixes in the game of `Statement/Attempts` is that of `Pingo/Statement/Exact` and `Looped` (read these first), with two changes. A team is a
signer set with an exponent for each party, so a cheater's score is tested at its own challenge `c_j = X^(-a_j) c`, and radii are drawn from the shells with
two ends. A release asks of a cheater's score only that the equations of proofs/pingo.md allow it. The new equations allow no other score (`Sound`, with
`Pingo.ClosedEnds` for the closed forms). So `Z` is the one of that file, and no bound on forgery reads the new equations.

* `Met`: the premises of the game hold at `e_c e_s` for each signer, Lemma A of proofs/pingo-robust.md among them. `FromRotations` gives the lack and the tail
  at a challenge for each cheater.
* `InNumbers`: Games 7 to 9, with the cut and the audited draw of Game 6, on the three rows. `OnRamp` ends at MLWE and SelfTargetMSIS for a dealt key on a ramp,
  with the printed rotations and the bound of lean/Pingo/Rate/Statement.lean on the rate of the key check.

**What the game gives for free.** Exponents are fixed before the toss, or drawn by the game at the turn (`Statement/Late`). That the protocol's turn gives such a draw rests on Lemma T (b) and (e) and on
setting the hash at its opening, which are not joined here (single steps are in `Statement/Tosses`). The game also enforces the rule on releases, which the protocol gets from readers, proofs and points.

**Left out.** Games 1 to 6, so no claim here reads a message of the protocol or shows that the protocol is a player of this game. The price of samplers and masks in Game 6
(about 0.044 bit at 17 of 25) is not in these figures, and neither are the terms of Games 1 to 5, which lead the additive term of the scheme (`Statement/Figures`). Key generation, with
(A1) to (A4). Running time: the test is in closed form and the tilted draw is the loop of lean/Pingo/Statement/Looped.lean, whose work no count holds. The
fields `places`, `draws` and `deal` of the family are
not read. The exception of the lemma on rotations is paid here, as `f 2^(-169.9)` for each attempt. In `InNumbers` the rule `h` for handed values is free, so it has content only
if these leave the key hidden, and `OnRamp` fixes it. The floor `2⁻¹⁹²` lies far below what a solver with these calls reaches. -/
noncomputable section
namespace Pingo.Robust
open Classical Finset Function Real
open Common Coin Relation JointTest
open scoped ENNReal

/-- The rows 7 of 10, 13 of 19 and 17 of 25: a ramp, `N = 3 f + 1` and `T = 2 f + 1` active signers. -/
def rows : List Row := [Coin.rows[5], Coin.rows[8], Coin.rows[9]]
/-- The exact draws of lean/Pingo/Statement/Exact.lean, with the radius from the new shells. -/
def exact (r : Row) (tw : Twists) : Draws tw.W :=
  { Pingo.exact r tw with
    commit A x w e h := (fun y => (y.1, tw.turn w, y.2)) <$>
      look ((h.2.map Prod.fst).prod (within (Scores.shell (Scores.rank (e .u) (tw.shift w))))) fun z =>
        nonceLaw (images A) (x.party r 0) (latentOf (tw.turn w) z) }

variable (Γ : Family) (C : Finset (Party Γ))
section Test
open Looped (upperEnd lowerEnd halves)
variable {Γ} (A : Team Γ) (e : Party Γ → Option Early) (ω : Party Γ → Γ.tw.W) (c : Party Γ → Challenge)
/-- The forms of `Pingo.Looped`, at a challenge for each cheater: proper early values, `m⁺`, `m⁻`, the lack and one trial at the depth `k`. -/
def Able : Prop := ∀ j ∈ A.1 ∩ C, ¬ Γ.tw.void (ω j) ∧ ∃ x ∈ e j, x.Proper Γ.row (c j)
def roof : ℤ := ∑ j ∈ A.1 ∩ C, (e j).elim 0 (upperEnd Γ.row (c j) (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j)))
def ground : ℤ := ∑ j ∈ A.1 ∩ C, (e j).elim 0 (lowerEnd Γ.row (c j) (Γ.tw.matrix (ω j)) (Γ.tw.shift (ω j)))
def lackAt (v : ℤ) : ℝ≥0∞ := if Able C A e ω c then Γ.row.lack (Pingo.honest C A) (roof C A e ω c) (ground C A e ω c) v else 0
def trial (k : ℕ) : PMF (Option ((Party Γ → Γ.tw.W) × ℤ)) := do
  let ω ← unif (Party Γ → Γ.tw.W); let n ← Pingo.honest C A
  if (← unif (Fin (2 ^ k + 1))) = 0 then pure (some (ω, (← Γ.row.coinLaw) + n))
  else
    let K : ℤ := (← halves) - k
    let v := 256 * K + (← digitsLaw low high) + n
    pure (if Able C A e ω c ∧ (K < 0 ∧ Γ.row.v0 - roof C A e ω c ≤ v ∨ Γ.row.nE ≤ K ∧ v < Γ.row.v1 - ground C A e ω c)
      then some (ω, v) else none)
end Test

/-- What the design fixes in the game on attempts, with the loop at the depth `k` and at most `n` trials. -/
@[reducible] def test (h : Handed Γ) (some : 0 < Γ.row.active) (k n : ℕ) : JointTest.Test :=
  let T := Pingo.test Γ C h some; let D := Robust.exact Γ.row Γ.tw
  { T with
    Team := Team Γ × (Party Γ → ZMod 512)
    Latent := D.Held
    draw d k A i w := do
      let x ← D.fix; let y ← D.commit k.1.2 (d.2 i A.1.1) w x.1 x.2
      pure (y.2, parts y.1)
    score d _ A i z c := (fun y => (y.1, false)) <$> D.score (d.2 i A.1.1) c z
    passes A e ω c v s := (∀ j ∈ A.1.1 ∩ C, Looped.Proves e ω (back (A.2 j) c) j (s j)) ∧
      Γ.row.InWindow ((v + ∑ j ∈ A.1.1 ∩ C, s j : ℤ) : Score)
    tilted A e c := Looped.capped (trial C A.1 e (fun j => back (A.2 j) c) k) (Looped.ordinary C A.1) n
    safe A e ω c v := let c j := back (A.2 j) c
      Able C A.1 e ω c ∧ Γ.row.v0 - roof C A.1 e ω c ≤ v ∧ v < Γ.row.v1 - ground C A.1 e ω c
    crew A := T.crew A.1, rest d s A := T.rest d s A.1, off o A := T.off o A.1, toss A := T.toss A.1, total A := T.total A.1
    top A := T.top A.1, watched A := T.watched A.1, twist A := T.twist A.1 }
variable {Γ C} in
/-- The exponents are the second part of a team. -/
def exponents {h : Handed Γ} {some k n} : Turn (test Γ C h some k n) := Prod.snd

/-- For entries and challenges that are fixed before the strings, the lack has a mean mass of at most `Z - 1`. -/
def Lacks (Z : ℝ) : Prop := ∀ (A : Team Γ) e c, (∀ j, Fit (c j)) →
  mean (unif (Party Γ → Γ.tw.W)) (fun ω => ∑' v, lackAt C A e ω c v) ≤ .ofReal (Z - 1)
/-- With an independent honest total, the chance is at most `t` that each cheater has proper early values and a rotation that is not void, and `n_H + m⁺` or
`n_H + m⁻` passes 7.3 nats in size. -/
def Tails (t : ℝ) : Prop := ∀ (A : Team Γ) e c, (∀ j, Fit (c j)) →
  mean (unif (Party Γ → Γ.tw.W)) (fun ω => mean (Pingo.honest C A) fun n => ind (Able C A e ω c ∧
    ¬ ((|n + roof C A e ω c| : ℤ) * delta ≤ 7.3 ∧ (|n + ground C A e ω c| : ℤ) * delta ≤ 7.3))) ≤ .ofReal t
/-- The figures: the factor `e_c e_s` for each signer, and the moment of a release in Lemma 9 (e) of proofs/pingo.md. -/
def figures (r : Row) (Z α t : ℝ) : JointTest.Figures := { Scores.figures r Z α t with k := Robust.cutFactor * smoothFactor (1 / 2 ^ 110) }

/-- **The rows.** -/
def Rows : Prop := rows.map (fun r => (r.T, r.N)) = [(7, 10), (13, 19), (17, 25)] ∧
  ∀ r ∈ rows, r ∈ Coin.rows ∧ r.key = .ramp ∧ r.N = 3 * r.f + 1 ∧ r.T = 2 * r.f + 1 ∧ r.active = r.T

/-- **The design meets the premises of the game**, on each row of lean/Pingo/Coin/Statement/Rows.lean, for at most `f` corrupt parties and each order from 2 to `2²⁸`, at `Z` times the
price of the loop. -/
def Met : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (Z α t : ℝ) (k n : ℕ),
  Γ.row ∈ Coin.rows → #C ≤ Γ.row.f → 1 ≤ Z → 2 ≤ α → α ≤ 2 ^ 28 → 0 ≤ t → Lacks Γ C Z → Tails Γ C t →
  Looped.Nearby Γ.tw → Looped.Deep Γ.row k → 0 < n →
  Meets (test Γ C h some k n) (Scores.Good Γ C h) (figures Γ.row (Z * Looped.price k n) α t)

/-- **`Z` and the tail do not change.** The lemma on rotations gives the two bounds of proofs/pingo.md (`Scores.rowZ`, `Scores.rowTail`) at a challenge for each cheater. -/
def FromRotations : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)), Γ.row ∈ Coin.rows → #C ≤ Γ.row.f →
  Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) →
  Lacks Γ C (Scores.rowZ Γ.row + 2⁻¹ ^ 118) ∧ Tails Γ C (Scores.rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ))

/-- The caps in proofs/pingo.md of `2⁷²` attempts, `2⁶⁴` releases and `2¹⁸⁰` calls of the hash, a cap of its own of `2⁸⁰` calls of the game, a pick loop of `2¹⁸` rounds, and a loop for the
tilted draw that is deep and long enough (the depth 14 with 1,048,640 trials serves, by `Pingo.Depths`). -/
def Capped (r : Row) (N : Test.Counts) (q m k n : ℕ) : Prop :=
  N.a ≤ 2 ^ 72 ∧ N.s ≤ 2 ^ 64 ∧ N.L = 2 ^ 18 ∧ q ≤ 2 ^ 180 ∧ m ≤ 2 ^ 80 ∧ Looped.Deep r k ∧ 64 * (2 ^ k + 1) ≤ n

/-- **Games 7 to 9 in numbers.** One deal passes the check with chance `1/R`, and `y ≥ 2⁻¹⁹²` bounds key-only forgery. The term `2⁻¹⁵²` is a collision among the calls. -/
def InNumbers : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (N : Test.Counts) (q m k n : ℕ)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R y : ℝ) (A : Player (test Γ C h some k n)),
  Γ.row ∈ rows → #C ≤ Γ.row.f → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) →
  (∀ d ∈ deal.support, pass d → h.Fits C d.1 d.2) → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → Capped Γ.row N q m k n → A.Calls q m →
  1 / 2 ^ 192 ≤ y → keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger exponents N A) ≤ y →
  forgery exponents N (given deal pass) A ≤ 2 ^ (-94.8 : ℝ) + 2 ^ (0.302 : ℝ) * R * (y + 1 / 2 ^ 152)

/-- **The end on a ramp.** The dealer deals until all parts pass, the adversary gets the pieces of `f` parties around the corrupt ones, all estimates and the fraction, and `x` is
the chance of a forgery. The problems are ML-DSA-65's SelfTargetMSIS with two calls of the hash (the step to the published form with one oracle costs about
`q² 2⁻³⁸⁴`, `2⁻²⁴` at the cap, and has no term in this bound), and MLWE with a rounded secret of widths 7.2 and 1.475, or with continuous errors of
widths up to these. Both forms of MLWE are assumptions of their own, off the instance of ML-DSA-65. -/
def OnRamp : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N)) (some : 0 < ρ.active)
  (N : Test.Counts) (q m k n : ℕ), ρ ∈ rows → C ⊆ U → #U = ρ.f → Capped ρ N q m k n →
  let K := rampOf ρ; let shape := Rate.rampRule ρ; let deal := given (K.deal ρ shape) (AllPass ρ)
  let Γ := design ρ h Scores.printed Pair (deal.map Prod.swap)
  ∀ A : Player (test Γ C (K.handed shape U C) some k n), A.Calls q m →
  let B := forger exponents N A; let x := forgery exponents N deal A
  let st := World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)
  x ≤ 2 ^ (-94.8 : ℝ) + 2 ^ (0.4 : ℝ) * max (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) + st) (1 / 2 ^ 192) ∧
  ∀ a : ℝ × ℝ, 0 < a.1 → a.1 ≤ 7.2 → 0 < a.2 → a.2 ≤ 1.475 →
    x ≤ 2 ^ (-94.8 : ℝ) + 2 ^ (0.4 : ℝ) * max (mlweC a (normalForm (K.rounded U a (accepting B))) + st) (1 / 2 ^ 192)

end Pingo.Robust
