import Ml87.Pingo.Statement.Attempts
import Ml87.Pingo.Statement.Rows
import Ml87.Pingo.Statement.Base.Family
/-! # Pingo on ML-DSA-87, in the game on attempts (Games 7 to 9 of proofs/pingo.md)

What Pingo fixes in the game on attempts is that of `Pingo/Statement/Exact`, with the constants of `Statement/Rows` and of `checked`, and a list of the sets
that can be active. A signer draws a
uniform unit vector and rounds it, draws the radius from the chi distribution within its shell, and gets nonce and score from the latent. `Meets` and `FromRotations`
are the claims of lean/Pingo/Scores/Statement/Meets.lean on the 28 rows. `Core` joins them with `Forges` and the figures of the rows, at the `2¹⁸` rounds of
proofs/pingo.md and with no cap on calls of the hash.

**Premises of `Core`.** The deal fits what the proof hands out (`Fits`: the rests of the honest members of each listed set sum to the key plus a known vector, and each passes the
key check in real arithmetic), which K4 and K5 of Lemma K give (proofs/pingo-keys.md; on teams and on pairs and a triangle by the proof of Lemma 1 in
proofs/glaze-helpers-whole.md). The strings under twist meet the lemma on computed rotations, which `Scores.Printed` shows of the printed program.

**What the adversary knows.** It gets `t` and the handed values, and the key-only term is given both. The rule `h` for these values is free. So `Core` has content only if
`h.rests` is cheap and the values leave the key hidden, and it models static corruption only if they show the parts of the corrupt parties, which `Fits` does not ask.
`Statement/Stock` and `Statement/Ramp` fix the dealer and `h`. An empty list and the key zero meet the premises with no content, and strings that are all void stop each attempt beside a cheater.

**Left out.** Games 1 to 6 of proofs/pingo.md, so no claim reads messages, masks, locks, the engine, the tests on inputs, the refusal of a context or key
generation: the adversary is a player of the game on
attempts under one dealt key. One call `last` for one honest active signer marks a message, also on a void attempt, and `T`, approvals and idle signers enter no game. The integer programs, among them the key check, and the samplers. The cost of the forger: running time is not counted, the tilted draw and the test are
one step each, and at `2⁷²` attempts it may make `q + 2⁹⁶` calls of the hash (`ForgerCalls`). The written rules take `2²³` steps a round, about `2⁹⁹` in all at 13 rounds and `2¹¹³` at the cap, and the rests
at 17 of 25 about `2¹¹¹` and `2¹²⁵` (computed). No claim says that a released sum gives a valid signature, or how often. As in
lean/Pingo/Scores/Statement/Meets.lean, the radius has a floor at 8 and the exception of the lemma on rotations is paid here, as
`f 2^(-169.9)` for each attempt. The cap on rounds is a factor, where Lemma 11 of proofs/pingo.md adds `ε_post`. In `Core` the rules of steering are free, so it
has content only for cheap rules. -/
noncomputable section
namespace Ml87.Pingo
open Classical Finset Function MeasureTheory Real _root_.Pingo
open Common Coin
open _root_.JointTest (parts images nonceLaw look Passes real keyOnly)

/-- What the key check reads of a part, with `κ` over `ϖ`, `B = B̃/ϖ` and `ω² = max(960²/V₂, 32 · 941²/V₁, 1/99)`. -/
def checked (r : Row) (b : ℕ) (x : Part) : Glaze.Checked 15 where
  poly := x.rest
  kappa m := (Relation.whole x.kappa m : ℤ) / varpi
  dev p := √(if p.val < 7 then (variances r b).1 else (variances r b).2 : ℕ)
  round := 16
  reserve := max (max (960 ^ 2 / (variances r b).2) (32 * 941 ^ 2 / (variances r b).1)) (1 / 99)
  len := Relation.dev r
/-- The signer of the padded latent at the challenge `c`. -/
def party (r : Row) (b : ℕ) (x : Part) (c : Challenge) : Glaze.Party (15 * 256) 256 := (checked r b x).party fun k => c k
/-- Steps 3 and 5: the rank and the rounded direction, then the radius in the shell of the toss and the nonce. Real values are held as their distribution given all
that was computed from them. -/
def drawn (r : Row) (b : ℕ) (tw : Twists) (A : Mat) (x : Part) (w : tw.W) : PMF (Nonce × Held) := do
  let u ← Scores.shift
  let a ← look (Glaze.sphereLaw 257) fun x => Squares.direction fun t => ⌊2 ^ 80 * x t⌋
  let y ← look (a.2.prod (radiusLaw (Scores.shell (Scores.rank u (tw.shift w))))) fun z => nonceLaw (images A) (party r b x 0) (latentOf (tw.turn w) z)
  pure (y.1, tw.turn w, y.2)
/-- Step 7: the score at a challenge. -/
def scored (r : Row) (b : ℕ) (x : Part) (c : Challenge) (h : Held) : PMF ℤ :=
  (·.1) <$> look h.2 fun z => Scores.scoreLaw ((party r b x c).padded (latentOf h.1 z))

variable (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (listed : Team Γ → Prop)
/-- For each listed set, the rests of its honest members sum to the key plus a known vector, and each passes the key check. Nothing is asked of the parts of corrupt parties. -/
def Fits (d : Dealt Γ) (s : Pair) : Prop := ∀ A, listed A →
  ∑ i ∈ A.1 \ C, (d.2 i A.1).pair = real s + h.rests (h.seen d) A ∧ ∀ i ∈ A.1 \ C, Passes (checked Γ.row Γ.bits (d.2 i A.1)) 60 54.9
/-- The deal fits, and the matrix has even cosets. -/
def Good (d : Dealt Γ) (k : KeyOnly.Key) : Prop := Fits Γ C h listed d k.2 ∧ Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 k.1.2
/-- What Pingo fixes in the game on attempts. The bit `cannot prove` is always false, since a failed proof is priced before this game. -/
@[reducible] def test : Test where
  Known := Dealt Γ
  Open := h.Open
  seen := h.seen
  Team := {A // listed A}
  Member := Party Γ
  Twist := Γ.tw.W
  Latent := Held
  Entries := Party Γ → Option Relation.Early
  Toss := Party Γ → Γ.tw.W
  Proof := Party Γ → ℤ
  crew A := A.1.1 \ C
  bits := Γ.bits
  rules _ := Γ.rules
  dev _ := (√((variances Γ.row Γ.bits).1 + 256), √((variances Γ.row Γ.bits).2 + 256))
  rest d _ A i := (d.2 i A.1.1).pair
  off o A := h.rests o A
  draw d k A i w := (fun y => (y.2, parts y.1)) <$> drawn Γ.row Γ.bits Γ.tw k.1.2 (d.2 i A.1.1) w
  score d _ A i z c := (·, false) <$> scored Γ.row Γ.bits (d.2 i A.1.1) c z
  coin _ := Γ.row.flagged
  toss _ := unif _
  passes A e ω c v n := (∀ j ∈ A.1.1 ∩ C, n j ∈ provable e ω c j) ∧ Γ.row.InWindow ((v + ∑ j ∈ A.1.1 ∩ C, n j : ℤ) : Score)
  total A := do let E ← Γ.row.flagged; pure (E.1 + (← honest C A.1), E.2)
  tilted A e c := if h : tsum (tilt C A.1 e c) ≠ 0 ∧ tsum (tilt C A.1 e c) ≠ ⊤ then .normalize _ h.1 h.2 else pure (Classical.arbitrary _)
  top A := upsilonInf (honest C A.1)
  safe A e ω c v := Open C A.1 e ω c ∧ Γ.row.v0 - top C A.1 e ω c ≤ v ∧ v < Γ.row.v1 - bottom C A.1 e ω c

/-- **Pingo with exact draws meets the premises of the game on attempts**, on each row, for at most `f` corrupt parties, each list of sets and each order from 2 to `2²⁸`,
given bounds on the lack and the tail. -/
def Meets : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (listed : Team Γ → Prop) (Z α t : ℝ),
  (Γ.row, Γ.bits) ∈ rows → #C ≤ Γ.row.f → 1 ≤ Z → 2 ≤ α → α ≤ 2 ^ 28 → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  (test Γ C h listed).Meets (Good Γ C h listed) (Scores.figures Γ.row Z α t)

/-- **The two bounds, from the lemma on rotations.** -/
def FromRotations : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)), (Γ.row, Γ.bits) ∈ rows → #C ≤ Γ.row.f →
  Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) →
  Scores.Lacks Γ C (Scores.rowZ Γ.row + 2⁻¹ ^ 118) ∧ Scores.Tails Γ C (Scores.rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ))

/-- The bound for `a` attempts, `s` releases, `q` calls of the hash and `m` calls of the game, with `x` for key-only forgery. The first line holds the matrix that is not good and
`ε_mid`. The factor `e^0.2801` holds `Z`, the cut, smoothing and the cap on rounds over all attempts, and the last term is for two messages with one `μ`. -/
def bound (ρ : Row) (a s q m : ℕ) (R α x : ℝ) : ℝ :=
  2⁻¹ ^ 290 + (1 + 2⁻¹ ^ 80) * a * ((q + 2 ^ 32 * (m + 2)) / 2 ^ 8000 + 2⁻¹ ^ 202 + ρ.f * 2 ^ (-169.9 : ℝ)) +
    exp (0.2801 + 0.51 * s * α * eps ^ 2) * (R * (x + (q + 2 ^ 27 * m + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / α)

/-- **Games 7 to 9 on the 28 rows**, for at most `2⁷²` attempts. The dealer deals until the key passes a check, which one deal does with chance `1/R`. -/
def Core : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (listed : Team Γ → Prop) (a s q m : ℕ)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R α : ℝ) (A : (test Γ C h listed).Player (Bytes × Sig)),
  (Γ.row, Γ.bits) ∈ rows → #C ≤ Γ.row.f → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) →
  (∀ d ∈ deal.support, pass d → Fits Γ C h listed d.1 d.2) → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 →
  a ≤ 2 ^ 72 → 2 ≤ α → α ≤ 2 ^ 28 → A.Calls q m → let T := test Γ C h listed; let N : Test.Counts := ⟨a, s, 2 ^ 18⟩
  T.forgery N (given deal pass) A ≤ bound Γ.row a s q m R α (keyOnly (deal.map fun d => (h.seen d.1, d.2)) (T.forger N A))

end Ml87.Pingo
