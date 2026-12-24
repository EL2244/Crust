import Common.Tools.Mean
/-! # A likely free choice cannot be blamed in one session

Honest code may let a party choose among values that pass every check. If it picks some value `v*` with chance `π`, a
cheater that always picks `v*` looks, to a judge of one session, like an honest party that happened to pick it. So a
judge that names the cheater with chance `δ` names the honest party with chance at least `π δ`.

**The model.** A session first draws all that comes before the choice (`rest`: coins, messages, the inputs of the other
parties), then the party's choice, then the rest of the session with the judge's verdict (`verdict`). Honest and corrupt
party differ only in the distribution of the choice: `honest w` and `cheat w` given `w`. The coin of the choice is fresh, so
nothing else changes.

The bound bites only where `π` is large. It is a product over what the cheater fixes: noise in the outer half of its range on
1,536 coefficients has `π = 2^-1536`, and refusing all 84 attempts of a session at a pass rate of 1/2 has `π = 2^-84`.
Beside an error of `2^-64` it protects a bias of about 64 bits. The premise must hold for every `w`, so `π = 0` for a choice
that a committed nonce decides.

**Ways out.** A choice that a committed seed fixes and the party cannot steer (the judge reads the seed), and many sessions, over which a
statistical test can separate the worlds at some rate of false alarms. -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common
open scoped ENNReal

/-- One session: draw what comes before the choice, then the choice, then the rest with the verdict. -/
def session {W V O : Type} (rest : PMF W) (choice : W → PMF V) (verdict : W → V → PMF O) : PMF O :=
  rest.bind fun w => (choice w).bind fun v => verdict w v

/-- The chance that a distribution on verdicts lies in the event `E`. -/
def chance {O : Type} (p : PMF O) (E : O → Prop) : ℝ≥0∞ := mean p fun o => ind (E o)

/-- **Free choices.** If the honest distribution of the choice gives each value at least `π` times the cheater's chance of it,
then every event of the verdict (such as "party `i` is named") has at least `π` times its corrupt chance in the honest
world. -/
def FreeChoice : Prop :=
  ∀ (W V O : Type) (rest : PMF W) (honest cheat : W → PMF V) (verdict : W → V → PMF O) (π : ℝ≥0∞),
    (∀ w v, π * cheat w v ≤ honest w v) → ∀ E : O → Prop,
      π * chance (session rest cheat verdict) E ≤ chance (session rest honest verdict) E

/-- The main case: a cheater that always picks `pick w`, a value that honest code picks with chance at least `π`. -/
def AlwaysOneValue : Prop :=
  ∀ (W V O : Type) (rest : PMF W) (honest : W → PMF V) (pick : W → V) (verdict : W → V → PMF O) (π : ℝ≥0∞),
    (∀ w, π ≤ honest w (pick w)) → ∀ E : O → Prop,
      π * chance (session rest (fun w => PMF.pure (pick w)) verdict) E ≤ chance (session rest honest verdict) E

/-- `n` sessions in a row. Each draws what comes before its choice from the state that the earlier sessions left, then
the choice, then the next state. The verdict reads the last state. -/
def sessions {S W V O : Type} (rest : S → PMF W) (choice : S → W → PMF V) (next : S → W → V → PMF S)
    (verdict : S → PMF O) : ℕ → S → PMF O
  | 0, s => verdict s
  | n + 1, s => (rest s).bind fun w => (choice s w).bind fun v =>
      (next s w v).bind (sessions rest choice next verdict n)

/-- **Many sessions.** Over `n` sessions with the same premise in each, the factor is `π ^ n`. -/
def ManyChoices : Prop :=
  ∀ (S W V O : Type) (rest : S → PMF W) (honest cheat : S → W → PMF V) (next : S → W → V → PMF S)
    (verdict : S → PMF O) (π : ℝ≥0∞), (∀ s w v, π * cheat s w v ≤ honest s w v) → ∀ (E : O → Prop) (n : ℕ) (s : S),
      π ^ n * chance (sessions rest cheat next verdict n s) E ≤ chance (sessions rest honest next verdict n s) E

end LowerBounds.Cheaters
