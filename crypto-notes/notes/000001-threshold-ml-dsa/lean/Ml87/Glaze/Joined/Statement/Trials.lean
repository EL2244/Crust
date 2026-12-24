import Ml87.Glaze.Common.Tools.GaussReject
import Ml87.Glaze.Joined.Statement.Numbers
-- A copy of `Glaze.Joined.Statement.Trials` at the constants of ML-DSA-87.
/-! # The joined form: the test of shortness

Section 2 of proofs/glaze-lean.md at the parameters `(70; 32; 60; 6.5)` of proofs/glaze-joined.md, and the test in section 5 of specs/glaze-joined.md. A prover masks `G a` by a wide Gaussian `y` and keeps a
trial by rejection. `TestSound` is lemma J1: a direction that is no short fraction passes rarely. `Ideally` is lemma J2 on the board: real trials cost a factor and a term against ideal ones, which read no direction.

**Exact here.** The draws of `y` and of the coin are exact, as in Theorem A. The entries of `G` have the law of the table of the specification. Its sums are roundings of real masses here, and no claim
shows that the last one is the printed 2,147,483,548. The board draws each `G` afresh. The step to the matrix that the transcript gives, with the term `Q_h 2⁻¹⁰⁰⁰`, is in `Statement/Extract`. The count of trials
shows, and the counts of second draws of the table do not. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.Gauss Classical Matrix Real
open Finset hiding image
open scoped ENNReal

/-! ## The matrix -/
/-- The running sums of `⌊2³¹ p₀⌋` and `⌊2³² p_x⌋`, for the masses `p_x` of the discrete Gaussian of deviation 32. -/
def sizes (x : ℕ) : ℕ := ∑ y ∈ range (x + 1), ⌊(if y = 0 then 2 ^ 31 else 2 ^ 32) * (gauss 32 0 y).toReal⌋₊
/-- An entry of `G`, from a word of 32 bits that is drawn again beyond the table. -/
def tableEntry : PMF ℤ := (given (Common.unif (Fin (2 ^ 32))) fun w => w.val / 2 < sizes 190).map fun w =>
  let s : ℤ := #{x ∈ range 190 | sizes x ≤ w.val / 2}; if w.val % 2 = 1 then -s else s
abbrev Wide := Matrix (Fin 70) (Fin 257) ℤ
def testMatrix : PMF Wide := each 70 fun _ => each 257 fun _ => tableEntry

/-! ## Trials -/
/-- The mask `y`, of deviation `σ = 60 · 32 · 4101`. -/
def testMask : PMF (Fin 70 → ℤ) := each 70 fun _ => gauss 7873920
/-- The bound `(1.1 σ)² · 70` on the squared length, which the verifier tests, and both bounds, which the prover tests. -/
def Bounded (z : Fin 70 → ℤ) : Prop := ∑ j, z j ^ 2 ≤ 5251282789294080
def Within (z : Fin 70 → ℤ) : Prop := Bounded z ∧ ∀ j, |z j| ≤ 4 * 7873920
/-- The verdict of a trial with the mask `y` and `z = y + G a`: a coin of chance `min(1, D_σ(z)/(6.5 D_σ(y)))`, and both bounds. -/
def keeps (y z : Fin 70 → ℤ) : PMF Bool :=
  (biased (.ofReal (min 1 (exp ((∑ j, (y j : ℝ) ^ 2 - ∑ j, (z j : ℝ) ^ 2) / (2 * 7873920 ^ 2)) / 6.5)))).map fun b => b ∧ Within z
/-- One trial on the direction `a`. A kept trial shows `G` and `z`. -/
def realTrial (a : Fin 257 → ℤ) : PMF (Option (Wide × (Fin 70 → ℤ))) := do
  let y ← testMask; let G ← testMatrix; let z := y + G *ᵥ a
  pure (if ← keeps y z then some (G, z) else none)
/-- An ideal trial. It is kept with the chance `p_b/6.5`, and then shows `G` and a value of `D_σ` within both bounds. -/
def idealTrial : PMF (Option (Wide × (Fin 70 → ℤ))) := do
  let z ← testMask; let G ← testMatrix
  pure (if (← biased (.ofReal (1 / 6.5))) ∧ Within z then some (G, z) else none)
/-- The first kept trial among `left` more, with its number, where the next one has the number `count`. -/
def trials {β : Type} {M : Type → Type _} [Monad M] (one : M (Option β)) : (left count : ℕ) → M (Option (ℕ × β))
  | 0, _ => pure none
  | left + 1, count => do (← one).elim (trials one left (count + 1)) fun x => pure (some (count, x))
/-- The test, real and ideal. Both stop after `2¹²` trials. -/
def realTest : Testing := fun a => trials (realTrial a) 4096 1
def idealTest : PMF (Option Trial) := trials idealTrial 4096 1

/-! ## Soundness -/
/-- The centred residues of `d x`. The vector `x` is *short* at `d` if their length is under `√P`, and then it stands for the fraction with these numerators and the denominator `d`. -/
def numerators (x : Fin 257 → Score) (d : ℕ) (t : Fin 257) : ℤ := (d * x t).valMinAbs
def ShortAt (x : Fin 257 → Score) (d : ℕ) : Prop := d ∈ Set.Icc 1 6 ∧ ∑ t, numerators x d t ^ 2 < prime
def Brief (x : Fin 257 → Score) : Prop := ∃ d, ShortAt x d
/-- The centred residues of `y + G x` meet the bound of the verifier. -/
def Slips (x : Fin 257 → Score) (y : Fin 70 → Score) (G : Wide) : Prop := Bounded fun j => (y j + ∑ t, G j t * x t).valMinAbs
/-- **Lemma J1.** If `x` is not short and `y` is fixed, the test passes with a chance of at most `2^(-196.4)` over the matrix. -/
def TestSound : Prop := ∀ x y, ¬ Brief x → mean testMatrix (fun G => ind (Slips x y G)) ≤ 2 ^ (-196.4 : ℝ)
/-- **The fraction does not depend on the denominator.** -/
def OneFraction : Prop := ∀ x d d', ShortAt x d → ShortAt x d' → ∀ t, d' * numerators x d t = d * numerators x d' t
/-- **Control.** A seventh is not short, and it passes with a chance of at least `2⁻¹⁹⁷`. -/
def SeventhPasses : Prop := let x : Fin 257 → Score := Pi.single 0 7⁻¹
  ¬ Brief x ∧ 2 ^ (-197 : ℝ) ≤ mean testMatrix fun G => ind (Slips x 0 G)

/-! ## Hiding -/
/-- `p_b`, the chance that `D_σ` meets both bounds. -/
def passing : ℝ := (testMask.toOuterMeasure {z | Within z}).toReal
/-- **One trial** (lemma A4 (a)). On a direction of length at most 4,101 a kept outcome has at most its ideal mass, and a drop at most `1 + clip/(6.5 - p_b)` times its ideal chance, for `clip = 2⁻⁸⁵`. -/
def OneTrial : Prop := ∀ a : Fin 257 → ℤ, ∑ t, a t ^ 2 ≤ 4101 ^ 2 →
  (∀ x, realTrial a (some x) ≤ idealTrial (some x)) ∧ realTrial a none ≤ .ofReal (1 + 2⁻¹ ^ 85 / (6.5 - passing)) * idealTrial none
/-- **The mask is spread.** Each value of `y` modulo `P` has a mass of at most `2⁻¹¹⁰⁰`, and under each matrix and direction a trial is kept with a chance of at most `1/6.5`. -/
def MaskSpread : Prop := (∀ u : Fin 70 → Score, mean testMask (fun y => ind (∀ j, (y j : Score) = u j)) ≤ 2⁻¹ ^ 1100) ∧
  ∀ v : Fin 70 → ℤ, (testMask.bind fun y => keeps y (y + v)) true ≤ .ofReal (1 / 6.5)
/-- `exp Λ_z` and the first term of `ε_z`, for at most `Qt` tests. -/
def trialFactor (Qt : ℕ) : ℝ := exp (2 * Qt * 6.5 * 2⁻¹ ^ 85 / (passing * (6.5 - passing)))
def trialLoss (Qt : ℕ) : ℝ := exp (-Qt / 5)
/-- **The price in numbers.** The 7.3 trials that Lemma A4 (a) of proofs/glaze-joined.md prints as the mean give `p_b = 0.89`, and a bound from the moments serves here. -/
def TrialFigures : Prop := 0.48 ≤ passing ∧ passing ≤ 1 ∧ ∀ Qt, trialFactor Qt ≤ exp (Qt / 2 ^ (82.8 : ℝ))
variable {Γ : Setting} {τ τ' : Testing} {S : Session Γ}
/-- The same adversary beside another rule for the test, move by move. -/
def recast {α : Type} (A : Adversary (scheme₂ Γ τ S) α) : Adversary (scheme₂ Γ τ' S) α := fun x =>
  let move (y : Move (scheme₂ Γ τ' S)) : Prog (Move (scheme₂ Γ τ' S)) Move.Reply y.Reply := call y
  (A x).via fun | .oracle y => move (.oracle y) | .step i run y => move (.step i run y) | .ideal c y => move (.ideal c y) | .corrupt _ => pure none
/-- `Qt` bounds the tests: a block proves once at each honest party. Lemma A4 (a) of proofs/glaze-joined.md counts the members of a set outside `T - 1` corrupt
parties. Here all honest parties count, and `Qt = 9 Qa` serves on each line. -/
def Setting.Tests (Γ : Setting) (C : Finset (Party Γ.ρ)) (Qa Qt : ℕ) : Prop := ∀ S r, Γ.Δ.listed S r → (Γ.ρ.N - #C) * Qa ≤ Qt * (Γ.line r).K
/-- **Lemma J2 on the board** (Game 6), over each session. -/
def Ideally : Prop := ∀ (Γ : Setting) (S : Session Γ) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qt : ℕ) (A : Adversary (scheme₂ Γ realTest S) (Forgery (types Γ))),
  Γ.Tests C n.Qa Qt → advantage₂ n C A ≤ trialFactor Qt * advantage₂ (τ := fun _ => idealTest) n C (recast A) + trialLoss Qt
/-- **The recast keeps the counts**, and `Qt = 9 Qa` bounds the tests on the lines of the table. -/
def RecastCounts : Prop := (∀ (Γ : Setting) τ τ' S (n : Numbers) (A : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))), Counted₂ n A → Counted₂ (τ := τ') n (recast A)) ∧
  ∀ (Γ : Setting) C Qa, Γ.OnLines → Γ.Tests C Qa (9 * Qa)

end Glaze.Game.Joined
