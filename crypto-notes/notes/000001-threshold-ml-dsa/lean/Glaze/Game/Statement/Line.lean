import Glaze.Game.Statement.Closed
import Cost.Statement.Machine

/-! # Glaze: the heavy draws as programs that count steps

The sampler of `Statement/Heavy` draws from named distributions on the line and computes with exact reals. Here a program of the step machine
(`Cost/Statement/Machine`) stands for one round of it, and a second one gives the output of `2²⁰` such rounds. If all fail this is a fixed value, where the written sampler makes a
plain draw. The programs draw uniform numbers alone, compute on integers and call nothing. A draw costs its bits, so the steps bound the bits drawn.

**Model.** A uniform number below any bound is one exact draw. Fair bits give it at this price on average only, so the bounds on each path are the model's (`Statement/LineBits` has them on fair bits).
A program depends on the row alone. The claims say that it exists. Its constants are floors of real numbers, which count in its length and which no claim computes.
In the proof each draw on the line is a rejection from uniform values with a cap on the tries, normal values come from a ladder of discrete Gaussians,
the mass of a cheater's tilt is a series in one number, and the reflections run at 98,304 binary places.

**Not covered.** No solver here is a program. The common branch of `tilted` still draws on the line in each attempt (`total`), and so do the parties whose code the solver
runs. The dealer's shape and check decide on exact reals. What `Statement/Closed` keeps ideal or void stays so. No claim here counts the heavy draws of a run (`Statement/LineCapped` does): at
`2⁷²` attempts they take at most `2^78.2` steps on average and `2¹⁵²` on the worst path, beside the term for the input. Bounds of other files that name `Row.written` keep the
sampler on exact reals. The controls reach one row. -/
noncomputable section
namespace Glaze.Game.Line
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Cost Cost.Val Heavy
open Finset hiding image
open Data (code)

/-- Uniform numbers up to a bound, or uniform bits, at the price of the bits. There are no subroutines. -/
def coins : Library where
  law | 0, u => (Common.unif (Fin (u.snd.nat + 1))).map fun x => num x.val | _, u => (Common.unif (Fin (2 ^ u.snd.nat))).map fun x => num x.val
  box _ _ := pure (num 0)
  fee | 0, u => u.snd.size | _, u => u.snd.nat
  toll _ := 0
instance : Data Entry := ⟨fun x => code (x.κ, x.a, x.j, x.j')⟩
instance : Data (Twist .spec) := ⟨fun w => code (α := (Fin 257 → Fin 129 → Spec.Words) × _) (w.word, w.coins, w.shift, w.shift')⟩
instance : Inhabited (Twist .spec) := ⟨⟨fun _ _ => 0, 0, 0, 0⟩⟩
section
variable {ρ : Row} (E : Library) (M : Cost.Code) (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal) (h : ℕ)
/-- The input: who cheats, the entries, the challenge and the number of honest signers. -/
def input : Val := code (fun l => l ∈ C, e, c, h)
/-- The result and the steps of a run. Any call gets the answer 0. -/
def ran : PMF (Val × ℕ) := fixed (fun _ => num 0) (run E M (input C e c h))
/-- The value that the result codes. -/
def gives (α : Type) [Data α] [Nonempty α] : PMF α := (ran E M C e c h).map fun r => decode r.1
end
/-- A toss with the opened sum. -/
abbrev Drawn (ρ : Row) := (Party ρ → Twist .spec) × ℤ
/-- The program has at most `2²⁵` symbols. On each input that can occur and on each path, the result is a code, after at most `T` steps beside `k` for each
bit of the input. -/
def Takes (E : Library) (ρ : Row) (α : Type) [Data α] (M : Cost.Code) (T k : ℕ) : Prop := M.size ≤ 2 ^ 25 ∧
  ∀ (C : Finset (Party ρ)) h e c, 1 ≤ h → h ≤ ρ.m → h + #C = ρ.T → Fit c →
    ∀ r ∈ (ran E M C e c h).support, Codes α r.1 ∧ r.2 ≤ T + k * (input C e c h).size

/-- A team gives these counts, and a pick is admissible. `Setting.test` hands the sampler these values alone, which is read off it and is no claim. -/
def Occur : Prop := (∀ (Γ : Setting) (U : PieceSet Γ.ρ) (A : Team Γ), Γ.ρ ∈ rows →
    1 ≤ #(A.1.1 \ U.1) ∧ #(A.1.1 \ U.1) ≤ Γ.ρ.m ∧ #(A.1.1 \ U.1) + #(A.1.1 ∩ U.1) = Γ.ρ.T) ∧
  ∀ (R : JointTest.Rules) k x (c : Fin 64 → Chal) j, R.pick k x c = some j → Fit (c j)
/-- Extraction reads entries under `2⁴³`, which make an input of at most `2¹⁹` bits. The second term is then under `2³⁷` for a round and `2⁵⁷` for the sampler. Over the
ideal check, entries have no bound. The parties whose code a solver runs enter short values, which no claim here states. -/
def InputFits : Prop := (∀ w, (∀ t, |(leafOf w).1.κ t| < 2 ^ 43) ∧ ∀ t, |(leafOf w).1.a t| < 2 ^ 43) ∧
  ∀ ρ ∈ rows, ∀ (C : Finset (Party ρ)) h (e : Party ρ → Option Entry) c, h ≤ ρ.m → Fit c →
    (∀ l, ∀ x ∈ e l, (∀ t, |x.κ t| < 2 ^ 43) ∧ ∀ t, |x.a t| < 2 ^ 43) → (input C e c h).size ≤ 2 ^ 19
/-- `M` takes `2⁶⁰` steps. It resembles the written round, and it lies within `2⁻²²⁰` of it. -/
def IsRound (ρ : Row) (M : Cost.Code) : Prop := Takes coins ρ (Option (Drawn ρ)) M (2 ^ 60) (2 ^ 18) ∧
  ∀ (C : Finset (Party ρ)) h e c, 1 ≤ h → h ≤ ρ.m → h + #C = ρ.T → Fit c →
    Resembles (gives coins M C e c h _) (oneRound C e c h) ∧ statDist (gives coins M C e c h _) (oneRound C e c h) ≤ 2⁻¹ ^ 220
/-- The setting of `Statement/Closed`, with heavy draws by the program `M`. -/
def coded (E : Library) (ρ : Row) (L : Finset (Party ρ) → Prop) (M : Cost.Code) : Setting := 
  ⟨ρ, .spec, ρ.dealer L, .spec ρ.T ρ.dev₂, fun C e c h => gives E M C e c h (Drawn ρ)⟩

/-- `M` gives the output of `2²⁰` rounds in `2⁸⁰` steps, and it covers the weights up to `2⁻²⁷²`. -/
def IsSampler (ρ : Row) (M : Cost.Code) : Prop := Takes coins ρ (Drawn ρ) M (2 ^ 80) (2 ^ 38) ∧
  (∃ M₁, IsRound ρ M₁ ∧ ∀ (C : Finset (Party ρ)) h e c, 1 ≤ h → h ≤ ρ.m → h + #C = ρ.T → Fit c →
    gives coins M C e c h _ = loop (gives coins M₁ C e c h _) (pure (default : Drawn ρ)) (2 ^ 20)) ∧
  CoversUpTo (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 272) (coded coins ρ ⊤ M).heavy
/-- **A round is a program, and so is the sampler.** `Statement/LineClosed` has the bounds on forgery at it. -/
def Programs : Prop := ∀ ρ ∈ rows, ∃ M, IsSampler ρ M
/-- **Controls, at 20 of 20.** The program that always fails takes one step and is no round, and the fixed value that ends the loop does not cover. -/
def FailingFails : Prop := Takes coins rows[11] (Option (Drawn rows[11])) (.num 0) 1 0 ∧ ¬ IsRound rows[11] (.num 0) ∧
  ¬ CoversUpTo (ρ := rows[11]) (R := .spec) (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 272) fun _ _ _ _ => pure default

end Glaze.Game.Line
