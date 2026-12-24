import Bridge.Game
import Bridge.Bound
import MoulinBinary.Stmt
/-! The bounds of Secure and SecureOn in the common game. -/
noncomputable section
namespace Bridge
open Threshold Threshold.Moulin Skel Processor
open Common.Threshold (Move Adversary)

variable {Ξ σ : Type} [Inhabited Ξ] (m₀ : Machine XQ σ) (m : Ξ → Machine XQ σ) (cost : Cmd XQ × Ξ → ℕ)
/-- The steps whose move has a cost. -/
def barred {W verify} : Move (scheme m₀ m W verify) → Bool
  | .step _ _ x => cost (move x) ≠ 0
  | _ => false
/-- For all families of committees and all adversaries in the common game that take no barred step and keep the five counts of Secure: both goals
have the bound of Secure, at the solvers that red makes from the adversary's reduction, and the solvers keep their caps. -/
def Bounds (red : (Moulin.Num → Com) → Prog (Cmd XQ × Ξ) Ans Forgery → (n k r g : ℕ) → Moulin.Red) : Prop :=
  ∀ W (A : Adversary (scheme m₀ m W Fips.verify) (Forged Ξ)) (q n k r g : ℕ) (γ : ℚ), (∀ d, (W d).Fit) → Spread γ → q ≤ cap → n ≤ 2 ^ 59 →
    Rational (A (first W)) → (A (first W)).Calls (barred m₀ m cost) 0 → (A (first W)).Calls (marked Cmd.isXof) q →
    (A (first W)).Calls (marked Cmd.isCall) n → (A (first W)).Calls (marked Cmd.isMake) k → (A (first W)).Calls (marked Cmd.isKeyRun) r →
    (A (first W)).Calls (marked Cmd.isKeygen) g →
    let all := q + 2 ^ 33 * (n + 1)
    let R := red W (reduce A) n k r g
    (∀ win ∈ [unexcused m₀ m W _, atHome m₀ m W _], (model m₀ m W _).adv rom (corrupt W) (named m₀ m W _ win) A ≤ bound R γ all n k r g) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)
/-- The parties run the program, and no step is barred. -/
def ProgramBound (code : Entry → Lang.Proc) (red : (Moulin.Num → Com) → Adv XQ → (n k r g : ℕ) → Moulin.Red) : Prop :=
  Bounds (codeMachine code) (fun _ : Unit => codeMachine code) (fun _ => 0) fun W A => red W (A.mapQ (·.1))
/-- The parties run the binaries. Each step names the binary and the calling program, and is barred as in SecureOn. The reduction names any pair
with the moves that make no call. -/
def BinaryBound {ι : Type} [Inhabited (ι × Caller Entry)] (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (Moulin.Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : ℕ) → Moulin.Red) : Prop :=
  Bounds (codeMachine code) (machine B code) (off B code) red

end Bridge
