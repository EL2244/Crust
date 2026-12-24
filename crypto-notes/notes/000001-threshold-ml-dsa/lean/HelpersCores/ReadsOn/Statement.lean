import HelpersCores.Wire.Statement.Game
import Fips204.ReadsOn.Statement
/-! # Outside helpers on cores, where the last verifier reads on

The parties read SampleInBall on 256 bytes of X and go on with a lighter challenge if these run out.
The verifier of the forgery reads on (`whole` in `Fips204/ReadsOn`). The bound then holds up to the chance that the run
ends with a commitment hash whose answer is short. -/
noncomputable section
namespace HelpersCores.Wire.ReadsOn
open Classical Function Common
open Fips204 (Xof)
open NunatakCores (Profile Parties)
open NunatakCores.Plain (Widths Ok newKey bound)
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} {K : ℕ} (w : Widths) (H H' : Bytes → Out) (X : Xof) (Q : ℕ) (expandA : Rho → Mat)

/-- `play` up to its last test: the key, message and signature of the output, and whether the message is new. -/
def run (A : Player C K) : Prog (Wire.Step C K) Op.Reply ((PK × Bytes × Sig) × Prop) := do
  let key ← sample (each K fun _ => newKey expandA)
  let ((k, msg, σ), st) ← (A fun k => (key k).pub).serve (σ := Fin K → State C) (fun x st =>
    (fun r => (r.1.1, update st x.1 (r.1.2, r.2))) <$> (step w H Q (key x.1).pub (secrets w (key x.1) (st x.1).2) x.1 x.2 (st x.1).1).serve (σ := Below p Γ L) (fun
      | .inl y, u => sample (batch w H (key x.1) y u) | .inr y, u => (·, u) <$> call y) (st x.1).2) fun _ => (({}, {}), fun _ => {}, {}, {})
  pure (((key k).pub.pk, msg, σ), msg ∉ (st k).1.1.signed)
/-- The chance of a win with the parties at H and the last verifier at H'. -/
def winsAt (A : Player C K) : ℝ := (shape C K).real (unif _) do
  let ((pk, msg, σ), new) ← run w H Q expandA A
  pure ((← accepts (fun x => pure (H' x)) 55 pk msg σ) ∧ new)
/-- The chance that key, message and signature at the end of the run meet D. -/
def ends (A : Player C K) (D : PK × Bytes × Sig → Prop) : ℝ := (shape C K).real (unif _) ((fun o => D o.1) <$> run w H Q expandA A)
/-- The chance that the run ends with a commitment hash whose answer is short. -/
def finds (A : Player C K) : ℝ := ends w X.out Q expandA A fun o => _root_.ReadsOn.RunsOut X.out o.2.2.ct
/-- With one hash this is the design's game, and reading on costs `finds`. -/
def Step : Prop := ∀ (p : Profile) (Γ : Parties) (L : Locks) (C : Cast p Γ L) (w : Widths) (expandA : Rho → Mat) (Q K : ℕ) (A : Player C K),
  (∀ H, winsAt w H H Q expandA A = wins w H Q expandA A) ∧
  ∀ X : Xof, winsAt w X.out (_root_.ReadsOn.whole X) Q expandA A ≤ wins w X.out Q expandA A + finds w X Q expandA A
/-- The bound of `Wire.Unforgeable`. -/
def Lead : Prop := ∀ (p : Profile) (Γ : Parties) (L : Locks) (C : Cast p Γ L) (ε : ℝ) (w : Widths) (X : Xof) (expandA : Rho → Mat) (Q P K Qg : ℕ)
  [NeZero K] (A : Player C K), Ok p w → w.T = C.h + 1 → Γ.Ok → L.Ok ε → C.Ok → A.Asks Qg → 6 ≤ P →
  winsAt w X.out (_root_.ReadsOn.whole X) Q expandA A ≤ K * bound w X.out expandA Q (reduce w X.out Q expandA A) P + Qg * ε + finds w X Q expandA A
/-- The last test reads H' alone: a run is won only if its output passes the games' verifier at H'. The term is 0 if no string of 48 bytes has a short answer. -/
def Pins : Prop := ∀ (p : Profile) (Γ : Parties) (L : Locks) (C : Cast p Γ L) (w : Widths) (X : Xof) (expandA : Rho → Mat) (Q K : ℕ) (A : Player C K),
  (∀ H', winsAt w X.out H' Q expandA A ≤ ends w X.out Q expandA A fun o => fixed H' (accepts call 55 o.1 o.2.1 o.2.2) = PMF.pure True) ∧
  ((∀ x, ¬ _root_.ReadsOn.RunsOut X.out x) → finds w X Q expandA A = 0)
end HelpersCores.Wire.ReadsOn
