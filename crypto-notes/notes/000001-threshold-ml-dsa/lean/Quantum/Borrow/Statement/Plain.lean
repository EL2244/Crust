import Quantum.Borrow.Statement
import Quantum.Lift.Statement.Prf
/-! # MLWE and MSIS with no oracle

The published problems have no hash. A solver beside H becomes a solver for them when a keyed family takes the place of
H, at the family's advantage as a PRF against quantum queries. After borrowing, one family from strings to blocks serves.
The identities hold for each family, and say something for a named one with a short key. It runs in superposition at
each query, and its cost is not counted. -/
noncomputable section
namespace Quantum.Borrow
open Classical Common Function
/-- A uniform matrix and no oracle. The hash is not used by the two problems. -/
def bare : World := ⟨Empty, fun _ => Unit, .closed, fun _ => pure 0, sample (unif _)⟩
variable (F : Family fun _ : Bytes => Out) {I α : Type}
/-- The program draws a key and computes the family in place of H. -/
def keyedBy (p : P α) : bare.Prog α := sample F.key >>= fun k => p.via fun x => pure (F.value k x)
/-- The signed advantage of the program against the family, with its calls sent to the challenge. -/
def term (p : P Prop) : ℝ :=
  F.gap .closed (fun _ => unif Out) (p.via fun x => call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Out) (Sum.inr x))
/-- The distinguisher: it makes the instance itself, runs the solver's circuit and checks the result. -/
def tester {S : Type} (A : Attacker I Bytes (fun _ => Out) α) (μ : PMF S) (f : Rho × Mat → S → I) (win : α → Rho × Mat → Prop) :=
  A.around (fun _ : Unit => do let a ← sample (unif (Rho × Mat)); let s ← sample μ; pure (f a s, a)) fun r a => pure (win r a)
/-- The solver's circuit with no oracle. -/
def keyedCircuit (A : Attacker I Bytes (fun _ => Out) α) : Attacker I Empty (fun _ => Unit) α := ⟨A.S, A.start, fun i =>
  .draw F.key fun k => (A.tree i).serve (fun x (u : Unit) => (·, u) <$> pure (F.value k x)) (fun a _ => pure a) ()⟩
def NoOracle : Prop := ∀ F : Family fun _ : Bytes => Out,
  (∀ χ (A : Attacker ((Rho × Mat) × Vec 6 Fq) Bytes (fun _ => Out) Prop),
    World.rom.mlwe χ (curry A.shadow) = bare.mlwe χ (fun a t => keyedBy F (A.shadow (a, t))) +
      term F ((tester A χ (fun a s => (a, image a.2 s)) fun r _ => r).shadow ()) -
      term F ((tester A (unif _) Prod.mk fun r _ => r).shadow ())) ∧
  (∀ b₁ b₂ (A : Attacker (Rho × Mat) Bytes (fun _ => Out) (Vec 5 Fq × Vec 6 Fq)),
    World.rom.msis b₁ b₂ A.shadow = bare.msis b₁ b₂ (fun a => keyedBy F (A.shadow a)) +
      term F ((tester A (pure ()) (fun a _ => a) fun r a => r ≠ 0 ∧ a.2.app r.1 + r.2 = 0 ∧ size (centred r.1) ≤ b₁ ∧
        size (centred r.2) ≤ b₂).shadow ())) ∧
  (∀ (I α S : Type) (A : Attacker I Bytes (fun _ => Out) α) (μ : PMF S) f win ok q d h,
    A.Meets (fun _ => true) ok q d h → (tester A μ f win).Meets (fun _ => true) ok q d h) ∧
  ∀ (I α : Type) (A : Attacker I Bytes (fun _ => Out) α) j q d h, A.Caps (fun _ => true) j q d h →
    (keyedCircuit F A).Caps (fun _ => true) 0 q d 0 ∧ ∀ i, keyedBy F (A.shadow i) = (keyedCircuit F A).shadow i
end Quantum.Borrow
