import Common.Hops.Proof.SolverShape
import MoulinHelped.Model.KeyOnly
/-! The shape of the four solvers. Each solver is the run of one layer. It answers an oracle call from the matrix, the
coins of the seed and the points that it has written, by a value or by one call. For each message it makes at most
4,522 calls of its own, and its private oracles are uniform. -/
open Moulin.Proof.Box MoulinMajority.Reduction MoulinHelped.Clean
noncomputable section
namespace MoulinHelped.KeyOnly
open Classical Finset Shared.Games Moulin.Proof Common
open Shared.Gauss (Key)
open Common (Layer)
open Common.Hop (Flat)
open Moulin.Proof.Box (Ora X Caps)
open Moulin.Proof.Chain (Written)

/-- The simulator, which first trims the adversary's output. -/
def trimmed (G : Setup) (all : Bool) (_ : ℕ) := { simulator G with last := fun o z => (simulator G).last (trim all o) z }
/-- The layer that simulates key generation, with coins drawn among those that give the problem's rho. -/
def coreFor (C : Caps) : Layer Unit MoulinMajority.IdealSigner.Call.Reply Box.Output (Key × Mat) Ask.Reply Chain.Claim :=
  { keyFree C with first := fun i => (fun ω => ((), i.2, ω, none)) <$> sample (given (unif Omega) (rhoOf · = i.1)) }
/-- The simulated attempts, on an instance that holds rho. -/
def solverFor {β : Type} (C : Caps) (out : Chain.Claim → Chain.State → β) :
    Layer (Key × Mat) Ask.Reply Chain.Claim ((Key × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) β :=
  { solver C out with first := fun i => pure (i.1, .start i.1.2 i.2) }
/-- The forger as one layer. -/
def forging (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (trimmed G all κ).comp ((oneKey C κ).comp ((coreFor C).comp (solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
/-- The finder as one layer. -/
def finding (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (trimmed G all κ).comp ((oneKey C κ).comp ((keyFree C).comp (solver C fun o s => (o.2.find? (Finds s.A s.T ·)).getD 0)))

variable {G : Setup} {I' Q' β T : Type} {R' : Q' → Type}
/-- The types of the oracles' answers. -/
def kinds : List Type := [Out, Mat, Weights]
/-- The solver is the run of the layer. Its routine reads data alone and gives a value or the answer to one call. -/
def Shape (L : Layer Unit (Move.Reply (G := G)) Win I' R' β) (o' : Q' → Bool) (F : Adversary G Win → I' → Prog Q' R' β)
    (data : L.σ → T) (fits : T → Prop) : Prop :=
  (∀ A, F A = L.run A) ∧ Hop.Shaped L Move.isOra o' data fits (max · 1) 4522 1 False ∧ (Flat L.ν ∧ ∀ z, L.V z ∈ kinds) ∧
  ∀ x s, Move.isOra x → (∃ r, L.host x s = .ret (r, s)) ∨ ∃ (y : Q' ⊕ L.Z) (e : Two R' L.V y = x.Reply),
    Sum.elim o' (fun _ => true) y = true ∧ L.host x s = .ask y fun r => .ret (cast e r, s)
/-- The answers of the oracles have finite types. -/
def Small (G : Setup) : Prop := (∀ β ∈ kinds, Finite β) ∧ ∀ x : Move G, x.isOra → x.Reply ∈ kinds
/-- The forger, the finder and the solvers of MLWE and SelfTargetMSIS have this shape. -/
def Shapes : Prop := ∀ (G : Setup) κ, let C := G.caps; Small G ∧
  (∀ all, Shape (forging G all κ) (fun _ => true) (fun A => forger C (inner G all κ A))
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
    Shape (finding G all κ) (fun _ => true) (fun A => finder C (inner G all κ A))
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)) ∧
  Shape ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C)))) (fun _ => false) (fun A => (toMLWE C).run (Clean.inner G κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
  Shape ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C)))) (fun _ => true) (fun A => (toSelfTarget C).run (Clean.inner G κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)
end MoulinHelped.KeyOnly
