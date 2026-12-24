import MoulinMajority.WithoutKeyFile.Proof.Approvals.JoinAll
import MoulinMajority.WithoutKeyFile.Proof.Combined.MetLayer
/-! # The solvers of the combined claim

In front of each solver stand the coordinator beside the adversary and the layer of approvals. Each lattice solver is
the run of the named layers, with at most four calls for each call of an oracle and 2^52 calls for each message. No
clause caps the data of the wire's reduction or names an algorithm of the usual model. -/
open Common.Hop MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.ManyKeys
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove MoulinMajority.Reduction MoulinMajority.WithoutKeyFile.OnBytes
open Common (Layer)
variable {G : Setup}

/-- The coordinator, the approvals, the map to the win and the reduction, above the layers of a solver. -/
abbrev ahead {I' Q' α' : Type} {R' : Q' → Type} (k : Kit G) (n : ℕ) (L : Layer Unit (Move.Reply (G := G)) Win I' R' α') :=
  (meeting k (coordinator (G := G) n) Aim).comp ((approvalLayer k fun o : End G => tested o.1).comp
    ((Join.mapping (G := G) fun o : LayerOutput G (End G) => o.2.1.2).comp ((reducer k Win).comp L)))
/-- The solvers of MLWE and SelfTargetMSIS. -/
def Lattice : Prop := ∀ (G : Setup) (k : Kit G) (n κ : ℕ), k.Ok → let C := G.caps
  let up (A : CombinedAdversary G) := (keyFree C).run ((oneKey C κ).run ((simulator G).run (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i)))
  Solver (ahead k n ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))))) Play.isOra (fun _ => false)
    (fun A => (toMLWE C).run (up A))
    (fun s => ((), (), (), storeData s.2.2.2.1.2.2, (), (), (s.2.2.2.2.2.2.1.1, s.2.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.2.set))
    (Chain.Written C ·.2.2.2.2.2.2.2) 4 (2 ^ 52) False ∧
  Solver (ahead k n ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))))) Play.isOra (fun _ => true)
    (fun A => (toSelfTarget C).run (up A))
    (fun s => ((), (), (), storeData s.2.2.2.1.2.2, (), (), (s.2.2.2.2.2.2.1.1, s.2.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.2.set))
    (Chain.Written C ·.2.2.2.2.2.2.2) 4 (2 ^ 52) False

/-- The layers of the solver of ML-KEM. -/
abbrev kemLayer (k : Kit G) (level n : ℕ) := (meeting k (coordinator (G := G) n) Aim).comp ((approvalLayer k fun o : End G => tested o.1).comp
  ((probed k level).comp ((safe k false).comp (toMany k))))
/-- The run, the routine and the counts of ML-KEM's solver, but for its last step. -/
def KemRoutine : Prop := ∀ (G : Setup) (k : Kit G) (level n : ℕ), k.Ok →
  (∀ A, (toMany k).run ((safe k false).run ((probed k level).run (front k n A))) = (kemLayer k level n).run A) ∧
  ∃ (ans : _) (Inv : (kemLayer k level n).σ → Prop), (kemLayer k level n).Reads Play.isOra (fun _ => false) (fun _ => ()) ans (fun _ => 2) ∧
    (∀ i, Law.Spends (Sum.elim (fun _ => false) fun _ => true) ((kemLayer k level n).first i) (2 ^ 52) fun y _ => Inv y.2) ∧
    ∀ x s, ¬ Play.isOra x → Inv s →
      Law.Spends (Sum.elim (fun _ => false) fun _ => true) ((kemLayer k level n).host x s) (2 ^ 52) fun y _ => Inv y.2
end MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls
