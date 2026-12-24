import MoulinMajority.WithoutKeyFile.Algorithms.Model.CombinedKemSolver
import MoulinMajority.Model.Bytes.UniformRelay
/-! # The solvers behind approvals and the coordinator, with uniform private oracles

The claims on approvals name solvers that run the adversary behind the layer of approvals, and the combined claim sets
the coordinator in front as well. The solvers of MLWE and SelfTargetMSIS run the relay with uniform private oracles.
The solver against ML-KEM in the combined claim ends with a test on all pairs of stored shares, so its own calls grow
with the square of the messages. -/
open MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.Clean MoulinMajority.ManyKeys MoulinMajority.WithoutKeyFile.OnBytes
open MoulinMajority.UniformRelay
noncomputable section
namespace MoulinMajority.WithoutKeyFile.UniformRelay.Approved
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open MoulinMajority.WithoutKeyFile.OnBytes (End Play tested meeting front probed)
open Common (Layer Sends)
open Common.Hop (Flat)
open Moulin.Proof.Box (X)
open Moulin.Proof.Chain (Written)
variable {G : Setup} {α β Q I' Q' T : Type} {R : Q → Type} {R' : Q' → Type}

/-- The shape of Model/Bytes/UniformRelay, for an adversary whose calls of oracles o marks. -/
def Shape (L : Layer (Party G → Bytes) R α I' R' β) (o : Q → Bool) (o' : Q' → Bool)
    (F : ((Party G → Bytes) → Prog Q R α) → I' → Prog Q' R' β) (data : L.σ → T) (fits : T → Prop) (w : ℕ) : Prop :=
  (∀ A i, Quantum.Same (F A i) (L.run A i)) ∧ (∃ c, c 1 = 2 ∧ Hop.Shaped L o o' data fits c w 1 False) ∧ Flat L.ν ∧ ∀ z, L.V z ∈ kinds
/-- The routine of L reads data alone and makes at most two calls. Around an adversary with N messages, L makes at most
own N calls of its own, and its data meet fits N at each call of an oracle and at the end. -/
def Counted (L : Layer (Party G → Bytes) R α I' R' β) (o : Q → Bool) (o' : Q' → Bool) (data : L.σ → T) (fits : ℕ → T → Prop)
    (own : ℕ → ℕ) : Prop := ∃ ans c, c 1 = 2 ∧ L.Reads o o' data ans c ∧
  ∀ A N i, Sends o A N → (L.wrap (fits N) ans data i).Counted o o' A (own N)

variable (k : Kit G)
/-- The layer of approvals, which ends with the test of the aim that the output names. -/
abbrev layer (aim : α → OnBytes.Aim) := approvalLayer k fun o => tested (aim o)
/-- The layer of approvals, the map to the win and the layers down to ideal channels, above the layers L of a solver. -/
abbrev gated (aim : α → OnBytes.Aim) (L : Layer Unit (Move.Reply (G := G)) Win I' R' β) :=
  (layer k aim).comp ((Join.mapping (G := G) fun o : LayerOutput G α => o.2.1.2).comp ((reducer k Win).comp L))
/-- The same behind the coordinator. -/
abbrev coordinated (n : ℕ) (L : Layer Unit (Move.Reply (G := G)) Win I' R' β) :=
  (meeting k (coordinator (G := G) n) OnBytes.Aim).comp (gated k (fun o : End G => o.1) L)

/-- The answers of the oracles have finite types. -/
def Small (G : Setup) : Prop := (∀ β ∈ kinds, Finite β) ∧ (∀ x : Call G, isOra x → Reply x ∈ kinds) ∧
  ∀ x : Play G, x.isOra → x.Reply ∈ kinds
/-- The solvers of the claims on approvals. Those against ML-KEM are stated for each last step with at most 1,024 calls,
as the last steps of these claims are. -/
def UnderApprovals : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (aim : α → OnBytes.Aim), k.Ok → let C := G.caps
  (∀ κ, let up (A) := Clean.inner G κ (reduced (k := k) fun i => (·.2.1.2) <$> (layer k aim).run A i)
    Shape (gated k aim ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))))) isOra (fun _ => false)
      (fun A => (toMLWE C).run (up A))
      (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), (), (), (s.2.2.2.2.2.1.1, s.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.set))
      (Written C ·.2.2.2.2.2.2) (2 ^ 45) ∧
    Shape (gated k aim ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))))) isOra (fun _ => true)
      (fun A => (toSelfTarget C).run (up A))
      (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), (), (), (s.2.2.2.2.2.1.1, s.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.set))
      (Written C ·.2.2.2.2.2.2) (2 ^ 45)) ∧
  (∀ last : LayerOutput G α → State G → X Bool, (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) →
    let up (A) := (safe k false).run ((above k last).run ((layer k aim).run A))
    (∀ n h, Shape ((layer k aim).comp ((above k last).comp ((safe k false).comp (toKem k n h)))) isOra (fun _ => false)
      (fun A => (toKem k n h).run (up A)) (fun _ => ()) (fun _ => True) (2 ^ 42)) ∧
    Shape ((layer k aim).comp ((above k last).comp ((safe k false).comp (toMany k)))) isOra (fun _ => false)
      (fun A => (toMany k).run (up A)) (fun _ => ()) (fun _ => True) (2 ^ 42)) ∧
  (∀ p (o : LayerOutput G α) s, Law.Calls (fun _ => true) (event p o s) 1024) ∧
  ∀ o (s : State G), Law.Calls (fun _ => true) (unapproved o s) 1024
/-- The solvers of the combined claim. -/
def InCombined : Prop := ∀ (G : Setup) (k : Kit G) (n : ℕ), k.Ok → let C := G.caps
  (∀ κ, let up (A) := Clean.inner G κ (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i)
    Shape (coordinated k n ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))))) Play.isOra (fun _ => false)
      (fun A => (toMLWE C).run (up A))
      (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), (), (),
        (s.2.2.2.2.2.2.1.1, s.2.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.2.set)) (Written C ·.2.2.2.2.2.2.2) (2 ^ 52) ∧
    Shape (coordinated k n ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))))) Play.isOra (fun _ => true)
      (fun A => (toSelfTarget C).run (up A))
      (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), (), (),
        (s.2.2.2.2.2.2.1.1, s.2.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.2.set)) (Written C ·.2.2.2.2.2.2.2) (2 ^ 52)) ∧
  ∀ level, let L := SolverCalls.kemLayer k level n
    (∀ A, (toMany k).run ((safe k false).run ((probed k level).run (front k n A))) = L.run A) ∧
    Counted L Play.isOra (fun _ => false) (fun _ => ()) (fun _ _ => True) KemSolverCalls.own ∧ Flat L.ν ∧ ∀ z, L.V z ∈ kinds
def Shapes : Prop := (∀ G, Small G) ∧ UnderApprovals ∧ InCombined
end MoulinMajority.WithoutKeyFile.UniformRelay.Approved
