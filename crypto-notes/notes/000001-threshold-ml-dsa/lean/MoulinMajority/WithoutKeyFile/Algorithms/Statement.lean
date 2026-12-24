import MoulinMajority.Algorithms.Statement
import MoulinMajority.WithoutKeyFile.Algorithms.Model.UniformCap
/-! # Named circuits for the solvers, where only a new party needs a key file

These are the claims of `MoulinMajority/Algorithms` on approvals and on the coordinator, for the layer of `WithoutKeyFile/Model/Bytes/Approvals`.
Each solver that `approvals` and `combined` name has the distribution of a named circuit with four oracle calls for each of the
adversary's quantum calls. All limits in the header of `MoulinMajority/Algorithms/Statement` hold here: work is not counted, data lie in
quantum-accessible memory, private oracles assume a quantum-secure pseudorandom function, and calls of encapsulation and
decapsulation are not counted. No counted form covers this layer. Behind the coordinator the bound on the own calls of ML-KEM's solver
passes 2^128 from 2^57 messages and 2^161 at 2^73, and only the form with this square is stated here.

These steps are heavy as written. An approval of a resharing names a number of runs with no cap, and each solver writes a list of
that length, where a counter would serve. Each restart adds all links of its host to a list again, which can pass 2^136 entries at the
caps and which the coordinator's calls scan. The test for rare answers costs about 2^45 steps for each call of G by the coordinator, and no
solver reads its result. Decoding takes its polynomial by choice. The layer of the coordinator walks all its answers again at each step. The
shapes are stated for each aim and each last step with few calls, so they would also certify a last step that searches. `Aims` states
the bounds of the five claims at named aims and last steps, and a reader checks their text. -/
open MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.Clean MoulinMajority.ManyKeys MoulinMajority.WithoutKeyFile.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Algorithms
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open Common (Layer Sends)
open Moulin.Proof.Box (X)
open Moulin.Proof.Chain (Written)
open MoulinMajority.UniformRelay (kinds)
open MoulinMajority.WithoutKeyFile.UniformRelay.Approved
open MoulinMajority.Algorithms (IsAlgorithm GrowsWithin)
variable {G : Setup} {β I' Q' T : Type} {R' : Q' → Type}

/-- The bounds of the five claims on approvals, at named aims and named last steps, those of the combined game. The last steps for
certificates make no call. -/
def Aims : Prop :=
  (∀ (G : Setup) (k : Kit G), k.Ok →
    Approvals.Rare k (fun _ : Unit => tested (.inl (.shareModQ 0 0))) (event fun o s => SharesMisfiled o.2.2 s) fun _ _ _ => 0) ∧
  (Bounded (fun _ (o : ℕ × Bytes × Sig) => tested (.inl (.forged o.1 o.2.1 o.2.2))) fun _ => unapproved) ∧
  (∀ (G : Setup) (k : Kit G), k.Ok →
    Approvals.Rare k (fun _ : Unit => tested (.inl (.shareModQ 0 0))) (event fun o s => RunUnapproved o.2.2 s) fun _ _ _ => 0) ∧
  (Bounded (fun _ (o : ℕ × File) => tested (.inr (.inl o))) fun _ o s => outputWins o.2.1 o.2.2 s (.inr (.inl o.1))) ∧
  (Bounded (fun _ (o : ℕ × Report × File) => tested (.inr (.inr o))) fun _ o s => outputWins o.2.1 o.2.2 s (.inr (.inr o.1))) ∧
  ∀ (G : Setup) u (d : Hosts G) (s : State G) x, Law.Calls (fun _ => true) (outputWins u d s (.inr x)) 0
/-- The solvers of the claims on approvals. -/
def WithApprovals : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (aim : α → OnBytes.Aim), k.Ok → let C := G.caps
  (∀ κ, let up (A) := Clean.inner G κ (reduced (k := k) fun i => (·.2.1.2) <$> (layer k aim).run A i)
    IsAlgorithm (gated k aim ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))))) isOra (fun _ => false)
      (fun A => (toMLWE C).run (up A))
      (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), (), (), (s.2.2.2.2.2.1.1, s.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.set))
      (Written C ·.2.2.2.2.2.2) (2 ^ 45) ∧
    IsAlgorithm (gated k aim ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))))) isOra (fun _ => true)
      (fun A => (toSelfTarget C).run (up A))
      (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), (), (), (s.2.2.2.2.2.1.1, s.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.set))
      (Written C ·.2.2.2.2.2.2) (2 ^ 45)) ∧
  (∀ last : LayerOutput G α → State G → X Bool, (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) →
    let up (A) := (safe k false).run ((above k last).run ((layer k aim).run A))
    (∀ n h, IsAlgorithm ((layer k aim).comp ((above k last).comp ((safe k false).comp (toKem k n h)))) isOra (fun _ => false)
      (fun A => (toKem k n h).run (up A)) (fun _ => ()) (fun _ => True) (2 ^ 42)) ∧
    IsAlgorithm ((layer k aim).comp ((above k last).comp ((safe k false).comp (toMany k)))) isOra (fun _ => false)
      (fun A => (toMany k).run (up A)) (fun _ => ()) (fun _ => True) (2 ^ 42)) ∧
  (∀ p (o : LayerOutput G α) s, Law.Calls (fun _ => true) (event p o s) 1024) ∧
  ∀ o (s : State G), Law.Calls (fun _ => true) (unapproved o s) 1024
/-- The solvers of the combined claim. The bound on the own calls of the solver against ML-KEM grows with the square of the messages,
to 2^161 at 2^73 messages. -/
def WithCoordinator : Prop := ∀ (G : Setup) (k : Kit G) (n : ℕ), k.Ok → let C := G.caps
  (∀ κ, let up (A) := Clean.inner G κ (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i)
    IsAlgorithm (coordinated k n ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))))) Play.isOra (fun _ => false)
      (fun A => (toMLWE C).run (up A))
      (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), (), (),
        (s.2.2.2.2.2.2.1.1, s.2.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.2.set)) (Written C ·.2.2.2.2.2.2.2) (2 ^ 52) ∧
    IsAlgorithm (coordinated k n ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))))) Play.isOra (fun _ => true)
      (fun A => (toSelfTarget C).run (up A))
      (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), (), (),
        (s.2.2.2.2.2.2.1.1, s.2.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.2.set)) (Written C ·.2.2.2.2.2.2.2) (2 ^ 52)) ∧
  ∀ level, let L := SolverCalls.kemLayer k level n
    (∀ A, (toMany k).run ((safe k false).run ((probed k level).run (front k n A))) = L.run A) ∧
    ∃ ans, Hop.Growing L Play.isOra (fun _ => false) L.run (fun _ => ()) (fun _ _ => True) ans kinds 2 KemSolverCalls.own 4
/-- The solver against ML-KEM for one key and one ciphertext, behind the coordinator. `ManyKeys.Summed` leads to it, with one term for each
host and ciphertext, which is a loss of 2^59 at the caps. -/
def OneKemKey : Prop := ∀ (G : Setup) (k : Kit G) (m : ℕ) (h : Party G), k.Ok →
  ∀ level n, ∃ ans, Hop.Growing ((meeting k (OnBytes.coordinator (G := G) n) OnBytes.Aim).comp ((layer k fun o : End G => o.1).comp
      ((probed k level).comp ((safe k false).comp (toKem k m h))))) Play.isOra (fun _ => false)
    (fun A => (toKem k m h).run ((safe k false).run ((probed k level).run (front k n A)))) (fun _ => ()) (fun _ _ => True)
    ans kinds 2 KemSolverCalls.own 4
/-- The solvers of MLWE and SelfTargetMSIS in the claims on approvals, with the simulator that draws streams for the pairs of a
run's parties, and two tables (2^33.3 bits) for each other party at an abort that discloses keys. No cap bounds the parties. -/
def LightWithApprovals : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (aim : α → OnBytes.Aim), k.Ok → let C := G.caps
  (∀ κ, let up (A) := Clean.inner G κ (reduced (k := k) fun i => (·.2.1.2) <$> (layer k aim).run A i)
    IsAlgorithm (gated k aim (LightSimulator.deciding G κ)) isOra (fun _ => false)
      (fun A => (toMLWE C).run (up A))
      (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), (), (), (s.2.2.2.2.2.1.1, s.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.set))
      (Written C ·.2.2.2.2.2.2) (2 ^ 45) ∧
    IsAlgorithm (gated k aim (LightSimulator.solving G κ)) isOra (fun _ => true)
      (fun A => (toSelfTarget C).run (up A))
      (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), (), (), (s.2.2.2.2.2.1.1, s.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.set))
      (Written C ·.2.2.2.2.2.2) (2 ^ 45))
/-- The same in the combined claim. -/
def LightWithCoordinator : Prop := ∀ (G : Setup) (k : Kit G) (n : ℕ), k.Ok → let C := G.caps
  (∀ κ, let up (A) := Clean.inner G κ (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i)
    IsAlgorithm (coordinated k n (LightSimulator.deciding G κ)) Play.isOra (fun _ => false)
      (fun A => (toMLWE C).run (up A))
      (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), (), (),
        (s.2.2.2.2.2.2.1.1, s.2.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.2.set)) (Written C ·.2.2.2.2.2.2.2) (2 ^ 52) ∧
    IsAlgorithm (coordinated k n (LightSimulator.solving G κ)) Play.isOra (fun _ => true)
      (fun A => (toSelfTarget C).run (up A))
      (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), (), (),
        (s.2.2.2.2.2.2.1.1, s.2.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.2.set)) (Written C ·.2.2.2.2.2.2.2) (2 ^ 52))
/-- The layers above a solver L over ideal channels, behind approvals and behind the coordinator, with a cap on the entries of the relay
that a call reads. The cap counts entries and not bytes. -/
def CappedAbove (k : Kit G) (L : Layer Unit (Move.Reply (G := G)) Win I' R' β) (o' : Q' → Bool) (data : L.σ → T) (fits : T → Prop) :
    Prop :=
  (∀ (α : Type) (aim : α → OnBytes.Aim), GrowsWithin (gated k aim L) Approvals.isOra o'
    (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), data s.2.2.2))
    (fun N d => entries d.2.2.1 ≤ 2 ^ 19 * (N + 2) ∧ fits d.2.2.2) fun N => 2 ^ 45 * (N + 2)) ∧
  ∀ n, GrowsWithin (coordinated k n L) Play.isOra o'
    (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), data s.2.2.2.2))
    (fun N d => entries d.2.2.2.1 ≤ 2 ^ 26 * (N + 2) ∧ fits d.2.2.2.2) fun N => 2 ^ 52 * (N + 2)
/-- The caps hold for the solvers of MLWE and SelfTargetMSIS, over each of the two simulators. -/
def CappedData : Prop := ∀ (G : Setup) (k : Kit G) κ, k.Ok → let C := G.caps
  CappedAbove k ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C)))) (fun _ => false)
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
  CappedAbove k ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C)))) (fun _ => true)
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
  CappedAbove k (LightSimulator.deciding G κ) (fun _ => false) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
  CappedAbove k (LightSimulator.solving G κ) (fun _ => true) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)
end MoulinMajority.WithoutKeyFile.Algorithms
