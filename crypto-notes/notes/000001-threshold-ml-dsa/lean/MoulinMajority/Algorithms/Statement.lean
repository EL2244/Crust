import MoulinMajority.Model.Bytes.UniformCap
import MoulinMajority.Model.Bytes.UniformLight
import MoulinMajority.Model.Bytes.KemQueries
import MoulinMajority.Model.Bytes.UniformKem
import Common.Hops.Statement.Growing
/-! # Named circuits for the solvers on bytes

The bounds `OnBytes.unforgeable`, `OnBytes.approvals` and `OnBytes.combined` name their solvers around the adversary's classical
shadow. Each of these solvers has the distribution of the run of written layers, and that run is a reduction in the sense of
`Common.Hop.Reduction`: around a quantum adversary it is a named circuit with four oracle calls for each of the adversary's.
The solvers of strong unforgeability are not covered here. `Fronts` sets any layer in front. Calls of H and of private oracles share one count.

Calls of oracles are counted, and work is not, so a layer that searches would meet the same form, and a reader checks the
layers' text. These steps need care. Streams that give a stated dither, the coins that give ρ and exact Gaussians are drawn
with no error. `Counted` samples the streams of a dither exactly, takes the Gaussian sampler as a premise, and has no form for
approvals alone. The first simulator draws streams for all pairs of
parties of the game (2^32.3 bits a pair, and no cap bounds the parties), and the light one for the pairs of a run's parties. Lists stand for indexed tables, and each step as written
reads them whole. The last steps of ML-KEM's solver test all names of runs and all pairs of stored shares, ask whether a key
exists (which interpolation of the honest shares decides), and ask about all searches for a cover. Behind the coordinator, all
solvers run the search for a cover that the adversary names, at each batch. The calls of encapsulation and decapsulation
that the solvers against ML-KEM make in their games are not among these counts, and `KemQueries` and `OneKemKeyQueries` bound them loosely: 2^121 at 2^90 messages on
the wire and 2^111 in the combined claim, against the usual 2^64. One message can force a decapsulation, so no count lies under the messages.

More steps are heavy as written, and none of them searches for a secret. An approval of a resharing names a number of runs with no cap,
and each solver behind approvals writes a list of that length, so one message can force unbounded work where a counter would serve.
Each restart adds all links of its host to a list again, which the coordinator's calls scan. The test for rare answers costs about 2^45
steps for each call of G by the coordinator. Decoding, the fit of a list and the parsing of parts take their values by choice, where
interpolation and a parser would serve.

The data that a call reads lie in quantum-accessible memory. They grow with the messages, within the caps of `CappedData`.
The private oracles are random functions on byte strings, so a circuit that must compute them assumes a quantum-secure
pseudorandom function in their place (`Quantum/Statement/Built`), and no bound has a term for it. One answer may be a stream of
2^25 bytes, so four calls can cost 2^20 times a short call of the adversary. The counts are products of loose caps, and the bytes are
computed at eight streams an entry, with addresses left out. At 2^90
messages they allow 2^132.5 own calls (2^135 behind approvals) and 2^137 bytes of data, and in the combined claim 2^125 calls and 2^127 bytes,
with 2^120 calls for the solvers against ML-KEM (`KemLinear`). The combined claim names the solver for many keys, and the step to one key
costs one term for each ciphertext and host, 2^59 at its caps.
No cap bounds the messages behind approvals. `Counted` charges steps under its premises. -/
open MoulinMajority.Approvals MoulinMajority.Clean MoulinMajority.ManyKeys MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.Algorithms
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open MoulinMajority.OnBytes (End Play tested meeting front probed)
open Common (Layer Sends)
open Common.Hop (Flat)
open Moulin.Proof.Box (X)
open Moulin.Proof.Chain (Written)
open MoulinMajority.UniformRelay MoulinMajority.UniformRelay.Approved
variable {G : Setup} {α β Q I' Q' T : Type} {R : Q → Type} {R' : Q' → Type}

/-- The solver F has the distribution of the run of L under each host. That run answers a call of an oracle with at most two
calls, and makes at most w (N + 2) oracle calls of its own for N messages. -/
def IsAlgorithm (L : Layer (Party G → Bytes) R α I' R' β) (o : Q → Bool) (o' : Q' → Bool)
    (F : ((Party G → Bytes) → Prog Q R α) → I' → Prog Q' R' β) (data : L.σ → T) (fits : T → Prop) (w : ℕ) : Prop :=
  (∀ A i, Quantum.Same (F A i) (L.run A i)) ∧ ∃ ans, Hop.Reduction L o o' L.run data fits ans kinds 2 w 4
/-- The forger, the finder of keys, the solvers of MLWE and SelfTargetMSIS, and the solver against ML-KEM for each last step with at
most 1,024 calls, as those of `OnBytes.unforgeable` are (`LastSteps`). -/
def OnTheWire : Prop := LastSteps ∧ ∀ (G : Setup) (k : Kit G), k.Ok → let C := G.caps; let w := 2 ^ 40 + (2 ^ 30 + 1) * 4522;
  (∀ κ all, IsAlgorithm ((UniformRelay.reducer k Win).comp (KeyOnly.forging G all κ)) ByteMove.isOra (fun _ => true)
      (fun A => KeyOnly.forger C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
    IsAlgorithm ((UniformRelay.reducer k Win).comp (KeyOnly.finding G all κ)) ByteMove.isOra (fun _ => true)
      (fun A => KeyOnly.finder C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w) ∧
  (∀ κ, IsAlgorithm ((UniformRelay.reducer k Win).comp ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))))) ByteMove.isOra (fun _ => false)
      (fun A => (toMLWE C).run (Clean.inner G κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
    IsAlgorithm ((UniformRelay.reducer k Win).comp ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))))) ByteMove.isOra (fun _ => true)
      (fun A => (toSelfTarget C).run (Clean.inner G κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w) ∧
  ∀ (α : Type) (last : α → State G → X Bool), (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) →
    IsAlgorithm ((above k last).comp ((safe k false).comp (toMany k))) ByteMove.isOra (fun _ => false)
      (fun A => (toMany k).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ => True) (2 ^ 40)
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
to at most 2^162 at 2^73 messages, and `KemLinear` has a linear one. -/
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
/-- The solver against ML-KEM for one key and one ciphertext, to which `OnBytes.one_kem_key` leads, on the wire and behind the
coordinator. -/
def OneKemKey : Prop := ∀ (G : Setup) (k : Kit G) (m : ℕ) (h : Party G), k.Ok →
  (∀ (α : Type) (last : α → State G → X Bool), (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) →
    IsAlgorithm ((above k last).comp ((safe k false).comp (toKem k m h))) ByteMove.isOra (fun _ => false)
      (fun A => (toKem k m h).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ => True) (2 ^ 40)) ∧
  ∀ level n, ∃ ans, Hop.Growing ((meeting k (OnBytes.coordinator (G := G) n) OnBytes.Aim).comp ((layer k fun o : End G => o.1).comp
      ((probed k level).comp ((safe k false).comp (toKem k m h))))) Play.isOra (fun _ => false)
    (fun A => (toKem k m h).run ((safe k false).run ((probed k level).run (front k n A)))) (fun _ => ()) (fun _ _ => True)
    ans kinds 2 KemSolverCalls.own 4
/-- The four solvers of ML-DSA and its problems, with a simulator that draws streams for the pairs of parties of a run
alone. An abort that discloses keys still draws two tables of streams (2^33.3 bits) for each party outside the run. -/
def OverLightSimulator : Prop := ∀ (G : Setup) (k : Kit G) κ, k.Ok → let C := G.caps; let w := 2 ^ 40 + (2 ^ 30 + 1) * 4522
  (∀ all, IsAlgorithm ((UniformRelay.reducer k Win).comp (LightSimulator.forging G all κ)) ByteMove.isOra (fun _ => true)
      (fun A => KeyOnly.forger C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
    IsAlgorithm ((UniformRelay.reducer k Win).comp (LightSimulator.finding G all κ)) ByteMove.isOra (fun _ => true)
      (fun A => KeyOnly.finder C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w) ∧
  IsAlgorithm ((UniformRelay.reducer k Win).comp (LightSimulator.deciding G κ)) ByteMove.isOra (fun _ => false) (fun A => (toMLWE C).run (Clean.inner G κ (reduced (k := k) A)))
    (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
  IsAlgorithm ((UniformRelay.reducer k Win).comp (LightSimulator.solving G κ)) ByteMove.isOra (fun _ => true) (fun A => (toSelfTarget C).run (Clean.inner G κ (reduced (k := k) A)))
    (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w
/-- The solvers of MLWE and SelfTargetMSIS in the claims on approvals, with the light simulator. -/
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
/-- The run of L meets `Hop.Growing`: two calls for a call of an oracle, four in the usual model, at most own N calls of its own
and data that meet fits N, for N messages. -/
def GrowsWithin (L : Layer (Party G → Bytes) R α I' R' β) (o : Q → Bool) (o' : Q' → Bool) (data : L.σ → T) (fits : ℕ → T → Prop)
    (own : ℕ → ℕ) : Prop := ∃ ans, Hop.Growing L o o' L.run data fits ans kinds 2 own 4
/-- The layers on bytes above a solver L over ideal channels, with a cap on the entries of the relay that a call reads. The cap
counts entries and not bytes. -/
def CappedOnWire (k : Kit G) (L : Layer Unit (Move.Reply (G := G)) Win I' R' β) (o' : Q' → Bool) (data : L.σ → T) (fits : T → Prop) :
    Prop :=
  GrowsWithin ((UniformRelay.reducer k Win).comp L) ByteMove.isOra o' (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), data s.2))
    (fun N d => entries d.1 ≤ 2 ^ 19 * N ∧ fits d.2) (fun N => (2 ^ 40 + (2 ^ 30 + 1) * 4522) * (N + 2))
/-- The same on bytes, behind approvals and behind the coordinator. -/
def CappedAbove (k : Kit G) (L : Layer Unit (Move.Reply (G := G)) Win I' R' β) (o' : Q' → Bool) (data : L.σ → T) (fits : T → Prop) :
    Prop := CappedOnWire k L o' data fits ∧
  (∀ (α : Type) (aim : α → OnBytes.Aim), GrowsWithin (gated k aim L) Approvals.isOra o'
    (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), data s.2.2.2))
    (fun N d => entries d.2.2.1 ≤ 2 ^ 19 * (N + 2) ∧ fits d.2.2.2) fun N => 2 ^ 45 * (N + 2)) ∧
  ∀ n, GrowsWithin (coordinated k n L) Play.isOra o'
    (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), data s.2.2.2.2))
    (fun N d => entries d.2.2.2.1 ≤ 2 ^ 26 * (N + 2) ∧ fits d.2.2.2.2) fun N => 2 ^ 52 * (N + 2)
/-- The caps hold for the layers of the claims above, over each of the two simulators. -/
def CappedData : Prop := ∀ (G : Setup) (k : Kit G) κ, k.Ok → let C := G.caps
  (∀ all, CappedOnWire k (KeyOnly.forging G all κ) (fun _ => true)
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
    CappedOnWire k (KeyOnly.finding G all κ) (fun _ => true)
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)) ∧
  CappedAbove k ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C)))) (fun _ => false)
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
  CappedAbove k ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C)))) (fun _ => true)
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
  (∀ all, CappedOnWire k (LightSimulator.forging G all κ) (fun _ => true)
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
    CappedOnWire k (LightSimulator.finding G all κ) (fun _ => true)
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)) ∧
  CappedAbove k (LightSimulator.deciding G κ) (fun _ => false)
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
  CappedAbove k (LightSimulator.solving G κ) (fun _ => true)
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)
/-- The calls that the solver for one key makes in its game, on the wire and behind the coordinator. -/
def OneKemKeyQueries : Prop := ∀ (G : Setup) (k : Kit G) (m : ℕ) (h : Party G), k.Ok →
  (∀ (α : Type) last, Asks (α := α) ByteMove.isOra (fun A => (toKem k m h).run ((safe k false).run ((above k last).run A))) (2 ^ 31)) ∧
  ∀ level n, Asks Play.isOra (fun A => (toKem k m h).run ((safe k false).run ((probed k level).run (front k n A)))) (2 ^ 38)
/-- The solvers against ML-KEM in the combined claim, for many keys and for one, are also the runs of layers whose last step repeats no
call of a private oracle. Their own calls are linear in the messages. This lowers the count of calls alone: as written the step still
walks up to 2^161 pairs at 2^73 messages, and it keeps one answer for each pair key, up to 2^145 bytes, which no cap counts. `KemQueries` and
`OneKemKeyQueries` count the calls in the game. -/
def KemLinear : Prop := ∀ (G : Setup) (k : Kit G) (level n : ℕ), k.Ok → (∃ ans, Hop.Reduction (kemOnce k level n) Play.isOra (fun _ => false)
    (fun A => (toMany k).run ((safe k false).run ((probed k level).run (front k n A)))) (fun _ => ()) (fun _ => True) ans kinds 2 (2 ^ 47) 4) ∧
  ∀ m h, ∃ ans, Hop.Reduction ((meeting k (OnBytes.coordinator (G := G) n) OnBytes.Aim).comp ((layer k fun o : End G => o.1).comp
      (noRepeat ((probed k level).comp ((safe k false).comp (toKem k m h)))))) Play.isOra (fun _ => false)
    (fun A => (toKem k m h).run ((safe k false).run ((probed k level).run (front k n A)))) (fun _ => ()) (fun _ => True) ans kinds 2 (2 ^ 47) 4
/-- Programs that act alike on tables of H, as a solver, the run of its layers and its circuits do, have one advantage in the four
problems and one chance in each game, as those on ML-KEM are. So a bound may be read at the circuits. -/
def SameAdvantage : Prop :=
  let Alike {I Q β : Type} {R : Q → Type} (b : Bool) (D D' : I → Prog Q R β) := ∀ i, Quantum.SameOnTables (fun _ => b) (D i) (D' i)
  (∀ D D', Alike false D D' → Chain.mlwe D = Chain.mlwe D') ∧
  (∀ D D', Alike true D D' → Shared.Gauss.selfTarget D = Shared.Gauss.selfTarget D') ∧
  (∀ D D', Alike true D D' → KeyOnly.nma D = KeyOnly.nma D') ∧ (∀ D D', Alike true D D' → KeyOnly.recover D = KeyOnly.recover D') ∧
  ∀ (I Q β : Type) (R : Q → Type) (Γ : Game I R β) D D', Alike false D D' → Γ.chance D = Γ.chance D'
end MoulinMajority.Algorithms
