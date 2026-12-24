import MoulinMajority.Sealed.OnBytes.Moves.Statement
import MoulinMajority.Sealed.OnBytes.Algorithm.Statement
import MoulinMajority.LateNames.Light.Statement
/-! # The solvers for the sealed game on bytes with key runs as quantum algorithms

The forger and the finder of keys in the bounds of `Moves/Statement` are runs of one layer each: the relay, the reduction and the solver over ideal channels. So are the two solvers of
IND-CCA2 behind the relay. The routine of each layer answers a call of an oracle by at most three calls. Around each adversary with capped calls, each is a named circuit with six calls in six layers
for each call in superposition and three calls for each classical one. For the forger and the finder this holds under each one-to-one code of the answers in a finite group, and for the solvers of
IND-CCA2 under some such code. The count does not tell calls of H from private calls, so the term for key-only forgery is to be read at six calls of H for each call in superposition. The last three
claims say that the terms of the three quantum bounds are the advantages of these circuits, with N = M steps of the adversary. For the bound on keys and shares the classical step that signs with a found key
follows the circuit, and its calls are not counted.

*Limits.* The headers of `OnBytes/Algorithm/Statement` and `Sealed/Keys/RealKem/Algorithm/Statement` hold here: quantum-accessible memory with an index, exact draws, private random oracles that no lemma
trades for a standard assumption, and no count of memory or work. The figures of the first on the relay stand. Those of the second on independent functions fall by about 1.6 bits, since each call counts three times here. The routine of the relay reads the public keys, the hashes of the committees and a private mask, and finds the point that an input
names by a choice. The routine of the forger and of the finder reads the seeds of all keys and decapsulates the ciphertext that a call names, in superposition. The solvers of IND-CCA2 hold all oracles of the scheme,
H among them, as private oracles, their calls in that game are classical and outside the counts here, and that game has no oracle, so no count here bounds their advantage. The KEM and the test of the goal
are free code inside the solvers. At 128 machines and 2^59 steps the own calls are about 2^82.2 for the forger and the finder, and 2^71.6 for each solver of IND-CCA2, and at 2^15 machines about 2^84.9 and 2^78.0 (by hand).

The points in which `Keys/Algorithm/Statement` differs from the headers that it inherits hold here too: no circuit reaches one key or ML-KEM, the forms `By` have no circuit, the KEM is free code whose hashes count apart
from H, and the work of the relay falls on the solvers of IND-CCA2 as well. Its figures by hand are not computed anew, and the six layers for each layer cost 0.6 bits beyond its four. `Algorithm/MoreStatement` has the claims under each code, on the choice of the relay and on the calls of the solvers. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Common Common.Threshold

/-- The types of the answers of all oracles. -/
def kinds : List Type := OnBytes.kinds ++ [Ct, Moves.Short, Fin 4 → Stream, Pad, Fin 62 → Fin 256, Fin 2 → Fin 256]
/-- The calls of the reduction and of the solver below it for one step: 1,576 for each machine, 435,600 more, and 4,522 for each of at most 1,926 moves in the game. -/
def stride (G : Setup) : ℕ := 1576 * G.n + 435600 + 4522 * 1926
/-- The own calls for N steps. The relay adds one call and one step for each machine and twelve calls for each step, and the first and last steps cost three charges of 4,522. -/
def calls (G : Setup) (N : ℕ) : ℕ := 4522 * 3 + G.n + stride G * G.n + (12 + stride G) * N
/-- The forger around the relay and the reduction is an algorithm, over each of the two simulators. -/
def ForgersAreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ, G.Ok →
  (∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.unlayer K (wire G)).comp (KeyOnly.forgingAll G false κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => forgerLate G κ ((RealKem.unlayer K (wire G)).run ((relay T K G _).run A)))
    (fun s => ((s.1.1, s.1.2.1), (s.2.1.1, s.2.1.2.1.1.who, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 3 (calls G) 6) ∧
  ∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.unlayer K (wire G)).comp (LightSimulator.forgingLate G false κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => (LightSimulator.forgingLate G false κ).run ((RealKem.unlayer K (wire G)).run ((relay T K G _).run A)))
    (fun s => ((s.1.1, s.1.2.1), (s.2.1.1, s.2.1.2.1.1.who, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 3 (calls G) 6
/-- The same for the finder of keys around an adversary that names a secret. -/
def FindersAreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ, G.Ok →
  (∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.exposing K (wire G)).comp (KeyOnly.findingAll G true κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((RealKem.exposing K (wire G)).run ((relay T K G _).run A))))
    (fun s => ((s.1.1, s.1.2.1), (s.2.1.1, s.2.1.2.1.1.who, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 3 (calls G) 6) ∧
  ∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.exposing K (wire G)).comp (LightSimulator.findingLate G true κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => (LightSimulator.findingLate G true κ).run ((RealKem.exposing K (wire G)).run ((relay T K G _).run A)))
    (fun s => ((s.1.1, s.1.2.1), (s.2.1.1, s.2.1.2.1.1.who, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 3 (calls G) 6
/-- A solver behind the relay, in the game of IND-CCA2 for many keys. -/
abbrev attacking {G : Setup} {α : Type} (T : Site) (K : MoulinMajority.Kem) (named : Bool) (win : Goal (layered (wire G)) α) (m : ℕ) :=
  (relay T K G α).comp ((RealKem.solver K named (wire G) win).comp (ManyKeys.toMany (RealKem.kit K G m)))
/-- Its own calls of private oracles for N steps: five once and one for each machine, 16 for each machine and 4,200 more for each step and for each read of the directory, and twelve more for each step. -/
def solverCalls (G : Setup) (N : ℕ) : ℕ := 5 + G.n + (16 * G.n + 4200) * G.n + (16 * G.n + 4212) * N
/-- Each solver is an algorithm, for each goal whose test makes at most five calls. The three tests in use do. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem), G.Ok →
  (∀ (α : Type) named (win : Goal (layered (wire G)) α) m, (∀ a g, Law.Calls (fun _ => true) (win a g) 5) →
    ∃ ans, Hop.Growing (attacking T K named win m) Threshold.Move.isOracle (fun _ => false)
      (fun A => (ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire G) win).run ((relay T K G α).run A)))
      (fun s => ((s.1.1, s.1.2.1), (), ())) (fun _ _ => True) ans kinds 3 (solverCalls G) 6) ∧
  (∀ a (g : Config (layered (wire G))), Law.Calls (fun _ => true) (forged a g) 5 ∧ Law.Calls (fun _ => true) (forgedHere a g) 5) ∧
  ∀ a g, Law.Calls (fun _ => true) (RealKem.exposed (wire G) a g) 5
/-- The solver F has a named circuit over the layer L around A, under some code of the answers and under each one-to-one code. It is an algorithm with six
calls in six layers for each call of A in superposition and n classical calls, and its run meets P. -/
def Circuit {I Q α I' α' : Type} {R : Q → Type} (L : Common.Layer I R α I' (fun _ : Bytes => Out) α') (A : Quantum.Attacker I Q R α) (q d n : ℕ)
    (F : I' → Prog Bytes (fun _ => Out) α') (P : (I' → Prog Bytes (fun _ => Out) α') → Prop) : Prop :=
  let Under (W : Type) [Fintype W] [AddCommGroup W] (code : (β : Type) → β → W) (side : (z : L.Z) → L.V z → W) : Prop := ∀ b,
    let C := Hop.general L (fun _ => true) A b n 3 (Hop.codes (fun _ => code Out) side)
    Hop.Algorithm L.ν (fun _ => true) code side (2 * 3 * q) (2 * 3 * d) n F C ∧ P fun i => aside L.ν (C.shadow i)
  (∃ (W : Type) (_ : Fintype W) (_ : AddCommGroup W), ∃ code side, Under W code side) ∧
  ∀ (W : Type) [Fintype W] [AddCommGroup W] code side, Function.Injective (code Out) → (∀ z, Function.Injective (side z)) → Under W code side
/-- The first term of `UnforgeableQuantum` and of `UnforgeableHereQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ (A : Attacker T K G Claim) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let B := (RealKem.unlayer K (wire G)).run ((relay T K G _).run A.shadow); let n := calls G N + 3 * h
  let P (C) := World.rom.nma65 true (forgerLate G κ B) = World.rom.nma65 true C
  Circuit ((relay T K G _).comp ((RealKem.unlayer K (wire G)).comp (KeyOnly.forgingAll G false κ))) A q d n (forgerLate G κ B) P ∧
  Circuit ((relay T K G _).comp ((RealKem.unlayer K (wire G)).comp (LightSimulator.forgingLate G false κ))) A q d n ((LightSimulator.forgingLate G false κ).run B) P
/-- The first term of `SecretQuantum` is the advantage of the finder's named circuit, followed by the classical step that signs. -/
def FinderInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ pre (A : Attacker T K G (Guess G)) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let B := (RealKem.exposing K (wire G)).run ((relay T K G _).run A.shadow); let n := calls G N + 3 * h
  let P (C) := resigned G B pre κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171
  Circuit ((relay T K G _).comp ((RealKem.exposing K (wire G)).comp (KeyOnly.findingAll G true κ))) A q d n (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) P ∧
  Circuit ((relay T K G _).comp ((RealKem.exposing K (wire G)).comp (LightSimulator.findingLate G true κ))) A q d n ((LightSimulator.findingLate G true κ).run B) P
/-- Each of the two advantages in IND-CCA2 is the advantage of the named circuit of its solver. -/
def SolversInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) named (win : Goal (layered (wire G)) α) m (A : Attacker T K G α) q d h N, G.Ok →
  (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let L := attacking T K named win m; let n := solverCalls G N + 3 * h; let B := (relay T K G α).run A.shadow
  ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), ∀ b,
    let C := Hop.general L (fun _ => false) A b n 3 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 3 * q) (2 * 3 * d) n ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire G) win).run B)) C ∧
      RealKem.advantage K (wire G) named win m B = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
end MoulinMajority.Sealed.OnBytes.Moves.Making
