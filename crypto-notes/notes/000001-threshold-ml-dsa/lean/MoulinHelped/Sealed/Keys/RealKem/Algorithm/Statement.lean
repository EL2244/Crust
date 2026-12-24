import MoulinHelped.Sealed.Keys.RealKem.Statement
import MoulinHelped.Sealed.Keys.Algorithm.Statement
/-! # The solvers for key runs of helped Moulin with a KEM that all can run, as quantum algorithms

The forger and the finder of keys in the bounds of `RealKem/Statement` are runs of one layer each, and so are the two solvers of IND-CCA2. Around each adversary with
capped calls, each is a named circuit with two calls in two layers for each call of the adversary. The last three claims say that the terms of
the quantum bounds are the advantages of these circuits. For the bound on keys and shares, the classical step that signs with a found key follows the circuit.

*Limits.* The header of `Keys/Algorithm/Statement` holds here: on codes, on private oracles that no lemma trades for a standard assumption, on memory and on work that is not
counted. Its sentences on calls of the KEM and on the secrets that the adversary got do not carry over. These points are new. The routine of the forger and of the finder reads the seeds of all keys and decapsulates the ciphertext that a call names, in
superposition, and this work is not counted. The solvers of IND-CCA2 hold all oracles of the scheme as private oracles, H among them, and forward each call to one of them, so
their routine reads no data. Their calls in the game of IND-CCA2 are classical and outside the counts here: `SolverCounted` has them. Their work has no count: as written each decapsulation scans the list of challenges, about
2^105 units of work at 2^54 steps and 2^39 ciphertexts and 2^138 at the cap of steps among 256 machines (2^149 among 2^20), which an index removes, and a reply to round 1 reads two answers of about 670 MB for each machine of the game, in the run or not (by hand). The game of IND-CCA2 has no oracle, so the counted calls of the solvers reach private oracles alone, no count here bounds their advantage, and nothing can be borrowed from H. Independent functions cost
work of about 4 q^2 for q calls, and a keyed function with a key of 256 bits is an assumption with a term of its own, so the prices of the search for coins in `RealKem/Statement` take these oracles as
free. On independent functions the term for coins is 1 from about 2^94 calls at S = 2^31 and 2^80 at S = 2^59, and the keyed function is due four times (by hand). Memory is not priced: each slot has a register of at least 2^30 qubits, and streams take 2^91 to 2^118 bytes (by hand). The solvers read the run keys, streams and pads of honest parties, over 300 GB for a reply to round 1 among 256 machines, and more as n grows (by hand). The functions of the KEM and the test of the goal are free code inside the
solvers, the routine of the forger and of the finder makes the key from its seed at each call, with no count, and the codes of answers are some one-to-one codes whose cost is not known. A test that searches all coins would meet the claims, and the two goals in use are decided by a scan of the log (by reading). The count of decapsulations
stops above the layer to the game. `RealKem/OneKey` names the circuits of the solvers for one key. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.RealKem
open MoulinMajority Common Common.Threshold

/-- The forger around the reduction is an algorithm, over each of the two simulators. -/
def ForgersAreAlgorithms : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) κ, G.Ok →
  (∃ ans, Hop.Growing ((unlayer K W).comp (KeyOnly.forgingAll G false κ)) Threshold.Move.isOracle (fun _ => true)
    (fun A => forgerLate G κ ((unlayer K W).run A))
    (fun s => ((s.1.1, s.1.2.1.1.pads, s.1.2.1.1.left, s.1.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2) ans kinds 1 (calls G) 1) ∧
  ∃ ans, Hop.Growing ((unlayer K W).comp (LightSimulator.forgingLate G false κ)) Threshold.Move.isOracle (fun _ => true)
    (fun A => (LightSimulator.forgingLate G false κ).run ((unlayer K W).run A))
    (fun s => ((s.1.1, s.1.2.1.1.pads, s.1.2.1.1.left, s.1.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2) ans kinds 1 (calls G) 1
/-- The same for the finder of keys around an adversary that names a secret. -/
def FindersAreAlgorithms : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) κ, G.Ok →
  (∃ ans, Hop.Growing ((exposing K W).comp (KeyOnly.findingAll G true κ)) Threshold.Move.isOracle (fun _ => true)
    (fun A => KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((exposing K W).run A)))
    (fun s => ((s.1.1, s.1.2.1.1.pads, s.1.2.1.1.left, s.1.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2) ans kinds 1 (calls G) 1) ∧
  ∃ ans, Hop.Growing ((exposing K W).comp (LightSimulator.findingLate G true κ)) Threshold.Move.isOracle (fun _ => true)
    (fun A => (LightSimulator.findingLate G true κ).run ((exposing K W).run A))
    (fun s => ((s.1.1, s.1.2.1.1.pads, s.1.2.1.1.left, s.1.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2) ans kinds 1 (calls G) 1
/-- A solver in the game of IND-CCA2 for many keys. -/
abbrev attacking {G : Setup} {α : Type} (K : MoulinHelped.Kem) (named : Bool) (W : Wire G) (win : Goal (layered W) α) (m : ℕ) :=
  (solver K named W win).comp (ManyKeys.toMany (kit K G m))
/-- Its own calls of private oracles for N steps: five in the last step, and for each step 14 for each machine and 5,120 more. -/
def solverCalls (G : Setup) (N : ℕ) : ℕ := 5 + (14 * G.n + 5120) * N
/-- Each solver is an algorithm, for each goal whose test makes at most five calls. The tests for forgeries and for secrets do. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G), G.Ok →
  (∀ (α : Type) named (win : Goal (layered W) α) m, (∀ a g, Law.Calls (fun _ => true) (win a g) 5) →
    ∃ ans, Hop.Growing (attacking K named W win m) Threshold.Move.isOracle (fun _ => false)
      (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named W win).run A)) (fun _ => ((), ())) (fun _ _ => True) ans kinds 1 (solverCalls G) 1) ∧
  (∀ a (g : Config (layered W)), Law.Calls (fun _ => true) (forged a g) 5) ∧ ∀ a g, Law.Calls (fun _ => true) (exposed W a g) 5
/-- The first term of `UnforgeableQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) κ (A : Attacker K W Claim) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h → let B := (unlayer K W).run A.shadow; let n := calls G N + 1 * h
  let J (C) := World.rom.nma65 true (forgerLate G κ B) = World.rom.nma65 true C
  Circuit ((unlayer K W).comp (KeyOnly.forgingAll G false κ)) A q d n (forgerLate G κ B) J ∧
  Circuit ((unlayer K W).comp (LightSimulator.forgingLate G false κ)) A q d n ((LightSimulator.forgingLate G false κ).run B) J
/-- The first term of `SecretQuantum` is the advantage of the finder's named circuit, followed by the classical step that signs, and the first term of
`SecretQuantumByFinder` is the advantage of this circuit alone. -/
def FinderInBound : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) κ pre (A : Attacker K W (Guess G)) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h → let B := (exposing K W).run A.shadow; let n := calls G N + 1 * h
  let J (C) := resigned G B pre κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171 ∧
    KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) = KeyOnly.recover C
  Circuit ((exposing K W).comp (KeyOnly.findingAll G true κ)) A q d n (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) J ∧
  Circuit ((exposing K W).comp (LightSimulator.findingLate G true κ)) A q d n ((LightSimulator.findingLate G true κ).run B) J
/-- Each of the two advantages in IND-CCA2 is the advantage of the named circuit of its solver. -/
def SolversInBound : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) (α : Type) named (win : Goal (layered W) α) m (A : Attacker K W α) q d h N, G.Ok →
  (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let L := attacking K named W win m; let n := solverCalls G N + 1 * h
  ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), ∀ b,
    let C := Hop.general L (fun _ => false) A b n 1 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 1 * q) (2 * 1 * d) n ((ManyKeys.toMany (kit K G m)).run ((solver K named W win).run A.shadow)) C ∧
      advantage K W named win m A.shadow = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
end MoulinHelped.Sealed.Keys.RealKem
