import MoulinHelped.Sealed.OnBytes.Keys.Statement
import MoulinHelped.Sealed.OnBytes.Algorithm.Statement
import MoulinHelped.LateNames.Light.Statement
/-! # The solvers for the sealed game of helped Moulin on bytes with key generation as quantum algorithms

The forger and the finder of keys in the bounds of `Keys/Statement` are runs of one layer each: the relay, the reduction and the solver over ideal channels. So are the two solvers of
IND-CCA2 behind the relay. The routine of each layer answers a call of an oracle by at most two calls. Around each adversary with capped calls, each is a named circuit with four calls in four layers
for each call in superposition and two calls for each classical one. For the forger and the finder this holds under each one-to-one code of the answers in a finite group, and for the solvers of
IND-CCA2 under some such code (`Algorithm/MoreStatement` has each one-to-one code of their private answers). The count does not tell calls of H from private calls, so the term for key-only forgery is to be read at four calls of H for each call in superposition. The last three
claims say that the terms of the three quantum bounds are the advantages of these circuits, with N = M steps of the adversary. For the first bound on keys and shares the classical step that signs with a found key
follows the circuit, and its calls are not counted. The bound from key recovery has no such step. The three forms for programs with given gains (`UnforgeableBy`, `SecretBy`, `SecretByFinder`) have no named circuit.

*Limits.* The headers of `OnBytes/Algorithm/Statement` and `Sealed/Keys/RealKem/Algorithm/Statement` hold here: quantum-accessible memory with an index, exact draws, private random oracles that no lemma
trades for a standard assumption, and no count of memory or work. These points of the headers differ here. With independent functions a solver pays 16 q^2 products, so with a product as one step the term is 1 from 2^93.5 calls at 2^31 starts and 2^79.5 at 2^59. The trade for functions of limited independence costs about 2^164 products at 2^59 steps. A call of XOF makes up to two
private calls in a solver, with answers of up to 670 MB (all streams of a pair), after a choice on the keys and the hash of the committee. No circuit reaches one key, one challenge or ML-KEM, and these steps cost a factor 2^46 at 2^31 starts and 2^74 at
2^59 among 128 machines, for each advantage. `InputsApart` covers the first points alone, and `FurtherInputsApart` the others. The work of the relay, 2^151.3 blocks at 2^128 calls, falls on the solvers of IND-CCA2 too. At that work a
search for coins gives 2^-12 with a block as one step, or 2^-20 with 2^8 blocks, where the lattice estimate of 245.5 bits at 2^21 gates a block gives 2^-14.2 (2^59 starts, depth 2^32, private oracles free), and with independent functions counted in blocks the term is 1 from about 2^83 calls at 2^31 starts and 2^69 at 2^59 (all by hand). The figures on coins take the depth of the solvers as that of the adversary. The four layers of their circuits for each layer make the first 2^-10 and the second 2^-18. Streams filled by prefix sums cost about one bit more, with a look-up by index as one gate. A pass in sequence over the 2^22 words of a stream, at one gate of depth for a word, the least price, and 2^10 for a step, costs 13 bits in all, which voids the first and leaves 2^-7 of the second. The voids with independent functions come sooner by half these bits (code/calc/moulin/majority-sealed-terms.py). The figures at the work of the solvers take indexed tables and one pass over each stream, a form that is not written. As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^97 classical calls at new points at the core-SVP estimate, and from 2^85 at the quantum one (code/calc/moulin/majority-sealed-terms.py). The routine of the relay reads the public keys and the hash of the committee, and finds the point that an input
names by a choice. The routine of the forger and of the finder reads the seeds of all keys and decapsulates the ciphertext that a call names, in superposition. The solvers of IND-CCA2 hold all oracles of the scheme,
H among them, as private oracles, their calls in that game are classical and outside the counts here, and that game has no oracle, so no count here bounds their advantage. The KEM is free code inside the forger, the finder and the
solvers, and so is the test of the goal inside the solvers. Four calls of H for each call need the hashes of the KEM apart from H, and with ML-KEM-1024 on H they are about 40 (by hand). `SolversSend` counts the calls
in the game of IND-CCA2, 2^72.3 at 128 machines and 2^59 steps, past the usual 2^64. At 128 machines and 2^59 steps the own calls are about 2^82.2 for the forger and the finder, and 2^71.8 for each solver of IND-CCA2 (by hand). -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
open MoulinMajority Common Common.Threshold

/-- The types of the answers of all oracles. -/
def kinds : List Type := OnBytes.kinds ++ [Ct, Keys.Short, Fin 4 → Stream]
/-- The calls of the reduction and of the solver below it for one step: 1,576 for each machine, 600,594 more, and 4,522 for each of at most 1,927 moves in the game. -/
def stride (G : Setup) : ℕ := 1576 * G.n + 600594 + 4522 * 1927
/-- The own calls for N steps. The relay adds one call, one step for each machine and eight calls for each step, and the first and last steps cost three charges of 4,522. -/
def calls (G : Setup) (N : ℕ) : ℕ := 4522 * 3 + 1 + stride G * G.n + (8 + stride G) * N
/-- The forger around the relay and the reduction is an algorithm, over each of the two simulators. -/
def ForgersAreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) κ, G.Ok →
  (∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.unlayer K T.wire).comp (KeyOnly.forgingAll G false κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => forgerLate G κ ((RealKem.unlayer K T.wire).run ((relay T K G _).run A)))
    (fun s => ((s.1.1, s.1.2.1), (s.2.1.1, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G) 4) ∧
  ∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.unlayer K T.wire).comp (LightSimulator.forgingLate G false κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => (LightSimulator.forgingLate G false κ).run ((RealKem.unlayer K T.wire).run ((relay T K G _).run A)))
    (fun s => ((s.1.1, s.1.2.1), (s.2.1.1, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G) 4
/-- The same for the finder of keys around an adversary that names a secret. -/
def FindersAreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) κ, G.Ok →
  (∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.exposing K T.wire).comp (KeyOnly.findingAll G true κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((RealKem.exposing K T.wire).run ((relay T K G _).run A))))
    (fun s => ((s.1.1, s.1.2.1), (s.2.1.1, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G) 4) ∧
  ∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.exposing K T.wire).comp (LightSimulator.findingLate G true κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => (LightSimulator.findingLate G true κ).run ((RealKem.exposing K T.wire).run ((relay T K G _).run A)))
    (fun s => ((s.1.1, s.1.2.1), (s.2.1.1, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G) 4
/-- A solver behind the relay, in the game of IND-CCA2 for many keys. -/
abbrev attacking {G : Setup} {α : Type} (T : Site) (K : MoulinHelped.Kem) (named : Bool) (win : Goal (layered (T.wire (G := G))) α) (m : ℕ) :=
  (relay T K G α).comp ((RealKem.solver K named T.wire win).comp (ManyKeys.toMany (RealKem.kit K G m)))
/-- Its own calls of private oracles for N steps: six once, 16 for each machine and 5,224 more for each step and for each read of the directory, and eight more for each step. -/
def solverCalls (G : Setup) (N : ℕ) : ℕ := 6 + (16 * G.n + 5224) * G.n + (16 * G.n + 5232) * N
/-- Each solver is an algorithm, for each goal whose test makes at most five calls. The two tests in use do. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem), G.Ok →
  (∀ (α : Type) named (win : Goal (layered (T.wire (G := G))) α) m, (∀ a g, Law.Calls (fun _ => true) (win a g) 5) →
    ∃ ans, Hop.Growing (attacking T K named win m) Threshold.Move.isOracle (fun _ => false)
      (fun A => (ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named T.wire win).run ((relay T K G α).run A)))
      (fun s => ((s.1.1, s.1.2.1), (), ())) (fun _ _ => True) ans kinds 2 (solverCalls G) 4) ∧
  (∀ a (g : Config (layered (T.wire (G := G)))), Law.Calls (fun _ => true) (forged a g) 5) ∧
  ∀ a g, Law.Calls (fun _ => true) (RealKem.exposed (T.wire (G := G)) a g) 5
/-- The term for key-only forgery in `UnforgeableQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) κ (A : Attacker T K G Claim) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let B := (RealKem.unlayer K T.wire).run ((relay T K G _).run A.shadow); let n := calls G N + 2 * h
  let P (C) := World.rom.nma65 true (forgerLate G κ B) = World.rom.nma65 true C
  Circuit ((relay T K G _).comp ((RealKem.unlayer K T.wire).comp (KeyOnly.forgingAll G false κ))) A q d n (forgerLate G κ B) P ∧
  Circuit ((relay T K G _).comp ((RealKem.unlayer K T.wire).comp (LightSimulator.forgingLate G false κ))) A q d n ((LightSimulator.forgingLate G false κ).run B) P
/-- The term for key-only forgery in `SecretQuantum` is the advantage of the finder's named circuit, followed by the classical step that signs, and the term for key recovery in
`SecretQuantumByFinder` is the advantage of this circuit alone. Both hold over each of the two simulators. -/
def FinderInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) κ pre (A : Attacker T K G (Guess G)) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let B := (RealKem.exposing K T.wire).run ((relay T K G _).run A.shadow); let n := calls G N + 2 * h
  let P (C) := resigned G B pre κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171 ∧
    KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) = KeyOnly.recover C
  Circuit ((relay T K G _).comp ((RealKem.exposing K T.wire).comp (KeyOnly.findingAll G true κ))) A q d n (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) P ∧
  Circuit ((relay T K G _).comp ((RealKem.exposing K T.wire).comp (LightSimulator.findingLate G true κ))) A q d n ((LightSimulator.findingLate G true κ).run B) P
/-- Each of the two advantages in IND-CCA2 is the advantage of the named circuit of its solver. -/
def SolversInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (α : Type) named (win : Goal (layered (T.wire (G := G))) α) m (A : Attacker T K G α) q d h N, G.Ok →
  (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let L := attacking T K named win m; let n := solverCalls G N + 2 * h; let B := (relay T K G α).run A.shadow
  ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), ∀ b,
    let C := Hop.general L (fun _ => false) A b n 2 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 2 * q) (2 * 2 * d) n ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named T.wire win).run B)) C ∧
      RealKem.advantage K T.wire named win m B = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
end MoulinHelped.Sealed.OnBytes.Keys.Making
