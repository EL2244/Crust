import MoulinMajority.Sealed.OnBytes.Chosen.Statement
import MoulinMajority.Sealed.OnBytes.Algorithm.Statement
import MoulinMajority.LateNames.Light.Statement
/-! # The solvers for the sealed game on bytes with chosen keys as quantum algorithms

The claims of `OnBytes/Keys/Algorithm/Statement`, whose counts, figures and limits hold here, for the relay of `Chosen/Relay`. Its routine reads the public keys and no hash of a committee. It reads the
strings for corrupt members in the labels, which a short search among the honest keys gives. The routine of the forger and of the finder decapsulates under seeds of honest machines alone. The steps run the test of keys and
encapsulation under listed keys as free code. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Common Common.Threshold

/-- The types of the answers of all oracles. -/
def kinds : List Type := OnBytes.kinds ++ [Ct, Chosen.Short, Fin 4 → Stream, Pad]
/-- The calls of the reduction and of the solver below it for one step: 1,576 for each machine, 435,600 more, and 4,522 for each of at most 1,926 moves in the game. -/
def stride (G : Setup) : ℕ := 1576 * G.n + 435600 + 4522 * 1926
/-- The own calls for N steps. The relay adds one call of slack, one step for each machine and eight calls for each step, and the first and last steps cost three charges of 4,522. -/
def calls (G : Setup) (N : ℕ) : ℕ := 4522 * 3 + 1 + stride G * G.n + (8 + stride G) * N
/-- The forger around the relay and the reduction is an algorithm, over each of the two simulators. -/
def ForgersAreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ, G.Ok →
  (∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.unlayer K (T.wire K)).comp (KeyOnly.forgingAll G false κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => forgerLate G κ ((RealKem.unlayer K (T.wire K)).run ((relay T K G _).run A)))
    (fun s => (s.1.1, (s.2.1.1, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G) 4) ∧
  ∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.unlayer K (T.wire K)).comp (LightSimulator.forgingLate G false κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => (LightSimulator.forgingLate G false κ).run ((RealKem.unlayer K (T.wire K)).run ((relay T K G _).run A)))
    (fun s => (s.1.1, (s.2.1.1, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G) 4
/-- The same for the finder of keys around an adversary that names a secret. -/
def FindersAreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ, G.Ok →
  (∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.exposing K (T.wire K)).comp (KeyOnly.findingAll G true κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((RealKem.exposing K (T.wire K)).run ((relay T K G _).run A))))
    (fun s => (s.1.1, (s.2.1.1, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G) 4) ∧
  ∃ ans, Hop.Growing ((relay T K G _).comp ((RealKem.exposing K (T.wire K)).comp (LightSimulator.findingLate G true κ))) Threshold.Move.isOracle (fun _ => true)
    (fun A => (LightSimulator.findingLate G true κ).run ((RealKem.exposing K (T.wire K)).run ((relay T K G _).run A)))
    (fun s => (s.1.1, (s.2.1.1, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans kinds 2 (calls G) 4
/-- A solver behind the relay, in the game of IND-CCA2 for many keys. -/
abbrev attacking {G : Setup} {α : Type} (T : Site) (K : MoulinMajority.Kem) (named : Bool) (win : Goal (layered (T.wire (G := G) K)) α) (m : ℕ) :=
  (relay T K G α).comp ((RealKem.solver K named (T.wire K) win).comp (ManyKeys.toMany (RealKem.kit K G m)))
/-- Its own calls of private oracles for N steps: six once, 16 for each machine and 4,200 more for each step and for each read of the directory, and eight more for each step. -/
def solverCalls (G : Setup) (N : ℕ) : ℕ := 6 + (16 * G.n + 4200) * G.n + (16 * G.n + 4208) * N
/-- Each solver is an algorithm, for each goal whose test makes at most five calls. The three tests in use do. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem), G.Ok →
  (∀ (α : Type) named (win : Goal (layered (T.wire (G := G) K)) α) m, (∀ a g, Law.Calls (fun _ => true) (win a g) 5) →
    ∃ ans, Hop.Growing (attacking T K named win m) Threshold.Move.isOracle (fun _ => false)
      (fun A => (ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (T.wire K) win).run ((relay T K G α).run A)))
      (fun s => (s.1.1, (), ())) (fun _ _ => True) ans kinds 2 (solverCalls G) 4) ∧
  (∀ a (g : Config (layered (T.wire (G := G) K))), Law.Calls (fun _ => true) (forged a g) 5 ∧ Law.Calls (fun _ => true) (forgedHere a g) 5) ∧
  ∀ a g, Law.Calls (fun _ => true) (RealKem.exposed (T.wire (G := G) K) a g) 5
/-- The first term of `UnforgeableQuantum` and of `UnforgeableHereQuantum` is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ (A : Attacker T K G Claim) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let B := (RealKem.unlayer K (T.wire K)).run ((relay T K G _).run A.shadow); let n := calls G N + 2 * h
  let P (C) := World.rom.nma65 true (forgerLate G κ B) = World.rom.nma65 true C
  Circuit ((relay T K G _).comp ((RealKem.unlayer K (T.wire K)).comp (KeyOnly.forgingAll G false κ))) A q d n (forgerLate G κ B) P ∧
  Circuit ((relay T K G _).comp ((RealKem.unlayer K (T.wire K)).comp (LightSimulator.forgingLate G false κ))) A q d n ((LightSimulator.forgingLate G false κ).run B) P
/-- The first term of `SecretQuantum` is the advantage of the finder's named circuit, followed by the classical step that signs. -/
def FinderInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) κ pre (A : Attacker T K G (Guess G)) q d h N, G.Ok →
  Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let B := (RealKem.exposing K (T.wire K)).run ((relay T K G _).run A.shadow); let n := calls G N + 2 * h
  let P (C) := resigned G B pre κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171
  Circuit ((relay T K G _).comp ((RealKem.exposing K (T.wire K)).comp (KeyOnly.findingAll G true κ))) A q d n (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) P ∧
  Circuit ((relay T K G _).comp ((RealKem.exposing K (T.wire K)).comp (LightSimulator.findingLate G true κ))) A q d n ((LightSimulator.findingLate G true κ).run B) P
/-- Each of the two advantages in IND-CCA2 is the advantage of the named circuit of its solver. -/
def SolversInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) named (win : Goal (layered (T.wire (G := G) K)) α) m (A : Attacker T K G α) q d h N, G.Ok →
  (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Threshold.Move.isOracle A.shadow N → A.Caps Threshold.Move.isOracle 1 q d h →
  let L := attacking T K named win m; let n := solverCalls G N + 2 * h; let B := (relay T K G α).run A.shadow
  ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), ∀ b,
    let C := Hop.general L (fun _ => false) A b n 2 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 2 * q) (2 * 2 * d) n ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (T.wire K) win).run B)) C ∧
      RealKem.advantage K (T.wire K) named win m B = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
end MoulinMajority.Sealed.OnBytes.Chosen.Making
