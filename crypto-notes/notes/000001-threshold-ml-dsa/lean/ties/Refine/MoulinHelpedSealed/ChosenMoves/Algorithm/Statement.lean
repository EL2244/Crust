import Refine.MoulinHelpedSealed.ChosenMoves.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Algorithm.Statement
/-! # The solvers around an attacker on the code of helped Moulin with chosen keys and resharing, as quantum algorithms

The terms of `UnforgeableQuantum` and `SecretQuantum` for key-only forgery, one for each key, and for IND-CCA2 are the advantages of named circuits. The layer passes each call of the attacker on to the game on
bytes, but for steps with strings of 2^60 bytes or more (2^58 for a key file) and steps that give a new party a name of another length than 64 bytes, and then
runs the relay and the reduction with the forger or the finder, or the relay and a solver of IND-CCA2. No solver runs the translated code, so only the last
three claims reach the code. Two of them join the circuits to the bounds, with N = M steps, 2^8 S challenges and the two goals in use. The third is the quantum bound on secrets from key recovery, which needs no step that signs.

*Counts.* Eight calls in eight layers for each call in superposition and four calls for each classical one, beside the own calls, about 2^82.2 for the forger and the finder and 2^71.8 for a solver of IND-CCA2 at 128 machines
and 2^59 steps. Private calls are not told from calls of H. The count holds if the hashes inside the KEM are apart from H. The crate's
ML-KEM-1024 calls SHAKE256, the function of H, which raises the eight calls for each call in superposition to about 44 (by hand). An attacker with XOF alone pays two calls for one at the label of the tie weights, which doubles these counts.

*Limits.* Those of `OnBytes/ChosenMoves/Algorithm/Statement` hold: private random oracles on infinitely many points that no lemma trades for a standard assumption, quantum-accessible memory, exact draws, choices in
place of a parse (see `InputsApart` there), the KEM and the test of the goal as free code, and no count of memory or work. Each slot of a circuit holds five registers of at least 2^32.3 qubits (by hand). The game of IND-CCA2 has no oracle, so no
count of calls of oracles bounds the advantage of a solver, the bound on its calls in that game passes 2^64 from about 2^50 steps among 128 machines, and no circuit reaches one key or ML-KEM. So these circuits are not plain adversaries against ML-DSA-65 or ML-KEM. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making

/-- The term of `UnforgeableQuantum` for key-only forgery at the key κ is the advantage of the named circuit, over each of the two simulators. -/
def ForgerInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) κ (A : Quantum.Attacker _ (Call G) Call.Reply Claim) q d h N, G.Ok →
  Sends Call.isOra A.shadow N → A.Caps Call.isOra 1 q d h →
  let B := (RealKem.unlayer K (wire K G)).run ((relay T K G _).run ((lift K G _).run A.shadow)); let n := Making.calls G N + 4 * h
  let P (C) := World.rom.nma65 true (forgerLate G κ B) = World.rom.nma65 true C
  Circuit ((lift K G _).comp ((relay T K G _).comp ((RealKem.unlayer K (wire K G)).comp (KeyOnly.forgingAll G false κ)))) A q d n (forgerLate G κ B) P ∧
  Circuit ((lift K G _).comp ((relay T K G _).comp ((RealKem.unlayer K (wire K G)).comp (LightSimulator.forgingLate G false κ)))) A q d n
    ((LightSimulator.forgingLate G false κ).run B) P
/-- The same term of `SecretQuantum` is the advantage of the finder's named circuit, followed by the classical step that signs. The advantage of this circuit in key recovery is that of the finder. -/
def FinderInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) κ pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)) q d h N, G.Ok →
  Sends Call.isOra A.shadow N → A.Caps Call.isOra 1 q d h →
  let B := (RealKem.exposing K (wire K G)).run ((relay T K G _).run ((lift K G _).run A.shadow)); let n := Making.calls G N + 4 * h
  let P (C) := resigned G B pre κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171 ∧
    KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) = KeyOnly.recover C
  Circuit ((lift K G _).comp ((relay T K G _).comp ((RealKem.exposing K (wire K G)).comp (KeyOnly.findingAll G true κ)))) A q d n
    (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) P ∧
  Circuit ((lift K G _).comp ((relay T K G _).comp ((RealKem.exposing K (wire K G)).comp (LightSimulator.findingLate G true κ)))) A q d n
    ((LightSimulator.findingLate G true κ).run B) P
/-- Each of the two advantages in IND-CCA2 is the advantage of the named circuit of its solver, under some code of the answers. -/
def SolversInBound : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (α : Type) named (win : Goal (layered (wire K G)) α) m
  (A : Quantum.Attacker _ (Call G) Call.Reply α) q d h N, G.Ok → (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Call.isOra A.shadow N → A.Caps Call.isOra 1 q d h →
  let L := (lift K G α).comp (attacking T K named win m); let n := solverCalls G N + 4 * h; let B := (relay T K G α).run ((lift K G α).run A.shadow)
  ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), ∀ b,
    let C := Hop.general L (fun _ => false) A b n 4 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 4 * q) (2 * 4 * d) n ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire K G) win).run B)) C ∧
      RealKem.advantage K (wire K G) named win m B = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
/-- The same under each one-to-one code of the private answers. -/
def SolversUnderEachCode : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (α : Type) named (win : Goal (layered (wire K G)) α) m
  (A : Quantum.Attacker _ (Call G) Call.Reply α) q d h N, G.Ok → (∀ a g, Law.Calls (fun _ => true) (win a g) 5) → Sends Call.isOra A.shadow N → A.Caps Call.isOra 1 q d h →
  let L := (lift K G α).comp (attacking T K named win m); let n := solverCalls G N + 4 * h; let B := (relay T K G α).run ((lift K G α).run A.shadow)
  ∀ (V : Type) [Fintype V] [AddCommGroup V] (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V), (∀ z, Function.Injective (side z)) → ∀ b,
    let C := Hop.general L (fun _ => false) A b n 4 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 4 * q) (2 * 4 * d) n ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire K G) win).run B)) C ∧
      RealKem.advantage K (wire K G) named win m B = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
/-- The calls of each solver in the game of IND-CCA2, for N steps of the attacker. -/
def SolversSend : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (α : Type) named (win : Goal (layered (wire K G)) α) m, G.Ok →
  Hop.Sending ((lift K G α).comp (attacking T K named win m)) Call.isOra (fun _ => false) fun N => (16 * G.n + 8192) * (G.n + N)
/-- The forger and the finder, over each of the two simulators, and the two solvers are runs of one layer each, whose private oracles are uniform and whose routine reads the named data alone. -/
def AreAlgorithms : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem), G.Ok → (∀ κ,
  (∃ ans, Hop.Growing ((lift K G _).comp ((relay T K G _).comp ((RealKem.unlayer K (wire K G)).comp (KeyOnly.forgingAll G false κ)))) Call.isOra (fun _ => true)
    (fun A => forgerLate G κ ((RealKem.unlayer K (wire K G)).run ((relay T K G _).run ((lift K G _).run A))))
    (fun s => ((), s.2.1.1, (s.2.2.1.1, s.2.2.1.2.1.1.who, s.2.2.1.2.1.1.pads, s.2.2.1.2.1.1.left, s.2.2.1.2.2), (), (), (s.2.2.2.2.2.1.1, s.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2.2) ans kinds 4 (Making.calls G) 8) ∧
  (∃ ans, Hop.Growing ((lift K G _).comp ((relay T K G _).comp ((RealKem.unlayer K (wire K G)).comp (LightSimulator.forgingLate G false κ)))) Call.isOra (fun _ => true)
    (fun A => (LightSimulator.forgingLate G false κ).run ((RealKem.unlayer K (wire K G)).run ((relay T K G _).run ((lift K G _).run A))))
    (fun s => ((), s.2.1.1, (s.2.2.1.1, s.2.2.1.2.1.1.who, s.2.2.1.2.1.1.pads, s.2.2.1.2.1.1.left, s.2.2.1.2.2), (), (), (s.2.2.2.2.2.1.1, s.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2.2) ans kinds 4 (Making.calls G) 8) ∧
  (∃ ans, Hop.Growing ((lift K G _).comp ((relay T K G _).comp ((RealKem.exposing K (wire K G)).comp (KeyOnly.findingAll G true κ)))) Call.isOra (fun _ => true)
    (fun A => KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((RealKem.exposing K (wire K G)).run ((relay T K G _).run ((lift K G _).run A)))))
    (fun s => ((), s.2.1.1, (s.2.2.1.1, s.2.2.1.2.1.1.who, s.2.2.1.2.1.1.pads, s.2.2.1.2.1.1.left, s.2.2.1.2.2), (), (), (s.2.2.2.2.2.1.1, s.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2.2) ans kinds 4 (Making.calls G) 8) ∧
  ∃ ans, Hop.Growing ((lift K G _).comp ((relay T K G _).comp ((RealKem.exposing K (wire K G)).comp (LightSimulator.findingLate G true κ)))) Call.isOra (fun _ => true)
    (fun A => (LightSimulator.findingLate G true κ).run ((RealKem.exposing K (wire K G)).run ((relay T K G _).run ((lift K G _).run A))))
    (fun s => ((), s.2.1.1, (s.2.2.1.1, s.2.2.1.2.1.1.who, s.2.2.1.2.1.1.pads, s.2.2.1.2.1.1.left, s.2.2.1.2.2), (), (), (s.2.2.2.2.2.1.1, s.2.2.2.2.2.1.2.1), s.2.2.2.2.2.2.set))
    (fun _ d => Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2.2) ans kinds 4 (Making.calls G) 8) ∧
  ∀ (α : Type) named (win : Goal (layered (wire K G)) α) m, (∀ a g, Law.Calls (fun _ => true) (win a g) 5) →
    ∃ ans, Hop.Growing ((lift K G α).comp (attacking T K named win m)) Call.isOra (fun _ => false)
      (fun A => (ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire K G) win).run ((relay T K G α).run ((lift K G α).run A))))
      (fun s => ((), s.2.1.1, (), ())) (fun _ _ => True) ans kinds 4 (solverCalls G) 8

/-! ## The bounds on the code, with circuits in their terms -/
/-- x is the advantage in IND-CCA2 of the named circuit of a solver around A, under some code of the answers and under each one-to-one code. -/
def Solved {G : Setup} {α : Type} (T : Site) (K : MoulinHelped.Kem) (named : Bool) (win : Goal (layered (wire K G)) α) (m : ℕ)
    (A : Quantum.Attacker (Party G → Option (Dig × Dig)) (Call G) Call.Reply α) (q d n : ℕ) (x : ℝ) : Prop :=
  let L := (lift K G α).comp (attacking T K named win m)
  let Under (V : Type) [Fintype V] [AddCommGroup V] (code : (β : Type) → β → V) (side : (z : L.Z) → L.V z → V) : Prop := ∀ b,
    let C := Hop.general L (fun _ => false) A b n 4 (Hop.codes (fun y : ManyKeys.Ask _ => code y.Reply) side)
    Hop.Algorithm L.ν (fun _ => false) code side (2 * 4 * q) (2 * 4 * d) n
      ((ManyKeys.toMany (RealKem.kit K G m)).run ((RealKem.solver K named (wire K G) win).run ((relay T K G α).run ((lift K G α).run A.shadow)))) C ∧ x = ManyKeys.cca K _ m fun i => aside L.ν (C.shadow i)
  (∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V), ∃ code side, Under V code side) ∧
  ∀ (V : Type) [Fintype V] [AddCommGroup V] code side, (∀ z, Function.Injective (side z)) → Under V code side
/-- `UnforgeableQuantum`, where the terms for key-only forgery and for IND-CCA2 are advantages of named circuits. -/
def UnforgeableByCircuits : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (RealKem.unlayer K (wire K G)).run ((relay T K G _).run ((lift K G _).run A.shadow)); let n' := Making.calls G M + 4 * h
  ∃ (forging : ℕ → ℝ) (solving : Bool → ℝ),
    (∀ κ, Circuit ((lift K G _).comp ((relay T K G _).comp ((RealKem.unlayer K (wire K G)).comp (KeyOnly.forgingAll G false κ)))) A n d n' (forgerLate G κ B)
        (forging κ = World.rom.nma65 true ·) ∧
      Circuit ((lift K G _).comp ((relay T K G _).comp ((RealKem.unlayer K (wire K G)).comp (LightSimulator.forgingLate G false κ)))) A n d n'
        ((LightSimulator.forgingLate G false κ).run B) (forging κ = World.rom.nma65 true ·)) ∧
    (∀ named, Solved T K named forged (2 ^ 8 * S) A n d (solverCalls G M + 4 * h) (solving named)) ∧
    Near (chance K r forged A.shadow) (m / 2 ^ 183 + loss G (fun κ => forging κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512))
      (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + (solving false + solving true + (2 ^ 8 * S : ℕ) * G.n * (2 * K.fail + 3 * secrets G m * RealKem.spread K)) + byteTerm K G (.quantum n d h) M)
/-- The same for `SecretQuantum`. -/
def SecretByCircuits : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (RealKem.exposing K (wire K G)).run ((relay T K G _).run ((lift K G _).run A.shadow)); let n' := Making.calls G M + 4 * h
  ∃ (finding : ℕ → ℝ) (solving : Bool → ℝ),
    (∀ κ, let P (C) := finding κ = World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => C (k.1.2, k.2)) + 1 / 2 ^ 171 ∧
        KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) = KeyOnly.recover C
      Circuit ((lift K G _).comp ((relay T K G _).comp ((RealKem.exposing K (wire K G)).comp (KeyOnly.findingAll G true κ)))) A n d n'
        (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B)) P ∧
      Circuit ((lift K G _).comp ((relay T K G _).comp ((RealKem.exposing K (wire K G)).comp (LightSimulator.findingLate G true κ)))) A n d n'
        ((LightSimulator.findingLate G true κ).run B) P) ∧
    (∀ named, Solved T K named (RealKem.exposed (wire K G)) (2 ^ 8 * S) A n d (solverCalls G M + 4 * h) (solving named)) ∧
    Near (chance K r (RealKem.exposed (wire K G)) A.shadow) (m / 2 ^ 183 + loss G fun κ => finding κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
      (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + (solving false + solving true + (2 ^ 8 * S : ℕ) * G.n * (2 * K.fail + 3 * secrets G m * RealKem.spread K)) + byteTerm K G (.quantum n d h) M)
/-- Keys and shares on the code, against calls in superposition, from key recovery by the finder alone. Its term for each key is the advantage of the finder's circuit with no further step. -/
def SecretQuantumByFinder : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits G K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m
  let B := (relay T K G _).run ((lift K G _).run A.shadow)
  Near (chance K r (RealKem.exposed (wire K G)) A.shadow) (m / 2 ^ 183 + loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((RealKem.exposing K (wire K G)).run B))) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire K G) (RealKem.exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)
end Refine.MoulinHelpedSealed.ChosenMoves
