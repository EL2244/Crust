import Refine.MoulinHelped.Statement.Game
import MoulinHelped.Algorithms.Statement
/-! # The solvers behind the relay

The bounds on the code name their solvers behind the relay `Refine.Helped.relay`, which turns the attacker on the code into an attacker of
the game on bytes. Each solver has the distribution of the run of written layers, and that run is a reduction: around a quantum
attacker with q calls in d layers it is a named circuit with 4 q calls in 4 d layers and `(4 + 3 w) (N + 2) + 2 h` classical calls,
where `w` is the solver's count on bytes. At 2^56 moves, the most that `Unforgeable` reaches, the first term is under
2^101. The lattice solvers run the light simulator, which at an abort that discloses keys draws two tables of 38 streams of 2^21 pairs
(2^33.3 bits) for each party outside the session, corrupt ones too, and no cap bounds the parties. The forger, the finder of keys
and the solver of ML-KEM that `FromKeyOnly` names meet the same forms. `TermsAtCircuits` reads each advantage in the bounds at its circuit. This claim is on the relay and the model: it reaches no
translated function, and meets the code through `Transfer` and `FromKeyOnly` in the top claim `refines`.

Of the header of `MoulinHelped/Algorithms/Statement.lean`, the list of steps that need care and the sentences on private oracles hold here.
So does the size of an answer, up to 2^25 bytes. Its caps on data and its counts do not, and Attempts/Counted carries the counted forms.
The data that a call reads lie in quantum-accessible memory. No cap on the data that a call reads in superposition is claimed behind
the relay: the cap on the wire, read at twice 2^56 moves, would give 2^104 bytes. Encapsulations and decapsulations are not
among these counts. `KemCounts` carries a loose count, 2^31 (2 N + 2) at N moves, which passes the usual 2^64 from 2^32 moves on, so from there on
the terms of ML-KEM are not shown at the usual instance. At the rates of Statement/Game, 2^32 moves give about 2^27 signatures at 3 of 5 and 2^23 at 67 of 100.
The count of the forgery program (`Counted/Sizes`), which Attempts/Counted carries to the code, passes 2^64 at 2^52 moves. Work is not counted, so a relay that
searches would meet the same form. This relay chooses a preimage in `decodeParts`, which a parse decides, scans its sessions at a first
reply, tests the fit of public points in a phase (Seen.Fits), and filters 2^22 words of one stream at each audit draw. In `SolversNamed` the group and the codes of
answers only exist. `TermsAtCircuits` holds on each finite group with one-to-one codes. Such a group must hold a whole stream of 2^25 bytes, so each
counted call adds a value of that size or more, a slot of the circuit holds three such values, and no claim shows that about 2^28 bits suffice. -/
noncomputable section
namespace Refine.Helped
open Common _root_.MoulinHelped _root_.MoulinHelped.Algorithms MoulinMajority.Reduction Shared.Games _root_.Moulin.Proof
open _root_.Moulin.Proof.Box (X)
variable {G : Setup} (k : Kit G) {α β I' Q' T : Type} {R' : Q' → Type}

/-- The relay answers a call of an oracle by a value or by one such call, and makes at most two such calls and two messages for a message. -/
def RelayInFront : Prop := ∀ (G : Setup) (k : Kit G) (α : Type), Hop.Forwards (relay k α) Call.isOra ByteMove.isOra ∧
  (relay k α).Steps Call.isOra (onBelow ByteMove.isOra) (fun _ => True) 2 ∧ (relay k α).Steps Call.isOra (onBelow (!ByteMove.isOra ·)) (fun _ => True) 2
/-- Behind the relay, the solver F has the distribution of the run of the relay and L, which is a reduction. -/
def Behind (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β) (o' : Q' → Bool) (F : ByteAdversary G α → I' → Prog Q' R' β)
    (data : L.σ → T) (fits : T → Prop) (w : ℕ) : Prop :=
  (∀ A i, Quantum.Same (F ((relay k α).run A) i) (((relay k α).comp L).run A i)) ∧ ∃ ans, Hop.Reduction ((relay k α).comp L) Call.isOra o'
    ((relay k α).comp L).run (fun s => ((), data s.2)) (fits ·.2) ans UniformRelay.kinds 2 (4 + 3 * w) 4
/-- The solver F against ML-KEM is the run of the relay and L, whose routine reads no data. -/
def KemRun (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β) (F : ByteAdversary G α → I' → Prog Q' R' β) : Prop :=
  ∃ ans, Hop.Reduction ((relay k α).comp L) Call.isOra (fun _ => false) (fun A => F ((relay k α).run A)) (fun _ => ()) (fun _ => True) ans
    UniformRelay.kinds 2 (4 + 3 * 2 ^ 40) 4
/-- The solvers with the last step `last`, for many keys and for one. -/
def KemBehind (last : α → State G → X Bool) : Prop :=
  KemRun k ((above k last).comp ((safe k false).comp (ManyKeys.toMany k)))
    (fun A => (ManyKeys.toMany k).run ((safe k false).run ((above k last).run A))) ∧
  ∀ m h, KemRun k ((above k last).comp ((safe k false).comp (toKem k m h))) fun A => (toKem k m h).run ((safe k false).run ((above k last).run A))
/-- The solvers of MLWE and SelfTargetMSIS, those against ML-KEM at the tests of forgery and of key consistency, and the key-only
forger, the finder of keys and the solvers against ML-KEM of `FromKeyOnly`. A bound may be read at the circuits, since programs
that act alike have one advantage. -/
def SolversNamed : Prop := RelayInFront ∧ SameAdvantage ∧ ∀ (G : Setup) (k : Kit G), k.Ok → let C := G.caps; let w := 2 ^ 40 + (2 ^ 30 + 1) * 4522
  (∀ κ, Behind k ((UniformRelay.reducer k Win).comp (LightSimulator.deciding G κ)) (fun _ => false)
      (fun A => (toMLWE C).run (Clean.inner G κ (MoulinHelped.reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Chain.Written C ·.2.2.2.2) w ∧
    Behind k ((UniformRelay.reducer k Win).comp (LightSimulator.solving G κ)) (fun _ => true)
      (fun A => (toSelfTarget C).run (Clean.inner G κ (MoulinHelped.reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Chain.Written C ·.2.2.2.2) w) ∧
  (∀ onMu, KemBehind k (adversaryWins onMu)) ∧ KemBehind k inconsistent ∧
  (∀ κ all, Behind k ((UniformRelay.reducer k Win).comp (LightSimulator.forging G all κ)) (fun _ => true)
      (fun A => KeyOnly.forger C (KeyOnly.inner G all κ (MoulinHelped.reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Chain.Written C ·.2.2.2.2) w ∧
    Behind k ((UniformRelay.reducer k Win).comp (LightSimulator.finding G all κ)) (fun _ => true)
      (fun A => KeyOnly.finder C (KeyOnly.inner G all κ (MoulinHelped.reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Chain.Written C ·.2.2.2.2) w) ∧
  ∀ all onMu, KemBehind k (KeyOnly.stock all onMu)

/-- The loose counts of calls that the solvers against ML-KEM make in their games, and their passage behind the relay: a count
w (N + 2) on bytes gives w (2 N + 2) around an attacker with N moves on the code. The last clause gives the two instances. -/
def KemCounts : Prop := UniformRelay.Approved.KemQueries ∧ OneKemKeyQueries ∧
  (∀ (G : Setup) (k : Kit G) (α β I' Q' : Type) (R' : Q' → Type) (F : ByteAdversary G α → I' → Prog Q' R' β) (w : ℕ),
    UniformRelay.Approved.Asks ByteMove.isOra F w → ∀ A N, Sends Call.isOra A N → Sends (fun _ => false) (F ((relay k α).run A)) (w * (2 * N + 2))) ∧
  ∀ (G : Setup) (k : Kit G) (α : Type) last A N, k.Ok → Sends Call.isOra A N →
    let B := (safe k false).run ((above k last).run ((relay k α).run A))
    Sends (fun _ => false) ((ManyKeys.toMany k).run B) (2 ^ 31 * (2 * N + 2)) ∧
      ∀ m j, Sends (fun _ => false) ((toKem k m j).run B) (2 ^ 31 * (2 * N + 2))

/-- The value v of the solver S is that of a circuit. One-to-one codes of answers in a finite group exist, and on all such codes the
circuit `Hop.general` of the relay and L around A has 4 q calls in superposition in 4 d layers and n classical calls of oracles, acts as S,
and has the value of S. It stops with b before a classical call that would pass n. The counts hold by its construction, at each n, so the
content is that it acts as S. Calls of ML-KEM are not among the counts. Against ML-KEM no call is marked, so the circuit acts as S
under each host and makes the calls of S, which `KemCounts` bounds. -/
def AtCircuit (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β) (o' : Q' → Bool)
    (A : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply α) (q d n : ℕ) (S : I' → Prog Q' R' β) (v : (I' → Prog Q' R' β) → ℝ) : Prop :=
  let L := (relay k α).comp L
  (∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (γ : Type) → γ → V) (side : (z : L.Z) → L.V z → V),
    Hop.Codes o' R' code ∧ ∀ z, Function.Injective (side z)) ∧
  ∀ (V : Type) [Fintype V] [AddCommGroup V] (code : (γ : Type) → γ → V) (side : (z : L.Z) → L.V z → V),
    Hop.Codes o' R' code → (∀ z, Function.Injective (side z)) → ∀ b,
      let C := Hop.general L o' A b n 2 (Hop.codes (fun y => code (R' y)) side)
      Hop.Algorithm L.ν o' code side (4 * q) (4 * d) n S C ∧ v S = v fun i => aside L.ν (C.shadow i)
/-- The advantages against ML-KEM at the last step `last`, with many keys (in `kemTerms'`) and with one (in `kemTerms`), are those of circuits. -/
def KemAtCircuit (last : α → State G → X Bool) : Prop :=
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply α) q d h N, A.Caps Call.isOra 1 q d h → Sends Call.isOra A.shadow N →
    let B := (safe k false).run ((above k last).run ((relay k α).run A.shadow)); let n := (4 + 3 * 2 ^ 40) * (N + 2) + 2 * h
    AtCircuit k ((above k last).comp ((safe k false).comp (ManyKeys.toMany k))) (fun _ => false) A q d n ((ManyKeys.toMany k).run B)
      (ManyKeys.cca k.K (ManyKeys.Hosts k) k.m) ∧
    ∀ m j, AtCircuit k ((above k last).comp ((safe k false).comp (toKem k m j))) (fun _ => false) A q d n ((toKem k m j).run B) k.K.cca
/-- Around a quantum attacker on the code, the advantages against MLWE and SelfTargetMSIS (in `Clean.advantage`), key-only forgery and key
recovery (in `KeyOnly.advantage`) and ML-KEM that the bounds name are those of circuits. -/
def TermsAtCircuits : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → let C := G.caps; let w := 2 ^ 40 + (2 ^ 30 + 1) * 4522
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply Win) q d h N, A.Caps Call.isOra 1 q d h → Sends Call.isOra A.shadow N →
    let B := MoulinHelped.reduced (k := k) ((relay k Win).run A.shadow); let n := (4 + 3 * w) * (N + 2) + 2 * h
    ∀ κ, AtCircuit k ((UniformRelay.reducer k Win).comp (LightSimulator.deciding G κ)) (fun _ => false) A q d n
        ((toMLWE C).run (Clean.inner G κ B)) Chain.mlwe ∧
      AtCircuit k ((UniformRelay.reducer k Win).comp (LightSimulator.solving G κ)) (fun _ => true) A q d n
        ((toSelfTarget C).run (Clean.inner G κ B)) Shared.Gauss.selfTarget ∧
      ∀ all, AtCircuit k ((UniformRelay.reducer k Win).comp (LightSimulator.forging G all κ)) (fun _ => true) A q d n
          (KeyOnly.forger C (KeyOnly.inner G all κ B)) KeyOnly.nma ∧
        AtCircuit k ((UniformRelay.reducer k Win).comp (LightSimulator.finding G all κ)) (fun _ => true) A q d n
          (KeyOnly.finder C (KeyOnly.inner G all κ B)) KeyOnly.recover) ∧
  (∀ onMu, KemAtCircuit k (adversaryWins onMu)) ∧ KemAtCircuit k inconsistent ∧ ∀ all onMu, KemAtCircuit k (KeyOnly.stock all onMu)
end Refine.Helped
