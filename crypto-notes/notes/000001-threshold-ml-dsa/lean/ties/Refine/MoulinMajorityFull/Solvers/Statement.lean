import Refine.MoulinMajorityFull.Proof.ClaimDisks
import Refine.MoulinMajorityFull.Proof.ClaimKeys
import Refine.MoulinMajorityFull.Proof.ClaimUnsigned
import MoulinMajority.Algorithms.Statement
/-! # Named circuits behind the relay

The bounds on the translated Signer name their solvers around the classical shadow of the attacker, behind the relay. The shadow
of a quantum attacker may make any number of calls, so these solvers stand for no named problem as they are written. This file
states that the relay is a reduction in the sense of `Common.Hop.Growing`, and that each solver that `SolversNamed` lists has the
distribution of such a reduction. So around a quantum attacker each of them is a named circuit. `BoundAtCircuits` reads the
quantum clause of the bounds at these circuits, and `BoundOverLight` reads the classical clause at the same layers. These two are
the forms to cite, and Solvers.Claims states them on the translated Signer. A program that refuses each start meets them too, so
their content rests on keeps_signer (Main.Signer) and the lemmas like it in Main.Keys, Disks and Unsigned. Each of the four
verdicts has a bound of its own, so their union costs up to the sum.

*The problems.* MLWE has the parameters of ML-DSA-65. SelfTargetMSIS is the form with the verifier's two calls of H and 256 bytes
for SampleInBall, and no theorem takes these circuits to the published form. `Quantum.OneOracleQuantum` takes that step for
solvers with no private oracle, and adds a term for a keyed permutation. At the counts below, which do not tell calls of H from
private calls, it would cost 2^-56 for each key at the cap on M. At 2^23 keys it would be void from q = 2^117 or h = 2^119
(computed). The KEM is the kit's. It is meant as ML-KEM-1024, and no theorem ties it to FIPS 203.

*Values.* No theorem bounds Y or Z. They are the advantages of these circuits, and not the best advantages at these counts. Y
bounds each key and enters times the number of keys R. For Y up to 1 the bound is never below 2^-82 + Z + R Y, so at 2^23 keys it
is void from Y = 2^-23. `Stock.bound_sizes` proves this, and gives values at stated Y and Z if host keys collide with chance at
most 2^-200. KeyOnly.Statement has a sum over the keys instead. Plain guessing of hash values gives about 16 q d / 2^225 at the
counts of these circuits (the usual estimate, not proved), so no smaller Y can be assumed. At d = 2^32 and 2^23 keys, R Y is then
2^-66 at q = 2^100 and 2^-38 at q = 2^128. Lattice attacks lead this estimate. By the linear rule of security/margins.md, a heuristic that counts gates, R Y is
about 2^-46 at q = 2^100 and 2^-18 at q = 2^128. For Z, among 2^39 ciphertexts, plain guessing gives 16 q d / 2^217, which is 2^-53
at q = 2^128.

*Counts.* Take an attacker with q quantum calls in depth d, h classical calls and M other moves. The relay's adversary makes q
quantum calls in depth d if the attacker is of the usual model, and 2 q in depth 2 d in general, beside h + 2^40 (M + 2) classical
calls. Each solver makes 4 q quantum calls in depth 4 d. Its classical calls lie outside this depth, and are at most 2 h + 2^48 (M
+ 2), or 2 h + 2^43 (M + 2) against ML-KEM. The counts include the calls of private oracles. For the solvers of MLWE and against
ML-KEM they count no other calls. The solvers against ML-KEM also make at most 2^33 (M + 2) calls of encapsulation and
decapsulation in their games. This count is stated for the run of the layers, and a circuit acts as that run under each
challenger. This loose count passes the usual 2^64 at M = 2^31, and reaches 2^85 near the cap of 2^52 that the premises of the
bounds set. The game for many keys has up to 2^20 keys and 2^39 challenges, and the step to one key and one challenge
(ManyKeys.Summed) is a sum of up to 2^59 advantages. No bound is read at the circuits for one key.

*Layers.* The relay never answers for the cheaters, so the honest coordinator never starts, and the layers leave it out. The relay
has no private oracle, and an oracle call reads no data of the relay. The two bounds take the light simulator.

*Heavy or chosen steps.* Calls are counted, and work is not, so a layer or a last step that searches would meet the same form.
`MoulinMajority/Counted` does not price these layers. A reader checks these steps in the text.
- The light simulator draws streams of 2^32.3 bits for each ordered pair of the parties of a run, twice in a run, up to 2^48.6
bits in all. At an abort that discloses keys it draws 2^33.3 bits for each other party of the setup. All solvers also draw a host
key for each party. No premise caps their number. The simulator of the standing bounds draws for all pairs of the setup.
- Streams that give a stated dither, the coins that give ρ, exact Gaussians and the coin that accepts an attempt (Chain.rate, a
sum over all values mod P) are drawn with no error.
- The routine that runs in superposition parses a point at the label of the tie weights, searches the lists of disclosed secrets
and stated values, and may rewrite a stream of 2^25 bytes (Stream.fill).
- The last step against ML-KEM tests all names of runs, walks over up to 2^110 pairs of stored shares, keeps one answer for each
pair key (up to 2^110 bytes), and asks whether a key exists, which interpolation of the honest shares decides.
- The layers read their lists whole. One approval of a resharing writes up to 2^64 - 1 equal grants, a list that stands for a
counter.
- The text of the layers and of the relay picks values by the axiom of choice where it parses bytes (decodeParts, reportIn) and
fits polynomials (fit). RelayCost.Statement gives procedures for the three.

*Not shown.* The private oracles assume a quantum-secure pseudorandom function, for which no bound has a term. Data lie in
quantum-accessible memory. A call reads at most 2^22 (M + 2) entries of the layers on bytes, and one entry may hold eight streams
of 2^25 bytes. That is 2^50 (M + 2) bytes, 2^102 at the cap, with addresses left out. The written points of H are capped at 16 for
each attempt that the setup allows, 2^72 bytes at the cap, whatever M is. A register for answers holds at least 2^28 bits. The
header of `MoulinMajority/Algorithms/Statement` says more on the layers below the relay. -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.Reduction MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Shared.Gauss (selfTarget)
open Moulin.Proof.Chain (Written)
open MoulinMajority.Algorithms (GrowsWithin)
open MoulinMajority.UniformRelay.Approved (layer gated entries noRepeat)
variable {G : Setup} {α β Q I' Q' T : Type} {R : Q → Type} {R' : Q' → Type}

/-- The last step makes no call. It may draw, and its work is not counted. -/
def Silent (fin : α → St G → Dn G β) : Prop := ∀ a s, Law.Calls (fun _ => true) (fin a s) 0
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G Aim)
/-- The attacker behind the relay with the last step fin, as an adversary of the combined game. -/
def adversaryBy (A : Attacker G α) : CombinedAdversary G := (noAct Aim).run ((relay k N fin).run A)
/-- For each last step with no call, the relay is a reduction that answers an oracle call by one call, makes at most own M calls of
its own and sends at most sent M messages. The same holds with the layer that leads to the combined game. -/
def RelayIsAlgorithm : Prop := ∀ (G : Setup) (k : Kit G) (N : ℕ) (α : Type) (fin : α → St G → Dn G Aim), Silent fin →
  (∃ ans, Hop.Growing (relay k N fin) Move.isOra Approvals.isOra (relay k N fin).run (fun _ => ()) (fun _ _ => True) ans [] 1 own 1) ∧
  (∃ ans, Hop.Growing ((relay k N fin).comp (noAct Aim)) Move.isOra Play.isOra (adversaryBy k N fin) (fun _ => ()) (fun _ _ => True) ans [] 1 own 1) ∧
  Hop.Sending (relay k N fin) Move.isOra Approvals.isOra sent ∧ Hop.Sending ((relay k N fin).comp (noAct Aim)) Move.isOra Play.isOra sent

/-- The relay, whose last step adds that no coordinator has run. -/
abbrev alone := relay k N fun o s => (fun a => ((a, none, false) : End G)) <$> fin o s
/-- The relay, the layer of approvals and the layers down to ideal channels, above the layers L of a solver. -/
abbrev overIdeal (L : Layer Unit (MoulinMajority.Move.Reply (G := G)) Win I' R' β) := (alone k N fin).comp (gated k (·.1) L)
/-- The relay, the layer of approvals, the tests of level 0 and the safe, above the layer L that calls a game on ML-KEM. The last step below the approvals repeats no call of a private oracle. -/
abbrev overKem (L : Layer (Party G → Bytes) (KemCall.Reply (G := G)) Bool I' R' Bool) :=
  (alone k N fin).comp ((layer k (·.1)).comp (noRepeat ((probed k 0).comp ((safe k false).comp L))))
/-- The own calls of a solver over ideal channels, for M moves. -/
def ownIdeal (M : ℕ) : ℕ := 2 ^ 48 * (M + 2)
/-- The own calls of a solver against ML-KEM, for M moves. -/
def ownKem (M : ℕ) : ℕ := 2 ^ 43 * (M + 2)
/-- Its calls of encapsulation and decapsulation in its game, for M moves. -/
def asksKem (M : ℕ) : ℕ := 2 ^ 33 * (M + 2)
/-- Behind the relay, the solver F has the distribution of the run of the layers over L under each host. That run is a reduction,
and an oracle call reads at most 2^22 (M + 2) entries of the layers on bytes, beside the data of L. The count of own calls holds
around each program. -/
def IdealSolver (L : Layer Unit (MoulinMajority.Move.Reply (G := G)) Win I' R' β) (o' : Q' → Bool) (F : Adversary G Win → I' → Prog Q' R' β)
    (data : L.σ → T) (fits : T → Prop) : Prop :=
  (∀ A i, Quantum.Same (F (MoulinMajority.reduced (k := k) fun j => (·.2.1.2) <$> front k 0 (adversaryBy k N fin A) j) i) ((overIdeal k N fin L).run A i)) ∧
  GrowsWithin (overIdeal k N fin L) Move.isOra o' (fun s => ((ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), data s.2.2.2.2))
    (fun M d => entries d.1 ≤ 2 ^ 22 * (M + 2) ∧ fits d.2) ownIdeal ∧
  ∀ A M, Sends Move.isOra A M → (overIdeal k N fin L).Own Move.isOra (Sum.elim o' fun _ => true) A (ownIdeal M)
/-- Behind the relay, the solver that ends in L is the run of the layers over L, which is a reduction. The counts of its own calls and
of its calls in the game hold around each program. -/
def KemSolver (L : Layer (Party G → Bytes) (KemCall.Reply (G := G)) Bool I' R' Bool) : Prop :=
  (∀ A, L.run ((safe k false).run ((probed k 0).run (front k 0 (adversaryBy k N fin A)))) = (overKem k N fin L).run A) ∧
  GrowsWithin (overKem k N fin L) Move.isOra (fun _ => false) (fun _ => ()) (fun _ _ => True) ownKem ∧
  (∀ A M, Sends Move.isOra A M → (overKem k N fin L).Own Move.isOra (Sum.elim (fun _ => false) fun _ => true) A (ownKem M)) ∧
  Hop.Sending (overKem k N fin L) Move.isOra (fun _ => false) asksKem
/-- The layers of the solver of MLWE for key number κ. -/
abbrev deciding (G : Setup) (κ : ℕ) := (simulator G).comp ((oneKey G.caps κ).comp ((keyFree G.caps).comp (toMLWE G.caps)))
/-- The layers of the solver of SelfTargetMSIS for key number κ. -/
abbrev solving (G : Setup) (κ : ℕ) := (simulator G).comp ((oneKey G.caps κ).comp ((keyFree G.caps).comp (toSelfTarget G.caps)))
/-- The adversary of the bounds is the one behind finCombined, which makes no call. Behind each such last step, the solvers of MLWE and
SelfTargetMSIS, the key-only forger and the finder of keys are reductions over each of the two simulators, and so are the solvers
against ML-KEM for many keys and for one key. The last line gives the counts below 2^52 moves. -/
def SolversNamed : Prop := (∀ (G : Setup) (k : Kit G) N, Silent (finCombined (G := G)) ∧ adversary k N = adversaryBy k N finCombined) ∧
  ∀ (G : Setup) (k : Kit G) (N : ℕ) (α : Type) (fin : α → St G → Dn G Aim), k.Ok → Silent fin → let C := G.caps
  (∀ κ, let mlwe (A) := (toMLWE C).run (Clean.inner G κ A); let sis (A) := (toSelfTarget C).run (Clean.inner G κ A)
    IdealSolver k N fin (deciding G κ) (fun _ => false) mlwe (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
    IdealSolver k N fin (solving G κ) (fun _ => true) sis (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
    IdealSolver k N fin (LightSimulator.deciding G κ) (fun _ => false) mlwe
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
    IdealSolver k N fin (LightSimulator.solving G κ) (fun _ => true) sis
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)) ∧
  (∀ κ all, let forger (A) := KeyOnly.forger C (KeyOnly.inner G all κ A); let finder (A) := KeyOnly.finder C (KeyOnly.inner G all κ A)
    IdealSolver k N fin (KeyOnly.forging G all κ) (fun _ => true) forger
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
    IdealSolver k N fin (KeyOnly.finding G all κ) (fun _ => true) finder
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
    IdealSolver k N fin (LightSimulator.forging G all κ) (fun _ => true) forger
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
    IdealSolver k N fin (LightSimulator.finding G all κ) (fun _ => true) finder
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)) ∧
  KemSolver k N fin (toMany k) ∧ (∀ m h, KemSolver k N fin (toKem k m h)) ∧
  ∀ M < 2 ^ 52, own M ≤ 2 ^ 93 ∧ ownIdeal M ≤ 2 ^ 101 ∧ ownKem M ≤ 2 ^ 96 ∧ asksKem M ≤ 2 ^ 86

/-- A choice of registers for a circuit of the layer L: a finite group, a one-to-one code in it for the answers of each oracle below
and each private oracle, and the output on a branch that is cut. -/
structure Coding (L : Layer (Party G → Bytes) R α I' R' β) (o' : Q' → Bool) where
  (V : Type) [finite : Fintype V] [group : AddCommGroup V] (code : (y : Q' ⊕ L.Z) → Two R' L.V y → V)
  (apart : ∀ y, Sum.elim o' (fun _ => true) y = true → Function.Injective (code y)) (cut : β)
attribute [instance] Coding.finite Coding.group
section
variable {L : Layer (Party G → Bytes) R α I' R' β} {o' : Q' → Bool} (c : Coding L o') (A : Quantum.Attacker (Party G → Bytes) Q R α)
/-- The circuit that L makes of the quantum attacker A, with at most n classical calls. -/
def Coding.circuit (n : ℕ) := Hop.general L o' A c.cut n 2 c.code
/-- That circuit as a player of the solver's game, once its private oracles are drawn. -/
def Coding.player (n : ℕ) (i : I') : Prog Q' R' β := aside L.ν ((c.circuit A n).shadow i)
/-- The circuit is of the usual model, with 4 q quantum calls in depth 4 d and n classical calls, and its player acts on tables as
the run of L around the shadow of A. -/
def Coding.Serves (q d n : ℕ) : Prop := (c.circuit A n).Usual (Sum.elim o' fun _ => true) c.code (4 * q) (4 * d) n ∧
  ∀ i, Quantum.SameOnTables o' (L.run A.shadow i) (c.player A n i)
end
/-- The quantum clause of the bound for the verdict win, under the same premises and for each choice of registers. Z bounds the
advantage of one circuit against ML-KEM, and Y the sum of the advantages of two circuits for each key, over the light simulator. -/
def BoundAtCircuits (win : Verdict) (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok →
    k.Takes → Caps k (sent M) → Reach k M → ∀ r (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Named G)) (q d h : ℕ),
  A.Caps Move.isOra 1 q d h → q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends Move.isOra A.shadow M →
  let Kem := Coding (overKem k N finCombined (toMany k)) fun _ => false
  let Mlwe (κ) := Coding (overIdeal k N finCombined (LightSimulator.deciding G κ)) fun _ => false
  let Sis (κ) := Coding (overIdeal k N finCombined (LightSimulator.solving G κ)) fun _ => true
  let n := ownIdeal M + 2 * h; let n' := ownKem M + 2 * h
  (Nonempty Kem ∧ ∀ κ, Nonempty (Mlwe κ) ∧ Nonempty (Sis κ)) ∧ ∀ (kem : Kem) (mlwe : ∀ κ, Mlwe κ) (sis : ∀ κ, Sis κ),
    kem.Serves A q d n' ∧ (∀ κ, (mlwe κ).Serves A q d n ∧ (sis κ).Serves A q d n) ∧
    ∀ Y Z : ℝ, cca k.K (Hosts k) k.m (kem.player A n') ≤ Z →
      (∀ κ < G.maxKeys, Chain.mlwe ((mlwe κ).player A n) + selfTarget ((sis κ).player A n) ≤ Y) →
      chance k N (P G) r (fun g o w => win k g o w) A.shadow ≤
        OnBytes.bound q d (h + own M : ℕ) G.maxKeys 0 Y Z + (stops (Mix.mixed q d h) M + clashes k)
/-- The classical clause of the bound for the verdict win, under the same premises, with Y and Z read at the runs of these layers. -/
def BoundOverLight (win : Verdict) (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok →
    k.Takes → Caps k (sent M) → Reach k M → ∀ r (A : Attacker G (Named G)) h, (∀ i, Law.Calls Move.isOra (A i) h) →
  h + own M ≤ 2 ^ 180 → Sends Move.isOra A M → ∀ Y Z : ℝ, cca k.K (Hosts k) k.m ((overKem k N finCombined (toMany k)).run A) ≤ Z →
    (∀ κ < G.maxKeys, Chain.mlwe ((overIdeal k N finCombined (LightSimulator.deciding G κ)).run A) +
      selfTarget ((overIdeal k N finCombined (LightSimulator.solving G κ)).run A) ≤ Y) →
    chance k N (P G) r (fun g o w => win k g o w) A ≤
      OnBytes.bound 0 0 (h + own M : ℕ) G.maxKeys 0 Y Z + (stops (Gains.counted h) M + clashes k)
/-- A classical attacker as a quantum one with no register. -/
def lifted (A : Attacker G α) : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply α :=
  ⟨{ X := Unit, V := ZMod 2, W := Unit, K := 0 }, fun _ => 1, fun i => Quantum.after (A i) .ret⟩
/-- So each claim at circuits also reads a classical attacker with h calls, at q = d = 0. -/
def Lifted : Prop := ∀ (G : Setup) (α : Type) (A : Attacker G α) h, (∀ i, Law.Calls Move.isOra (A i) h) →
  (lifted A).shadow = A ∧ (lifted A).Caps Move.isOra 1 0 0 h
/-- The claim holds for the four verdicts of the bounds on the translated Signer. -/
def ForEachVerdict (claim : Verdict → Prop) : Prop := claim (fun k _ g o w => Lost k g o w) ∧ claim (fun k _ g o w => LostKeys k g o w) ∧
  claim (fun k _ g o w => LostDisks k g o w) ∧ claim fun k _ g o w => LostUnsigned k g o w
end Refine.MoulinMajorityFull
