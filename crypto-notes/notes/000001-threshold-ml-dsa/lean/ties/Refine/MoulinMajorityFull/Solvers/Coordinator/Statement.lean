import Refine.MoulinMajorityFull.Solvers.Statement
import Refine.MoulinMajorityFull.Proof.LevelConcrete
import Refine.MoulinMajorityFull.Proof.HeldLaws
import Refine.MoulinMajorityFull.Witness.Spec
import Refine.MoulinMajorityFull.Witness.Top.Spec
/-! # The bound on blame for the translated coordinator, read at circuits

*The event.* The claims bound a fault of the coordinator, and say nothing on forgery, keys or signatures. A fixed host drives the
translated coordinator among the game's parties, for at most n batches. The play is lost (chanceOn) if the coordinator ends in one
of these ways:
- at each level, with a panic or another end that reads as no end of the game's coordinator;
- from level 1 on, with a blamed honest party, a dispute with no cheater, an unsound finding or, with at most N - T parties corrupt
or late, too many failed sets or no further set;
- at level 2, with a failure that has no finding.

The attacker's output is not read. A play is not lost if the coordinator has not ended or if it ends off, which the cheaters can
force at any time in five ways. If the code's search for the next set stops at its bound on work and gives no set, where a test on
sizes admits this (it does at 67 of 100), this is no loss, and the play goes on as the model. Blame does not count if an honest
party committed in a batch under a key that was not reported. An end in which each batch finds all parties silent and late is no
loss either. So the content of the claims rests on the steps of coordinator_claims, which hold the code to the game's coordinator.
The premises and limits of Main.Coordinator hold. The executor in coordinator/channel.rs, the line, the guards and the hashes are
models written by hand (Proof.CoordinatorClaims), and no witness passes a first round. Proof.CoordinatorDrive (the host), LevelSpec
(game and verdict), LevelStop and LevelConcrete are best read in this order. The top layer of each circuit, meeting, runs the game's
coordinator beside the attacker.

*The claims.* `FromKem` is the form to cite, for quantum and for classical attackers. It has no lattice term. It rests on random
oracles, on many-key IND-CCA2 of the KEM, on a failure of Decaps of at most 2^-174 and equal ciphertexts of at most 2^-255 (Caps),
and on a quantum-secure pseudorandom function for the private oracles of a circuit, which has no term. The KEM is a parameter. It is
meant as ML-KEM-1024, and no theorem ties it to FIPS 203. Since the verdict does not read the attacker's output, the solvers may run
around the attacker with an output that wins nothing, and there the lattice solvers have no advantage. `AtCircuits` is the quantum
clause of Main.Coordinator as it stands, with the term Y for MLWE and SelfTargetMSIS that it inherits from the combined game.
`WithinStop` names no solver: the code loses with at most the chance of the combined game, plus the stop. So each bound on that game
carries over, such as the one with counted steps in `MoulinMajority/Counted/Combined`, which is not composed here.

*Counts.* Take an attacker with q quantum calls in depth d, h classical calls and M messages. Each circuit makes 4 q quantum calls
in depth 4 d. Its classical calls lie outside this depth, and are at most 2 h + 2^47 (M + 2) against ML-KEM and 2 h + 2^52 (M + 2)
against the lattice problems. At the cap of 2^73 messages the added terms are near 2^120 and 2^125. The run of the layers against
ML-KEM makes at most 2^38 (M + 2) calls in its game. This passes the usual 2^64 at M = 2^26 and is near 2^111 at the cap. That game
has up to 2^20 keys and 2^39 challenges, a sum of up to 2^59 advantages from one key and one challenge.

*Values.* No theorem bounds Y or Z. The bound of FromKem is never below 2^-82 + Z, and Values gives it at stated Z, which is a
condition and not an estimate. Plain guessing of 32 bytes among 2^39 ciphertexts sets how low Z can lie (the usual estimate, not
proved). At the counts of the circuit it gives about 2^-88 at h = 2^128, 2^-53 at q = 2^128 in depth 2^32, and 1/2 at q = 2^180. The
rows of Values lie above these numbers, which count calls and not work. With the solver's own walk counted (below), the same rate
passes 2^-84 from M = 2^59 on. The rows take the game with many keys as the assumption, and a sum of 2^59 advantages from one key
and one challenge would pass them. Level.BoundValues takes Z = 0, which is no level of security, and so shows the other terms at
2^23 keys and depth 2^32. For n below 2^20 they are at most 2^-37 at 2^180 calls of each kind and 1.01 · 2^-81 at 2^128, at level 1.
At level 2 they are at most 1.01 · 2^-17 at n = 33 and 2^180 calls. No premise of the claims caps n. The stop is at most 2^-38 for n below 2^20 and 2^-12 for n below 2^60 (Level.StopCapped). At the cap on M and
with no oracle call it is at least 2^-6 at n = 2^64 and 1 at n = 2^67 (StopGrows). In AtCircuits, SelfTargetMSIS has the verifier's
two calls of H. At these counts the step to its published form would be void from M = 2^68 at 2^23 keys, and would cost over 2^-8
for each key at the cap (computed).

*Heavy or chosen steps.* Calls are counted, and work is not. The lists of heavy steps and of limits in Solvers.Statement hold here,
less the relay and with larger numbers.
- A call of a lattice circuit reads at most 2^26 (M + 2) entries (`MoulinMajority.Algorithms.capped_data`). That is 2^54 (M + 2) bytes of
quantum-accessible memory, or 2^127 at the cap. With lists read whole, own calls times entries pass 2^192 from M = 2^57 and reach
2^224 at the cap.
- The last step against ML-KEM also tests the events on keys of the combined game. It walks over up to 2^161 pairs and keeps up to
2^145 bytes, by an estimate that no theorem holds. An oracle call of this circuit reads
no data of the layers, and no count of its work is given.
- All solvers run the game's coordinator. It decodes by the axiom of choice (decode, misfitValue) and tests each stream that it
reads (Spent), and no procedure is given here for these steps.
- At each batch the coordinator runs the search for a least cover among at most 128 parties, a function that the attacker sends.
The last step against ML-KEM asks about all such searches, and one run of any search answers (OneSearch). An exact search takes
about 1.47^(N - T) steps, by the estimate in `MoulinMajority/Counted/Cheaters`. -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull
open Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Level
open Shared.Gauss (selfTarget)
open MoulinMajority.UniformRelay.Approved (coordinated kemOnce)
open moulin_majority_full.ring (HeldLaws heldExt)
namespace Blame
/-- A quantum attacker on the combined game. -/
abbrev Attacker (G : Setup) := Quantum.Attacker (Party G → Bytes) (OnBytes.Play G) Play.Reply OnBytes.Aim
/-- A claim on a kit, a coordinator's code at each table, the caps on batches and messages, and the rest of the tables. -/
abbrev Claim := ∀ {G : Setup}, Kit G → (Tables → Code G Aeneas.Std.Result) → ℕ → ℕ → Rest → Prop
/-- The claim holds for the translated coordinator under the premises of ConcreteOnCoordinator: at each outside class with the game's
tables and lawful reductions mod P, and at heldExt (Main.CoordinatorHeld). -/
def OnCode (claim : Claim) : Prop := ∀ (G : Setup) (k : Kit G) (j₀ : Party G) (n M : ℕ) (r : Rest), k.Ok → Caps k M →
  System.Platform.numBits = 64 →
  (∀ E : Tables → MoulinMajority.Rust.Ext, (∀ g, (E g).toTables = g) → (∀ g, HeldLaws (E g)) → claim k (fun g => code (X := E g) j₀) n M r) ∧
  ∀ K : ∀ g, Calls g, claim k (fun g => code (X := heldExt K g) j₀) n M r
/-- The game's bound, with its term for failures that have no finding, plus the stop at the gains v. -/
def bound {G : Setup} (level n M : ℕ) (v : Gains) (q d h : ℕ) (Y Z : ℝ) : ℝ :=
  OnBytes.bound q d h G.maxKeys (if level < 2 then 0 else n / 2 ^ (22.88 : ℝ)) Y Z + stopBound v (2 ^ 35) (33 * 2 ^ 35) M n
/-- An output that wins nothing: a key with coefficients out of range. -/
def noWin : OnBytes.Aim := .inl (.key 0 (fun _ => 5, 0))
/-- The quantum attacker with this output in the place of its own. -/
def muted {G : Setup} (A : Attacker G) : Attacker G := A.around (fun i => pure (i, ())) fun _ _ => pure noWin
/-- The bound at Y = 0 for a quantum attacker, where Z is the advantage of one circuit against ML-KEM, for each choice of registers. -/
def AtKemCircuit (level : ℕ) : Claim := fun {G} k C n M r => let L := kemOnce k level n
  ∀ (A : Attacker G) (q d h : ℕ), A.Caps Play.isOra 1 q d h → q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → Sends Play.isOra A.shadow M →
    let c := 2 ^ 47 * (M + 2) + 2 * h
    Sends (fun _ => false) (L.run (muted A).shadow) (2 ^ 38 * (M + 2)) ∧ Nonempty (Coding L fun _ => false) ∧
    ∀ kem : Coding L fun _ => false, kem.Serves (muted A) q d c ∧ chanceOn k level n C r A.shadow ≤
      bound (G := G) level n M (Mix.mixed q d h) q d h 0 (cca k.K (Hosts k) k.m (kem.player (muted A) c))
/-- The bound at Y = 0 for a classical attacker, where Z is the advantage of the run of the same layers, with the counts of their own
calls and of their calls in the game. -/
def AtKemRun (level : ℕ) : Claim := fun {G} k C n M r => let L := kemOnce k level n
  ∀ (A : CombinedAdversary G) h, (∀ i, Law.Calls Play.isOra (A i) h) → h ≤ 2 ^ 180 → Sends Play.isOra A M →
    let B : CombinedAdversary G := fun i => (fun _ => noWin) <$> A i
    L.Own Play.isOra (Sum.elim (fun _ => false) fun _ => true) B (2 ^ 47 * (M + 2)) ∧
    Sends (fun _ => false) (L.run B) (2 ^ 38 * (M + 2)) ∧
    chanceOn k level n C r A ≤ bound (G := G) level n M (Gains.counted h) 0 0 h 0 (cca k.K (Hosts k) k.m (L.run B))
/-- Both bounds with no lattice term. -/
def FromKem (level : ℕ) : Claim := fun k C n M r => AtKemCircuit level k C n M r ∧ AtKemRun level k C n M r
/-- The quantum clause of ConcreteOnCoordinator, for each choice of registers, with the count of calls in the game on ML-KEM. The
lattice circuits run over the simulator that draws for the parties of a run. -/
def AtCircuits (level : ℕ) : Claim := fun {G} k C n M r => ∀ (A : Attacker G) (q d h : ℕ), A.Caps Play.isOra 1 q d h →
  q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → Sends Play.isOra A.shadow M →
  let Kem := Coding (kemOnce k level n) fun _ => false
  let Mlwe (κ) := Coding (coordinated k n (LightSimulator.deciding G κ)) fun _ => false
  let Sis (κ) := Coding (coordinated k n (LightSimulator.solving G κ)) fun _ => true
  let c := 2 ^ 52 * (M + 2) + 2 * h; let c' := 2 ^ 47 * (M + 2) + 2 * h
  Sends (fun _ => false) ((kemOnce k level n).run A.shadow) (2 ^ 38 * (M + 2)) ∧
  (Nonempty Kem ∧ ∀ κ, Nonempty (Mlwe κ) ∧ Nonempty (Sis κ)) ∧ ∀ (kem : Kem) (mlwe : ∀ κ, Mlwe κ) (sis : ∀ κ, Sis κ),
    kem.Serves A q d c' ∧ (∀ κ, (mlwe κ).Serves A q d c ∧ (sis κ).Serves A q d c) ∧
    ∀ Y Z : ℝ, cca k.K (Hosts k) k.m (kem.player A c') ≤ Z →
      (∀ κ < G.maxKeys, Chain.mlwe ((mlwe κ).player A c) + selfTarget ((sis κ).player A c) ≤ Y) →
      chanceOn k level n C r A.shadow ≤ bound (G := G) level n M (Mix.mixed q d h) q d h Y Z
/-- The code loses with at most the chance of the combined game at the same level, plus the stop at any gains of the attacker. -/
def WithinStop (level : ℕ) : Claim := fun {G} k C n M r => ∀ (A : CombinedAdversary G) (v : Gains), v.Bounds Play.isOra A →
  Sends Play.isOra A M → chanceOn k level n C r A ≤ (OnBytes.whole k level).chance (met k n A) + stopBound v (2 ^ 35) (33 * 2 ^ 35) M n

/-! ## Values, limits and witnesses -/
/-- The bound of FromKem is never below 2^-82 + Z, and at level 2 it says nothing from 2^23 batches on. The two rows hold below level
2, at up to 2^23 keys, 2^73 messages, 2^128 calls of each kind and depth 2^32, for fewer than 2^20 batches. -/
structure Values : Prop where
  floor : ∀ (G : Setup) level n M v q d h (Z : ℝ), 0 ≤ Z → 1 / 2 ^ 82 + Z ≤ bound (G := G) level n M v q d h 0 Z
  void : ∀ (G : Setup) n M v q d h (Z : ℝ), 0 ≤ Z → 2 ^ 23 ≤ n → 1 ≤ bound (G := G) 2 n M v q d h 0 Z
  rows : ∀ (G : Setup) level n M q d h (Z : ℝ), level < 2 → G.maxKeys ≤ 2 ^ 23 → M ≤ 2 ^ 73 → n < 2 ^ 20 → q ≤ 2 ^ 128 → d ≤ 2 ^ 32 →
    h ≤ 2 ^ 128 → (Z ≤ 1 / 2 ^ 84 → bound (G := G) level n M (Gains.counted h) 0 0 h 0 Z ≤ 1.26 / 2 ^ 82) ∧
      (Z ≤ 1 / 2 ^ 48 → bound (G := G) level n M (Mix.mixed q d h) q d h 0 Z ≤ 1.001 / 2 ^ 48)
/-- Whether a pick gives no set does not depend on the search. -/
def OneSearch : Prop := ∀ (G : Setup) (ρ : ℕ) (p : Selector G) (z₀ : Search G), (∃ z, (p.pick ρ z).2 = none) ↔ (p.pick ρ z₀).2 = none
/-- The stop at 2^73 messages with no oracle call, for 2^64 and for 2^67 batches. -/
def StopGrows : Prop := 1 / 2 ^ 6 ≤ stopBound (Mix.mixed 0 0 0) (2 ^ 35) (33 * 2 ^ 35) (2 ^ 73) (2 ^ 64) ∧
  1 ≤ stopBound (Mix.mixed 0 0 0) (2 ^ 35) (33 * 2 ^ 35) (2 ^ 73) (2 ^ 67)
/-- Each classical attacker is the shadow of a quantum one with no quantum call, so the quantum premises can be met. -/
def Lifts : Prop := ∀ (G : Setup) (A : CombinedAdversary G) h, (∀ i, Law.Calls Play.isOra (A i) h) →
  ∃ B : Attacker G, B.shadow = A ∧ B.Caps Play.isOra 1 0 0 h
/-- Three parties with a stand-in for ML-KEM that has no security. No ciphertext is allowed, so the solver has no challenge. -/
def quiet : Kit Witness.three := ⟨TopWitness.kem2, id, 0⟩
/-- A code whose plan blames the party j, and whose other calls panic. -/
def blamer (G : Setup) (j : MoulinMajority.Party G) : Code G Aeneas.Std.Result :=
  let no {α : Type} : Aeneas.Std.Result α := .fail .panic
  { B := Unit, W := Unit, R := Unit, P := Unit
    run := ⟨fun _ _ _ => no, fun _ _ _ => no, fun _ _ _ => no, fun _ => no, fun _ => no, fun _ _ => no, fun _ => no⟩
    signs := ⟨fun _ _ _ => no, fun _ _ _ => no, fun _ _ _ => no, fun _ => no, fun _ => no, fun _ _ => no, fun _ => no⟩
    batch _ _ _ _ _ := no, attempts _ := no, opens _ _ _ := no, complaint _ _ _ := no, plan _ _ _ := .ok ()
    read _ _ := { blamed := [j] }, pick _ _ := no, widen _ := no, bounded _ := false, note _ _ := no, signed _ := no }
/-- Control: within the premises, the code that blames an honest party loses at level 1 with chance 1 against an attacker with one
oracle call and one message. The loss comes from this blame: the same attacker has chance 0 at level 0, and chance 0 against the
code that blames the corrupt party. So each claim is false of the first code. The play runs no batch. -/
def BlamerLoses : Prop := let C (_ : Tables) := blamer Witness.three ⟨1, by decide⟩
  quiet.Ok ∧ Caps quiet 1 ∧
  (∃ A : CombinedAdversary Witness.three, (∀ i, Law.Calls Play.isOra (A i) 1) ∧ Sends Play.isOra A 1 ∧ ∀ r, chanceOn quiet 1 0 C r A = 1 ∧
    chanceOn quiet 0 0 C r A = 0 ∧ chanceOn quiet 1 0 (fun _ => blamer Witness.three ⟨0, by decide⟩) r A = 0) ∧
  ∀ r, ¬ AtKemCircuit 1 quiet C 0 1 r ∧ ¬ AtKemRun 1 quiet C 0 1 r ∧ ¬ AtCircuits 1 quiet C 0 1 r ∧ ¬ WithinStop 1 quiet C 0 1 r
end Blame
end Refine.MoulinMajorityFull
