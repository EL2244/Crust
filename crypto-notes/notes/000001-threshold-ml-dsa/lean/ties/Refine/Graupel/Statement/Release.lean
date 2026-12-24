import Refine.Graupel.Statement.Game
import Refine.Graupel.Statement.Hash
import Graupel.Statement.Release.Clear
import Graupel.Statement.Release.Corollaries
import Graupel.Statement.Release.Reading
/-! # Unforgeability of the crate's calls, counted at a true release

The game of Statement/Game keeps one more record, which no machine reads: the value that a machine held at each last
message, with the bytes that it answered. A message counts as signed only once all honest signers of one request have
answered the same bytes, and for one attempt on one view each of them held an encryption of the reported value and an
encryption of an accepting bit. Both are read under the dealt shares, as in Graupel/Statement/Release/Game, so the
engine's circuit, which is not translated, also decides what counts. No claim gives the count in the clear for this game
(2 ε in the model). ClearAtRelease reads one value in the clear.

ε is the error to which the engine's evaluator is correct, and no claim gives it for the crate's circuit (2 ^ (-130.91) is
proved for a circuit written in Lean). The dealer and the loading are the model's, so ρ and the signing key are drawn
directly. Statement/Start carries the specified dealer's seeds, on two oracles apart from H, and no claim covers the crate's
dealer. All machines run one build with one choice of kernels, so the record does not compare the digests in the pads. The solvers' work on stored keys, files and
decoding is not counted. The limits of Statement, Statement/Game, Statement/Unforgeable and of Release/Claim and
Release/Corollaries in Graupel/Statement apply. -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe
  Finset Function MeasureTheory
open _root_.Graupel.Release (plaintext)
/-- The bytes y report one value for each live attempt of x, and z names the view of the last round and an attempt. Its
encryption of v holds the reported value, and the engine's encryption of 1 - b at the range of this value holds 0. -/
def Opens {Eng Blk Att : Type} (I : engine.Engine Eng Blk Att) (e : Eng) {E : Evaluator} (F : Primitives E) (p : Party → State E)
    (x : party.StatisticShared Eng Blk Att) (y : Bytes) (z : Digest × Attempt) : Prop :=
  ∃ (S : Finset Party) (v : ByAttempt (Fin P4)), bytes x.batch.signer.task.signers.val = numbers S ∧ y = valuesBytes v ∧
    (∀ a, (v a).isSome ↔ ∃ l ∈ x.live.val, l.number.val = a.val) ∧ z.1 = F.hash (.values (dig x.view) v) ∧
    ∃ v' ∈ v z.2, ∃ l ∈ x.live.val, l.number.val = z.2.val ∧ ∃ o ∈ x.batch.own.val[z.2.val]?,
      (∃ ct, HoldsCiphertext l.statistic ct ∧ plaintext p S P4 ct = v') ∧
      ∀ refused, refused.val = List.ofFn (fun cell : Fin 32 => !window (128 * cell) (rangeOf v')) →
        I.reject_bit e o.ciphertexts refused ⦃ bit => ∃ ct, HoldsCiphertext bit ct ∧ plaintext p S P ct = 0 ⦄
/-- On a value that stands for a run of the model, this is the test of the model's record. -/
def ReadsAtRelease : Prop := ∀ (C : Setting) (p : Party → State C.E) x t rid view live batch, C.Told x (.told t rid view live) batch →
  ∀ y z, Opens C.I C.table.engine C.F p x y z ↔ ∃ v, On (fun a => (live a).isSome) v ∧ y = valuesBytes v ∧
    z.1 = C.F.hash (.values view v) ∧ ∃ k ∈ live z.2, ∃ v' ∈ v z.2, Release.Opens p t.signers C.p z.2 k v'
/-- On keys for which the evaluator is right, and at states that dealt parties reach, it is the test in the clear. -/
def ClearAtRelease : Prop := ∀ (C : Setting) (κ : _root_.Graupel.Keys) (T : ℕ) (c : Fin (T - 1) → RQ) (p : Party → Secrets)
  (state : Party → State C.E), C.E.Right κ → 0 < T → (∀ i, (p i).id = i ∧ (p i).T = T ∧ (p i).table = κ.table ∧
    (p i).share = ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k) → (∀ i, Release.Reached (p i) (state i)) →
  ∀ i run t rid view live, (state i).run run = .told t rid view live → C.p = (state i).secrets →
  ∀ x batch, C.Told x (.told t rid view live) batch → ∀ y z, Opens C.I C.table.engine C.F state x y z ↔
    ∃ v, On (fun a => (live a).isSome) v ∧ y = valuesBytes v ∧ z.1 = C.F.hash (.values view v) ∧
      ∃ k ∈ live z.2, ∃ v' ∈ v z.2, Release.Clear κ z.2 k v'
/-- These premises can be met together, on a value with a live attempt. -/
def ClearMet : Prop := ∃ (C : Setting) (κ : _root_.Graupel.Keys) (T : ℕ) (c : Fin (T - 1) → RQ) (p : Party → Secrets)
  (state : Party → State C.E), C.E.Right κ ∧ 0 < T ∧ (∀ i, (p i).id = i ∧ (p i).T = T ∧ (p i).table = κ.table ∧
    (p i).share = ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k) ∧ (∀ i, Release.Reached (p i) (state i)) ∧
  ∃ i run t rid view live, (state i).run run = .told t rid view live ∧ C.p = (state i).secrets ∧
    ∃ x batch, C.Told x (.told t rid view live) batch ∧ x.live.val ≠ []
/-- Some value with a live attempt meets the premise, and the test holds on one report and fails on another. -/
def BothWays : Prop := ∃ (C : Setting) (x : _) (t rid view live batch : _), C.Told x (.told t rid view live) batch ∧
  ∃ (p : Party → State C.E) (v w : ByAttempt (Fin P4)) (a : Attempt), On (fun a => (live a).isSome) v ∧ On (fun a => (live a).isSome) w ∧
    Opens C.I C.table.engine C.F p x (valuesBytes v) (C.F.hash (.values view v), a) ∧
    ¬ Opens C.I C.table.engine C.F p x (valuesBytes w) (C.F.hash (.values view w), a)
namespace Deployment
variable (D : Deployment) (f : D.Steps)
/-- A machine, its run, the value that it held and the bytes of the last round. -/
abbrev Last := Party × ℕ × party.StatisticShared D.Eng D.Blk D.Att × Bytes
/-- What a move adds to the record, from the machines before it. -/
def lasts (g : Config (D.schemeWith f)) : (x : Move (D.schemeWith f)) → x.Reply → List D.Last
  | .step i run (.inr (some y)), some (some _, _) => match (g.state i).run run with | .told x => [(i, run, x, y)] | _ => []
  | _, _ => []
/-- Party c finished a run on the request r with the inputs y, and a last message of a run on r opens at z. -/
def Released (p : Party → State D.E) (l : List D.Last) (w : Log (D.schemeWith f)) (y : Digest × Bytes × Bytes) (z : Digest × Attempt)
    (c : Party) (r : Request types) : Prop :=
  D.Finished f w y c r ∧ ∃ run x b, w.Started c run (.sign r) ∧ (c, run, x, b) ∈ l ∧ Opens D.I (D.load (p c).secrets.table).engine D.F p x b z
/-- The run of A from the dealt key d, with the record. -/
def recorded (C : Finset Party) (A : D.Attacker) (d : Table × (Party → State D.E)) :=
  ((A (d.1, fun i => if i ∈ C then some (D.machine (d.2 i).secrets) else none)).via (D.pass f)).serve
    (fun x g => (fun r => (r.1, r.2, D.lasts f g.1 x r.1 ++ g.2)) <$> (D.modelWith f).answer x g.1)
    ((⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩ : Config (D.schemeWith f)), [])
/-- The chance of a forgery at this count, when the oracles are the table O. -/
def forgeReleasedAt (C : Finset Party) (A : D.Attacker) (O : Table') : ℝ := let f := D.step (D.X O)
  (Env.fixed O).Pr do
    let d ← deal D.F D.T D.N
    let r ← D.recorded f C A d
    (D.modelWith f).forged 4 (fun w x => ∀ y z, (D.modelWith f).New w (D.Released f d.2 r.2.2 w y z) true 4 x) r.1 r.2.1
/-- The value of an entry stands for a run of the model at the party's dealt secrets. -/
def Stands (O : Table') (p : Secrets) (x : party.StatisticShared D.Eng D.Blk D.Att) : Prop := ∃ sizes matrix t rid view live batch,
  Setting.Told ⟨D.X O, D.σ, O, D.F, D.oracles O, D.hashes O, D.prfs O, p, sizes, matrix, D.I, D.load p.table, D.law p.table, D.R,
    D.reports O, D.file p.table, D.ring _, D.signing _⟩ x (.told t rid view live) batch
end Deployment
/-- Each entry of the record does, so ReadsAtRelease applies to it. -/
def RecordStands : Prop := ∀ (D : Deployment) O C A, ∀ d ∈ (Common.fixed O (deal D.F D.T D.N)).support,
  ∀ r ∈ (Common.fixed O (D.recorded (D.step (D.X O)) C A d)).support, ∀ e ∈ r.2.2, D.Stands O (d.2 e.1).secrets e.2.2.1
/-- On some deployment on the crate's own PRF, inside the premise, some run fills the record at each table and dealt key. -/
def Filled : Prop := ∃ D : Deployment, D.F.prf = Hash.standardPrf ∧ D.E.Correct (2 ^ (-990 : ℝ)) ∧ ∀ O,
  ∀ d ∈ (Common.fixed O (deal D.F D.T D.N)).support, ∃ C A, ∃ r ∈ (Common.fixed O (D.recorded (D.step (D.X O)) C A d)).support, r.2.2 ≠ []
/-- At each table the adversary forges on the crate's calls at most as often as the relayed one in the model's game, and
the mean of the latter over tables is the chance that the model's theorem bounds. -/
def CarriedAtRelease : Prop := ∀ (D : Deployment) (C : Finset Party) (A : D.Attacker),
  let g (O : Table') := (Env.fixed O).Pr (Release.play D.F D.T D.N C (D.relay A) >>= fun r => Release.goal D.F D.T D.N r.2.2 r.1 r.2.1)
  (∀ O, D.forgeReleasedAt C A O ≤ g O) ∧ Measurable g ∧ ∫ O, g O ∂tables = Release.forge D.F D.T D.N C (D.relay A)
/-- The bound of Graupel.unforgeable_at_release, on the crate's calls. -/
def UnforgeableAtRelease : Prop := ∀ (D : Deployment) (C : Finset Party) (ε : ℝ) (A : D.Attacker) (qH M : ℕ),
  #C < D.T → 0 ≤ ε → D.E.Correct ε → (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) → let B := D.relay A
  ∃ g : Table' → ℝ, Integrable g tables ∧ (∀ O, D.forgeReleasedAt C A O ≤ g O) ∧ ∫ O, g O ∂tables ≤
    bound (calls qH M) ε (Release.advPrf D.F D.T D.N C B + advCollision D.F D.T D.N C B) (Release.machinery D.F D.T D.N C B)
      (2 ^ (1.21 : ℝ) * Release.advForgery D.F D.T D.N C B)
/-- The same, with x in place of the generator's term and y in place of the forger's chance. -/
def AtReleaseWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (D : Deployment) (C : Finset Party) (ε : ℝ) (A : D.Attacker) (qH M : ℕ),
  #C < D.T → 0 ≤ ε → D.E.Correct ε → (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) → let B := D.relay A
  ∃ g : Table' → ℝ, Integrable g tables ∧ (∀ O, D.forgeReleasedAt C A O ≤ g O) ∧ ∫ O, g O ∂tables ≤
    bound (calls qH M) ε (Release.advPrf D.F D.T D.N C B + advCollision D.F D.T D.N C B)
      (Release.advOpening D.F D.T D.N C B + Release.advCircular D.F D.T D.N C B + x ((Release.Solver.generator D.F D.T D.N C).run B ()) +
        Release.advLock D.F D.T D.N C B) (2 ^ (1.21 : ℝ) * y ((Release.Solver.forger D.F D.T D.N C).run B))
/-- The classical forms of Graupel.release_from_standard. -/
def FromStandardAtRelease : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, AtReleaseWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → AtReleaseWith x (_root_.Graupel.advStock passes pre S)
/-- The relayed adversary keeps the caps, so the counts of the model's solvers at this count hold for it. -/
def CountsAtRelease : Prop := ∀ (D : Deployment) C (A : D.Attacker) (qH M : ℕ),
  (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) → let B := D.relay A
  Bounded D.F D.T D.N B qH M ∧ Asks ((Release.toPrf D.F D.T D.N C).run B ()) (2 ^ 14 * (M + 2)) ∧
    Standard.Few (Release.Solver.forger D.F D.T D.N C) (Release.Solver.generator D.F D.T D.N C) B (qH + 2 ^ 23 * (M + 2))
/-- A forgery that counts at the last message counts at a true release, and the game can be won. -/
def LaterAtRelease : Prop := ∀ D : Deployment, (∀ C A O, D.forgeAt .answered C A O ≤ D.forgeReleasedAt C A O) ∧
  ∃ A : D.Attacker, (∀ v, (A v).Calls (fun _ => true) 4) ∧ ∀ O, D.forgeReleasedAt ∅ A O = 1
/-- Take some deployment on the crate's own hash and PRF, inside the premise. For each verdict b there are keys for which the
evaluator is right, and a table that gives each block the streams α and each point one challenge, on which the rejection
test gives the value x.1 and the verdict b. For each value v', some run from the dealt states asks for attempt 0 alone and
ends with one entry, which reports v'. The message then counts as signed at the last message. It counts as signed at a true release exactly if v' is
the value of the test and the test accepts. If not, the adversary forges more often at a true release. In the proof one of
two signers is honest, so the comparison of views between signers and the tie of an entry to its request rest on reading. No rate is given. -/
def DecidesAtRelease : Prop := ∃ D : Deployment, Hash.StandardHash D.F.hash ∧ D.F.prf = Hash.standardPrf ∧
  D.E.Correct (2 ^ (-990 : ℝ)) ∧ ∀ b : Bool, ∃ (κ : _root_.Graupel.Keys) (α : Streams) (o : Out) (O : Table'), D.E.Right κ ∧
    (∀ id, O (.streams id) = α) ∧ (∀ x, O (.H x) = o) ∧
    let x := rejectionTest (generate (seedOf κ.sk) α) 0 (sampleInBall o) κ.s κ.Γ; let f := D.step (D.X O)
    x.2 (rangeOf x.1) = b ∧ ∀ v' : Fin P4, ∃ c K C A,
      let p (i : Party) : State D.E := ⟨Release.dealt D.F D.T D.N κ c K i, fun _ => .idle, fun _ => none⟩
      (κ.table, p) ∈ (Common.fixed O (deal D.F D.T D.N)).support ∧ #C < D.T ∧
      (∃ r ∈ (Common.fixed O (D.recorded f C A (κ.table, p))).support,
        (∃ e v, r.2.2 = [e] ∧ e.2.2.2 = valuesBytes v ∧ v 0 = some v') ∧
        (∀ i run q, r.2.1.log.Started i run (.sign q) → ∃ rid, q.aux = .inr (rid, {0})) ∧ ¬ D.Unsigned f .answered r.2.1.log r.1 ∧
        ((∀ y z, (D.modelWith f).New r.2.1.log (D.Released f p r.2.2 r.2.1.log y z) true 4 r.1) ↔ ¬ (v' = x.1 ∧ b))) ∧
      (¬ (v' = x.1 ∧ b) → D.forgeAt .answered C A O < D.forgeReleasedAt C A O)
end Refine.Graupel
