import Graupel.Statement.Costs
import Graupel.Statement.Reductions.Lifting
import Graupel.Statement.Resharing.FromCca
/-! # Graupel across resharing: a new party waits for the honest dealers

The game is that of the claims across resharing: a dealt key, committees fixed at the start, static corruption, ML-KEM
keys made honestly and the caps of the model. No bound on corrupt parties is asked. The event reads the log alone. The
claims say nothing of a request whose old signers are all corrupt, of the points that reach a new party, which the tags
do not cover, of the order of tests and streams within round 4, or of adaptive corruption.

The term 2 ^ (-248) for each message is not the floor. The step to IND-CCA with one capsule has the price that FromCca
describes: at 256 honest members, 2 ^ 40 terms, 2 ^ (-134.8) for failures at the mean rate 2 ^ (-174.8), and 2 ^ 81 times
the spread. The terms on the PRF are games on many keys, and no claim here counts these keys. Calls are counted, and work
is not: each reduction runs the dealer, the key pairs of ML-KEM, all honest parties and the evaluator, as the header of
Resharing/Costs describes, and it decides the event by a pass over the log. -/
noncomputable section
namespace Graupel.Reshare.Gate
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT}

/-- The command that starts a run on the request q. -/
def asking (pk : PK) (q : Request L) : Command (types L kem.EK) :=
  .reshare ⟨pk, committee q.old⟩ (committee q.new) (.inr (q.signers, q.handle))
/-- The machine s was asked for the move q in its run r, and passed round 2 there on the list of nonces u. -/
def Joined (w : Log (scheme F)) (s : Seat L) (r : ℕ) (q : Request L) (u : Number → Option Digest) : Prop :=
  w.Started s r (asking w.pub.1.pk q) ∧ ∃ caps t n, .step s r (.inr (.inr (.greetings u caps))) (.inr (.tags t)) n ∈ w.events
/-- The machine s sent y in its run r. -/
def Sent (w : Log (scheme F)) (s : Seat L) (r : ℕ) (y : Reply kem.CT) : Prop := ∃ x n, .step s r x (.inr y) n ∈ w.events
/-- The replies of a new party that has added its points, sent its list or stored its share. -/
def Goes : Reply kem.CT → Prop | .bytes _ | .list _ | .stored _ => True | _ => False
/-- An honest new party has sent such a reply, and an honest old signer of its request has not dealt in a run on the same
request and nonces. -/
def Ahead (w : Log (scheme F)) : Prop := ∃ s r q u y, Joined w s r q u ∧ Sent w s r y ∧ Goes y ∧ ∃ j ∈ q.signers,
  ¬ w.Corrupt (q.old, j) ∧ ¬ ∃ r' p t, Joined w (q.old, j) r' q u ∧ Sent w (q.old, j) r' (.points p t)
/-- This held at some time of the game. The log lists the newest event first. -/
def Once (w : Log (scheme F)) : Prop := ∃ l, l <:+ w.events ∧ Ahead (F := F) ⟨w.pub, l⟩
variable (F) (C : Finset (Seat L)) (A : Adversary F)
/-- The chance that the adversary reaches such a state. Its output plays no part. -/
def ahead : ℝ := (model F).adv (.random Oracles.dist) C (fun _ g => pure (Once g.log)) A
/-- The last step of the reductions, which is lost unless the trace meets P. -/
def seen (P : Trace E L → Prop) (_ : Forgery (types L kem.EK)) (g : Players F) : Prog Oracles Oracles.Ans Bool :=
  pure (decide (Once g.log ∧ P g.trace))
/-- The layer of the honest parties with this last step, which calls the stores. -/
def parties := players F C (seen F (Apart F))
/-- The terms on the hash and on the PRF, beside a term x on ML-KEM. Each reduction is one composed layer. -/
def terms (x : ℝ) : ℝ := collision F ((toCollision F C).run A ()) + x +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) (((parties F C).comp (toPrf F C level)).run A ())
/-- The reduction to ML-KEM with many capsules. -/
def capsules := ((parties F C).comp (toKem F C)).run A
/-- For an adversary that sends M messages. Its calls of the random oracles are not counted, since no term reads them. -/
def Waits : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)
  (M : ℕ), (∀ x, Law.Calls (!Move.isOracle ·) (A x) M) → ahead F C A ≤ terms F C A
    (max 0 ((kems L kem true).chance (capsules F C A) - (kems L kem false).chance (capsules F C A))) + (M + 3) / 2 ^ 248
/-- The same down to IND-CCA with one capsule, paid once for each request at each honest member. -/
def WaitsFromCca : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (A : Adversary F) (M : ℕ) (ρ : Rates kem), (∀ x, Law.Calls (!Move.isOracle ·) (A x) M) → ahead F C A ≤
    terms F C A (rungs (capsules F C A) (most C) (2 ^ 40) (2 ^ 40) ρ.δ ρ.δ' ρ.γ) + (M + 3) / 2 ^ 248
/-- The reductions make at most 2 ^ 9 calls to ML-KEM and 2 ^ 14 to the PRF for each message. A quantum program stands for
each and for the search for a collision, with one call, to private random oracles, for each call in superposition. The
step from these programs to the games on single capsules, as in CcaRows and CcaGame, is not stated here. -/
def Costs : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (M : ℕ),
  let P := parties F C
  (∀ A : Adversary F, (∀ x, Law.Calls (!Move.isOracle ·) (A x) M) → (∀ x, Asks (capsules F C A x) (2 ^ 9 * (M + 2))) ∧
    ∀ level, Asks ((P.comp (toPrf F C level)).run A ()) (2 ^ 14 * (M + 2))) ∧
  ∀ (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h : ℕ),
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    (∀ a, Proof.Solver.Lifts (toCollision F C) (fun _ => false) B a 1 q d (2 ^ 23 * (M + 2) + 1 * h) 0) ∧ ∀ a,
    Proof.Solver.Lifts (P.comp (toKem F C)) (fun _ => false) B a 1 q d (2 ^ 15 * (M + 2) + 1 * h) (2 ^ 9 * (M + 2)) ∧
    ∀ level, Proof.Solver.Lifts (P.comp (toPrf F C level)) (fun _ => false) B a 1 q d (2 ^ 15 * (M + 2) + 1 * h) (2 ^ 14 * (M + 2))
end Graupel.Reshare.Gate
