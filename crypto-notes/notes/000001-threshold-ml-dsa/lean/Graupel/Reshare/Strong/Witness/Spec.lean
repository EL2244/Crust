import Graupel.Reshare.Strong.Statement.Dealt
import Graupel.Reshare.Strong.Statement.Generated
import Graupel.Witness.IdealKeygen.Resharing.Spec
import Graupel.Witness.Resharing.ReleaseSpec
import Graupel.Witness.Strong.Spec
/-! # Graupel across resharing: controls for the strong form by points

The premises on the evaluator are those of Resharing.Release and IdealKeygen.Claim, so their witnesses serve here. MetSigning,
MetAfter and Met, in the controls of these games, meet the premises on lines, moves and signers. OffWins, TwiceLoses, Beside,
Same, PlainWins, OnePoint and Excuses hold for each adversary. They tie the runs to the games of plain forgery and bound the
excuse for a given record. OnePoint counts by request and attempt, so it does not bound two requests with one batch name. No
claim tests which honest signer's pick is excused.

The others run a forger with unbounded time or the honest coordinator, on one request and at most one move, from committee
0. The two signatures of TwinsWin lie at w₁ = 0, so they win by their point alone unless a released attempt picked it, and
for a dealt key no premise makes the move or the signing run end. No claim shows two valid signatures at the point of a
released attempt. For a dealt key, TruePicks and HonestLoses test the excuse after a move and under the premise.
HonestLoses has content where luck exceeds its error terms, no claim gives such a case, and HonestLost has a degenerate
example with positive chance. RejectedPicks and Picks use fixed ciphertexts, which lie outside the premise once blocks pass.
After the ideal key generation no claim shows a release under the premise or after a move, or a signature from an honest
run, and with ideal links the forger sends no message to a machine. -/
noncomputable section
namespace Graupel.Reshare.Strong.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (stopped twins Constant)
open Graupel.Live (lastRound)
open Graupel.Reshare.Control (Player Everywhere Signing Opened Moved breaker moving movingL dflt carried signedAt movedFirst luckAfter)
open Graupel.Reshare.Release (Entry)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen.Control (passes)
open Graupel.Reshare.AfterKeygen.Control (after acting move forger Truly Distinct)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) {Q : Type} {R : Q → Type}

/-! ## Goals and programs -/
/-- The goal of Resharing.Release: a valid signature under a protected key, on a message with no released attempt. -/
def plain : Win E L kem (Forgery (types L kem.EK)) := fun F l f w => (· ∧ Release.Unsigned F l w f) <$> (model F).valid w 4 f
/-- A valid signature under a protected key, at a point that the record does not excuse. -/
def offPick : Win E L kem (Forgery (types L kem.EK)) := fun F l f w => do
  let ok ← (model F).valid w 4 f
  let r ← recompute (fun y => baseOracle (.H y)) f.origin.key f.msg f.sig
  let p ← picked l w f.origin f.msg
  pure (ok ∧ r.1 ++ w1Encode r.2.1 ∉ p)
/-- The record excuses two points for one released attempt of one request, or a point with no released attempt on the key's line. -/
def manyPoints : Win E L kem (Threshold.Holding (types L kem.EK) × Bytes) := fun F l x w =>
  (fun p => ¬ ∃ f : Threshold.Request (types L kem.EK) → Attempt → Bytes, ∀ y ∈ p, ∃ r o a,
    (model F).Line w true x.1 r.share ∧ r.msg = x.2 ∧ ReleasedOn l w r o a ∧ y = f r a) <$> picked l w x.1 x.2
/-- The key is protected and the message counts as signed in the sense of Resharing.Release, but no point is excused. -/
def signedBare : Win E L kem (Forgery (types L kem.EK)) := fun F l f w =>
  (fun p => (model F).Protects w true f.origin ∧ ¬ Release.Unsigned F l w f ∧ p = []) <$> picked l w f.origin f.msg
/-- The record excuses some point on the message. -/
def excusing {α : Type} (msg : Bytes) : Win E L kem α := fun _ l _ w => (· ≠ []) <$> picked l w ⟨w.pub.1.pk, committee 0⟩ msg
/-- Some candidate of the coordinator is a valid signature under a protected key, and as a list of one it does not win. -/
def validExcused (msg : Bytes) : Win E L kem (ByAttempt Sig) := fun F l σ w =>
  (fun ok => ∃ a, ok a) <$> each 56 fun a => (σ a).elim (pure False) fun s => do
    let f : Forgery (types L kem.EK) := ⟨⟨w.pub.1.pk, committee 0⟩, msg, s⟩
    let ok ← (model F).valid w 4 f
    (ok ∧ ¬ ·) <$> pointGoal F l (f.origin, msg, [s]) w
variable {F}
/-- The adversary's signature, listed k times. -/
def copies (k : ℕ) (A : Given F → Prog Q R (Forgery (types L kem.EK))) : Lister F R :=
  fun y => (fun f => (f.origin, f.msg, List.replicate k f.sig)) <$> A y
variable (F)
/-- Two different signatures at the point with w₁ = 0, found with unbounded time. -/
def pair (pk : PK) (msg : Bytes) : Player F (Many L kem.EK) :=
  (fun p => (⟨pk, committee 0⟩, msg, [p.1.sig, p.2])) <$> carried F 0 (twins F.base _ _ pk msg)

/-! ## Each run -/
/-- One statement for each run and each adversary with one signature. -/
def Runs (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (Q : Type) (R : Q → Type),
    Course F R → (Given F → Prog Q R (Forgery (types L kem.EK))) → Prop) : Prop := ∀ E L kem F Q R G A, p E L kem F Q R G A
/-- As a list of one, a signature wins exactly if it is valid under a protected key and its point is not excused. -/
def OffWins : Prop := Runs fun _ _ _ _ _ _ G A => G.success pointGoal (copies 1 A) = G.success offPick A
/-- The empty list loses, and one signature given twice wins as often as given once. -/
def TwiceLoses : Prop := Runs fun _ _ _ _ _ _ G A =>
  G.success pointGoal (copies 0 A) = 0 ∧ G.success pointGoal (copies 2 A) = G.success pointGoal (copies 1 A)
/-- Further signatures that the adversary lists before and after, valid or not, spoil no win. -/
def Beside : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (Q : Type) (R : Q → Type) (G : Course F R)
  (A : Given F → Prog Q R (Many L kem.EK × List Sig × List Sig)), G.success pointGoal (fun y => (·.1) <$> A y) ≤
    G.success pointGoal fun y => (fun a => (a.1.1, a.1.2.1, a.2.1 ++ a.1.2.2 ++ a.2.2)) <$> A y

/-! ## A dealt key -/
namespace Dealt
open Strong.Dealt (course onCiphertexts)
/-- With the goal of plain forgery, the run is the game of Resharing.ReleaseClear, for each rule of the record. -/
def Same : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C e (A : Adversary F),
  (course F C e).success plain A = Release.forgeWith F C A e
/-- Under each rule, a plain forgery wins as a list of one. -/
def PlainWins : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C e (A : Adversary F),
  Release.forgeWith F C A e ≤ Strong.Dealt.forge F C e (copies 1 A)
/-- Under each rule, a released attempt of a request excuses one point at most. -/
def OnePoint : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C e A,
  (course F C e).success manyPoints A = 0
/-- On ciphertexts, a release in any committee on the key's line excuses a point. -/
def Excuses : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C A,
  (course F C (onCiphertexts F)).success signedBare A = 0
/-- The forger with unbounded time wins for sure, with four calls of the hash, and also as a quantum program. -/
def Won : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C e msg, Fits C →
  let A : Lister F (Moves F) := copies 1 fun y => breaker F y.1.1.pk msg
  Bounded Move.isOracle A 4 0 1 ∧ Strong.Dealt.forge F C e A = 1 ∧
    ∃ B : QuantumLister F (Moves F), QuantumBounded Move.isOracle B 0 0 4 0 1 ∧ Strong.Dealt.forge F C e B.shadow = 1
/-- After the messages of a move to committee r and of a signing run there, with any reports, two signatures at one point win
for sure. -/
def TwinsWin : Prop := Everywhere fun _ _ _ F C S r t I msg => ∀ e lie,
  Strong.Dealt.forge F C e (fun y => do let _ ← signedAt F C S r t I msg lie y; pair F y.1.1.pk msg) = 1
/-- If each ciphertext for 1 - b holds a bit that rejects, no point is excused, whatever the coordinator reports. -/
def RejectedPicks : Prop := Everywhere fun E _ _ F C S r t I msg => ∀ y lie, (∀ i table b k g, E.rejectAt i table b k g = (y, 0)) →
  Graupel.Release.nearest P (coefficients y 0) ≠ 0 →
  (course F C (onCiphertexts F)).success (excusing msg) (signedAt F C S r t I msg lie) = 0
/-- Let all blocks pass and the builds be alike. After true reports in committee r, some point is excused with chance 0.19 or
more, unless the evaluator is wrong for the key or the dealer's errors are long. -/
def TruePicks : Prop := Everywhere fun E _ kem F C S r t I msg => ∀ ε, Signing C S r t I → Opened kem → 0 ≤ ε → E.Correct ε →
  E.Alike → (∀ b, E.passes b) → 0.19 - (ε + 2 ^ (-193 : ℝ) + 2 ^ (-1248 : ℝ)) ≤
    (course F C (onCiphertexts F)).success (excusing msg) (signedAt F C S r t I msg id)
/-- The chance that the honest coordinator gets a valid signature that does not win, from committee r after the move. -/
def honestExcused (S : Finset Party) (r : L.Place) (t : Task) (I : Finset Attempt) (msg : Bytes) : ℝ :=
  (course F C (onCiphertexts F)).success (validExcused msg) fun y =>
    movedFirst F C S r t I msg y >>= fun x => carried F r (lastRound F.base _ _ y.1.1.pk t x)
/-- Let the builds be alike. After a move, a lucky run of honest members of committee r ends with a valid signature that does
not win, unless the evaluator is wrong for the key or the dealer's errors are long. -/
def HonestLoses : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C S r t I msg (ε : ℝ),
  Opened kem → Moved C S r t I → Tolerated C r → 0 ≤ ε → E.Correct ε → E.Alike →
  luckAfter F C S r t I msg - (ε + 2 ^ (-193 : ℝ) + 2 ^ (-1248 : ℝ)) ≤ honestExcused F C S r t I msg
/-- For some evaluator that meets the premise, and some KEM, hash and PRF, each such run ends so with positive chance. The example
is that of DeliveredAfter, on the key 0 and the matrix 0 with a constant hash. -/
def HonestLost : Prop := ∃ (E : Evaluator) (kem : Kem), E.Correct (2 ^ (-256 : ℝ)) ∧ E.Alike ∧ Opened kem ∧ ∀ L : Line,
  ∃ F : Prims E L kem.CT, ∀ C S r t I msg, Moved C S r t I → Tolerated C r → 0 < honestExcused F C S r t I msg
def Claims : Prop := Same ∧ PlainWins ∧ OnePoint ∧ Excuses ∧ Won ∧ TwinsWin ∧ RejectedPicks ∧ TruePicks ∧ HonestLoses ∧ HonestLost
end Dealt

/-! ## After the ideal key generation -/
namespace Generated
open Strong.Generated (course linked)
open AfterKeygen (isOracle)
/-- With the goal of plain forgery and under each test, the run is the game of IdealKeygen.Resharing.Game, and the run with
ideal links is the game that IdealKeygen.Resharing.Claim uses in ideal and in IdealAnswered. -/
def Same : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : AfterKeygen.Adversary F) test,
  (course F C test).success plain A = AfterKeygen.forge F C test A ∧
  (linked F C test).success plain A = (prfs F false).chance ((toPrf F C 6).run ((AfterKeygen.toStores F C test).run A))
/-- Under each test and in both runs, a plain forgery wins as a list of one. -/
def PlainWins : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C test (A : AfterKeygen.Adversary F),
  ∀ G ∈ [course F C test, linked F C test], G.success plain A ≤ G.success pointGoal (copies 1 A)
/-- Under each test and in both runs, a released attempt of a request excuses one point at most. -/
def OnePoint : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C test A,
  ∀ G ∈ [course F C test, linked F C test], G.success manyPoints A = 0
/-- With real links and under each test, a release in any committee on the key's line excuses a point. -/
def Excuses : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C test A,
  (course F C test).success signedBare A = 0
/-- Under each test, the forger wins exactly if the keys pass the test, with four calls of the hash and two messages, and also as a quantum
program. With ideal links it does so if the names of the sharing and of the committees have different hashes. -/
def Won : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C c d msg, Fits C →
  let A : Lister F (AfterKeygen.Reply F) := copies 1 (after F c d (forger F msg))
  Bounded (isOracle F) A 4 2 1 ∧ (∀ test, Strong.Generated.forge F C test A = passes c d) ∧
    (Distinct F d.handle → ∀ test, (linked F C test).success pointGoal A = passes c d) ∧
    ∃ B : QuantumLister F (AfterKeygen.Reply F), QuantumBounded (isOracle F) B 0 0 4 2 1 ∧ Strong.Generated.forge F C Opens B.shadow = passes c d
/-- After an honest move, two signatures at one point win exactly if the keys pass, if no handle of a new sharing can be the
picked one. -/
def TwinsWin : Prop := Truly fun _ _ _ F C S r c d => (∀ h ∈ d.handle, ∀ v l, F.hash (.inr (.handle v l)) ≠ h) → ∀ test msg,
  Strong.Generated.forge F C test (after F c d fun t => do move F d S r t; acting F (pair F t.pk msg)) = passes c d
/-- All builds form (x, 0) for v and (y, 0) for 1 - b, and the coordinator reports v' on each attempt to honest signers of
committee 0. A point is excused with positive chance if x holds v' and y holds a bit that accepts, and otherwise never. -/
def Picks : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (a : Task) I msg, Fits C →
  L.t 0 ≤ #a.signers → (∀ j ∈ a.signers, j.val < L.n 0 ∧ (0, j) ∉ C) → I.Nonempty → (∀ b ∈ I, a.Has b) →
  (∀ table streams, E.passes (E.eval table streams)) → ∀ x y, Constant E x y → ∀ (v' : Fin P4) c d,
  let chance := (course F C Opens).success (excusing msg) (after F c d fun t =>
    acting F (carried F 0 (stopped F.base _ _ (fun _ => v') t.pk a I msg a.signers)))
  if Graupel.Release.nearest P4 (coefficients x 0) = v' ∧ Graupel.Release.nearest P (coefficients y 0) = 0 then
    0 < passes c d → 0 < chance else chance = 0
def Claims : Prop := Same ∧ PlainWins ∧ OnePoint ∧ Excuses ∧ Won ∧ TwinsWin ∧ Picks
end Generated
end Graupel.Reshare.Strong.Control
