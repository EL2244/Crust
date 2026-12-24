import Graupel.Statement.Tamper.Strong.Claim
import Graupel.Witness.Strong.Release.PointSpec
import Graupel.Witness.Tamper.GameSpec
/-! # Graupel after a tampered key generation: controls for the strong form by points

The premise is that of Tamper.Claim, so its witnesses serve here (CorrectSpec, Premise.every). The first four claims hold for
each adversary, and they tie the game to the game of plain forgery after the change and to the game by points with a dealt
key. OffWins and OnePoint hold for each adversary too, and they bound the excuse for a given record. After a change that
moves something, no control tests that the record marks the released attempts alone and no other attempt of their request.
The others run a forger with unbounded time or the honest coordinator.

Picks uses evaluators with fixed ciphertexts, which lie outside the premise. HonestLoses runs inside it, after the change
that moves nothing, with an evaluator that is no program and a PRF that is not secure. No claim shows a signature from an
honest run after another change. The two signatures of TwinsWin lie at w₁ = 0, so they win by their point alone unless a
released attempt picked it. No claim shows a run in which one signature wins beside a release, or two valid signatures at
the point of a released attempt. -/
noncomputable section
namespace Graupel.Tamper.Strong.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (breaker twins stopped Honestly Constant)
open Graupel.Release.Marks (Mark ReleasedOn pointGoal picked)
open Graupel.Tamper.Control (after nothing passes)
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- With the goal of plain forgery, the run is the game of Tamper.Release.Game. -/
def Same : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C test (A : Adversary F T N),
  (course F T N C test).success C (fun l => Graupel.Release.goal F T N (l.map (·.1))) A = Release.forge F T N C test A
/-- The goal by points reads no hash of the record. -/
def NoHash : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (l : List Mark),
  pointGoal F T N (blank (l.map (·.1))) = pointGoal F T N l
/-- After the change that moves nothing, the game is that with a dealt key, up to the chance of long errors of the dealer. -/
def Contains : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : ManyAdversary F T N), 0 < T →
  let p := forge F T N C Opens fun y => after F T N (nothing C y) (A y)
  p ≤ Graupel.Release.Marks.forgePoints F T N C A ∧ Graupel.Release.Marks.forgePoints F T N C A ≤ p + 2 ^ (-993 : ℝ)
/-- Under each test, a plain forgery wins as a list of one. -/
def PlainWins : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C test (A : Adversary F T N),
  Release.forge F T N C test A ≤ forge F T N C test fun y => (fun f => (f.origin, f.msg, [f.sig])) <$> A y
/-- A valid signature under a protected key, at a point that the record does not excuse. -/
def offPick (l : List Mark) : Goal (scheme F T N) (Forgery types) := fun f g => do
  let ok ← (model F T N).valid g.log 4 f
  let z ← [f.sig].mapM fun s => (fun r => r.1 ++ w1Encode r.2.1) <$> recompute (fun y => call (Oracle.H y)) f.origin.key f.msg s
  let p ← picked F T N l g.log f.origin f.msg
  pure (ok ∧ ∀ y ∈ z, y ∉ p)
/-- Under each test, such a signature wins as a list of one, whatever else was released. -/
def OffWins : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C test (A : Adversary F T N),
  (course F T N C test).success C (offPick F T N) A ≤ forge F T N C test fun y => (fun f => (f.origin, f.msg, [f.sig])) <$> A y
/-- The record excuses two points for one released attempt of one request, or a point with no released attempt. -/
def manyPoints (l : List Mark) : Goal (scheme F T N) (Threshold.Holding types × Bytes) := fun x g =>
  (fun p => ¬ ∃ f : Request types → Attempt → Bytes, ∀ y ∈ p, ∃ r o a,
    r.share = x.1 ∧ r.msg = x.2 ∧ ReleasedOn F T N l g.log r o a ∧ y = f r a) <$> picked F T N l g.log x.1 x.2
/-- Under each test, this never happens for the key and the message that A names. -/
def OnePoint : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C test A, (course F T N C test).success C (manyPoints F T N) A = 0
/-- After a fixed change, the forger wins exactly if the change passes the test, with four calls of the hash. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) test d msg, #C < T →
  let A : Lister F T N := fun y => after F T N d ((fun f => (f.origin, f.msg, [f.sig])) <$> breaker F T N y.1.pk msg)
  (∀ x, Law.Calls (isOracle F T N) (A x) 4 ∧ Law.Calls (!isOracle F T N ·) (A x) 1 ∧ Leaves (·.2.2.length ≤ 1) (A x)) ∧
    forge F T N C test A = passes d
/-- Let all blocks pass. After a fixed change and a whole run on the message, two signatures at one point win under each
test, for each fixed function lie that the coordinator applies to the values it reports. -/
def TwinsWin : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ test lie d,
  forge F T N C test (fun y => after F T N d do
    let _ ← stopped F T N lie y.1.pk t I msg t.signers
    (fun p => (p.1.origin, p.1.msg, [p.1.sig, p.2])) <$> twins F T N y.1.pk msg) = passes d
/-- The record excuses some point on the message. -/
def excusing (msg : Bytes) (l : List Mark) : Goal (scheme F T N) PK :=
  fun pk g => (· ≠ []) <$> picked F T N l g.log ⟨pk, committee T N⟩ msg
/-- All builds form (x, 0) for v and (y, 0) for 1 - b, and the coordinator reports v' on each attempt. After each change, a
point is excused with positive chance if x holds v' and y holds a bit that accepts, and otherwise never. -/
def Picks : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  ∀ x y, Constant E x y → ∀ (v' : Fin P4) d,
  let chance := (course F T N C Opens).success C (excusing F T N msg) fun i => after F T N d
    ((fun _ => i.1.pk) <$> stopped F T N (fun _ => v') i.1.pk t I msg t.signers)
  if Graupel.Release.nearest P4 (coefficients x 0) = v' ∧ Graupel.Release.nearest P (coefficients y 0) = 0
  then 0 < passes d → 0 < chance else chance = 0
/-- Some candidate of the coordinator is a valid signature under a protected key, and as a list of one it does not win. -/
def validExcused (msg : Bytes) (l : List Mark) : Goal (scheme F T N) (ByAttempt Sig) := fun σ g =>
  (fun ok => ∃ a, ok a) <$> each 56 fun a => (σ a).elim (pure False) fun s => do
    let f : Forgery types := ⟨⟨g.log.pub.pk, committee T N⟩, msg, s⟩
    let ok ← (model F T N).valid g.log 4 f
    (ok ∧ ¬ ·) <$> pointGoal F T N l (f.origin, msg, [s]) g
/-- For some evaluator inside the premise and each hash and honest setting, some PRF gives this event a chance of 1 / 50,002
or more, for the honest coordinator after the change that moves nothing. -/
def HonestLoses : Prop := ∃ E : Evaluator, Correct E (2 ^ (-990 : ℝ)) ∧ E.Alike ∧
  ∀ hash T N C t I msg, #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty →
    (∀ a ∈ I, t.Has a) → ∃ prf, let F : Primitives E := ⟨hash, prf⟩
    1 / 50002 ≤ (course F T N C Opens).success C (validExcused F T N msg) fun y =>
      after F T N (nothing C y) (Live.firstRounds F T N y.1.pk t I msg >>= Live.lastRound F T N y.1.pk t)
def Claims : Prop := Same ∧ NoHash ∧ Contains ∧ PlainWins ∧ OffWins ∧ OnePoint ∧ Won ∧ TwinsWin ∧ Picks ∧ HonestLoses
end Graupel.Tamper.Strong.Control
