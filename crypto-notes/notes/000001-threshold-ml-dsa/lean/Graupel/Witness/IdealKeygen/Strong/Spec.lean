import Graupel.Statement.IdealKeygen.Strong.Random
import Graupel.Witness.IdealKeygen.Spec
import Graupel.Witness.Tamper.Strong.Spec
/-! # Graupel after the ideal key generation: controls for the strong form by points

The premise is that of IdealKeygen.Claim, so the witnesses of IdealKeygen.Spec serve here. The first four claims hold for
each adversary. OffWins and OnePoint bound the excuse for a given record, and no control tests that the record marks the
released attempts alone and no other attempt of their request. The others run a forger with unbounded time after a fixed
choice and a fixed change, and Often in IdealKeygen.Spec gives such a pair that passes. Picks uses evaluators with fixed
ciphertexts, which lie outside the premise. The two signatures of TwinsWin lie at w₁ = 0, so they win by their point alone
unless a released attempt picked it. Randomly ties the run with random functions to its game for one forgery and to the
real game, and its forger sends the parties no message, so no control shows a step or a release there. No control touches the
run that counts by answered attempts. No claim shows a release under
the premise, a signature from an honest run, a run in which one signature wins beside a release, or two valid signatures at
the point of a released attempt. -/
noncomputable section
namespace Graupel.IdealKeygen.Strong.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (breaker twins stopped Honestly Constant)
open Graupel.IdealKeygen.Control (after passes)
open Graupel.Tamper.Release (Opens)
open Graupel.Tamper.Strong.Control (excusing manyPoints offPick)

/-- With the goal of plain forgery, the run is the game of IdealKeygen.Game. -/
def Same : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C test (A : Adversary F T N),
  (course F T N C test).success C (fun l => Graupel.Release.goal F T N (l.map (·.1))) A = IdealKeygen.forge F T N C test A
/-- Under each test, a plain forgery wins as a list of one. -/
def PlainWins : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C test (A : Adversary F T N),
  IdealKeygen.forge F T N C test A ≤ forge F T N C test fun y => (fun f => (f.origin, f.msg, [f.sig])) <$> A y
/-- Under each test, a valid signature at a point that the record does not excuse wins as a list of one. -/
def OffWins : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C test (A : Adversary F T N),
  (course F T N C test).success C (offPick F T N) A ≤ forge F T N C test fun y => (fun f => (f.origin, f.msg, [f.sig])) <$> A y
/-- Under each test, a released attempt of a request excuses one point at most. -/
def OnePoint : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C test A, (course F T N C test).success C (manyPoints F T N) A = 0
/-- The forger wins exactly if the keys pass the test, with four calls of the hash and two messages. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) test c d msg, #C < T →
  let A : Lister F T N := fun y => after F T N c d ((fun f => (f.origin, f.msg, [f.sig])) <$> breaker F T N y.1.pk msg)
  (∀ x, Law.Calls (isOracle F T N) (A x) 4 ∧ Law.Calls (!isOracle F T N ·) (A x) 2 ∧ Leaves (·.2.2.length ≤ 1) (A x)) ∧
    forge F T N C test A = passes c d
/-- Let all blocks pass. After a whole run on the message, two signatures at one point win under each test. -/
def TwinsWin : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ test lie c d,
  forge F T N C test (fun y => after F T N c d do
    let _ ← stopped F T N lie y.1.pk t I msg t.signers
    (fun p => (p.1.origin, p.1.msg, [p.1.sig, p.2])) <$> twins F T N y.1.pk msg) = passes c d
/-- With fixed ciphertexts, a point is excused with positive chance if they hold the reported value and a bit that accepts,
and otherwise never. -/
def Picks : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  ∀ x y, Constant E x y → ∀ (v' : Fin P4) c d,
  let chance := (course F T N C Opens).success C (excusing F T N msg) fun i => after F T N c d
    ((fun _ => i.1.pk) <$> stopped F T N (fun _ => v') i.1.pk t I msg t.signers)
  if Graupel.Release.nearest P4 (coefficients x 0) = v' ∧ Graupel.Release.nearest P (coefficients y 0) = 0
  then 0 < passes c d → 0 < chance else chance = 0
/-- With the goal of plain forgery, the run with random functions is the game of IdealKeygen.Random, and the real game lies
below it up to the advantage against the PRF. OffWins holds on it, and the forger of Won wins it exactly if the keys pass. -/
def Randomly : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party), let G := randomly F T N C
  (∀ A : Adversary F T N, let p := G.success C (fun l => Graupel.Release.goal F T N (l.map (·.1))) A
    (p = (prf F false).chance fun _ => (IdealKeygen.toPrf F T N C).run A ()) ∧
    IdealKeygen.forge F T N C Opens A ≤ p + advantage (prf F) ((IdealKeygen.toPrf F T N C).run A ()) ∧
    G.success C (offPick F T N) A ≤ G.success C (Graupel.Release.Marks.pointGoal F T N) fun y =>
      (fun f => (f.origin, f.msg, [f.sig])) <$> A y) ∧
  ∀ c d msg, #C < T → G.success C (Graupel.Release.Marks.pointGoal F T N)
    (fun y => after F T N c d ((fun f => (f.origin, f.msg, [f.sig])) <$> breaker F T N y.1.pk msg)) = passes c d
def Claims : Prop := Same ∧ PlainWins ∧ OffWins ∧ OnePoint ∧ Won ∧ TwinsWin ∧ Picks ∧ Randomly
end Graupel.IdealKeygen.Strong.Control
