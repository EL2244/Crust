import Graupel.Statement.Strong.Release.List
import Graupel.Statement.Strong.Release.Points
import Graupel.Witness.Release.Spec
import Graupel.Witness.Strong.Spec
/-! # Graupel: controls for the games on lists at a true release, by points and by hashes

The first seven claims hold for each adversary and each evaluator. By PlainWins and OffHashOffPoint, and by ListForms with
OneIsPlain, each win with one signature carries over to both games, FalseValue and ApartInside among them. Each win of
the one-more game carries over to the game by hashes. No claim carries it to the game by points, since by reading two
batches with one name count once and can pick two points. A win with two signatures of one hash carries over if they have
one point (ListWins), as in TwinsWin. The two signatures of TwinsWin lie at w₁ = 0, so they win by their point alone unless
a released attempt picked it. No claim shows two valid signatures at the point of a released attempt, which is the one
place where the case of two signatures decides. By reading, OnePoint excludes a rule that excuses all 16 ranked points of
an attempt. No claim tests which honest signer's pick is excused.

The last three claims test the excuse under the premise Correct. HonestLoses is the direct test. Its event asks for a
valid signature, so it has chance 0 in a game that excuses nothing. The claim has content where luck exceeds
ε + 2 ^ (-193), and HonestLosesOften gives such a case. ExcusesPoint covers each program on the log. By reading, it tells
the game from one with no excuse only if a valid signature lies at the pick of an unlucky run as well, or luck is over half
the chance of a pick. No claim here shows either case. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Release
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The adversary's signature, listed k times. -/
def copies (k : ℕ) (A : Adversary F T N) : ManyAdversary F T N :=
  fun y => (fun f => (f.origin, f.msg, List.replicate k f.sig)) <$> A y
/-- A plain forgery at a true release wins the game by points as a list of one. -/
def PlainWins : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  Release.forge F T N C A ≤ Marks.forgePoints F T N C (copies F T N 1 A)
/-- A valid signature whose hash is not excused lies at a point that no released attempt picked. -/
def OffHashOffPoint : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  Marks.success F T N (Marks.unmarked F T N) C A ≤ Marks.forgePoints F T N C (copies F T N 1 A)
/-- With one signature, the game by hashes is the first goal of the strong game. It holds the one-more game, so its
bounds give those of that game. -/
def ListForms : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C,
  (∀ A, Marks.forgeList F T N C (copies F T N 1 A) = Marks.success F T N (Marks.unmarked F T N) C A) ∧
  ∀ A, Marks.forgeMore F T N C A ≤ Marks.forgeList F T N C A
/-- Distinct valid signatures under a protected key, one with a hash that is not excused or two at one point. -/
def offOrTwin (l : List Marks.Mark) : Goal (scheme F T N) Many := fun (h, msg, L) g => do
  let ok ← L.mapM ((scheme F T N).verify g.log.pub h.key msg)
  let z ← L.mapM fun s => (fun r => r.1 ++ w1Encode r.2.1) <$> recompute (fun y => call (Oracle.H y)) h.key msg s
  pure ((∀ v ∈ ok, v) ∧ L.Nodup ∧ (model F T N).Protects g.log true h ∧
    ((∃ s ∈ L, ¬ Marks.Excused F T N l g.log h msg s.ct) ∨ ¬ z.Nodup))
/-- Such a list wins both games, at whichever place the winning signatures stand. -/
def ListWins : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : ManyAdversary F T N),
  let p := Marks.success F T N (offOrTwin F T N) C A
  p ≤ Marks.forgePoints F T N C A ∧ p ≤ Marks.forgeList F T N C A
/-- The empty list loses both games. One signature given twice loses the game by hashes, and by points it wins as often as
given once. -/
def TwiceLoses : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  Marks.forgePoints F T N C (copies F T N 0 A) = 0 ∧
  Marks.forgePoints F T N C (copies F T N 2 A) = Marks.forgePoints F T N C (copies F T N 1 A) ∧
  ∀ k ∈ [0, 2], Marks.forgeList F T N C (copies F T N k A) = 0
/-- Further signatures in front of the list, fixed before the key and valid or not, spoil no win by points. A list with no
valid signature does not win. -/
def Beside : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : ManyAdversary F T N),
  (∀ L, Marks.forgePoints F T N C A ≤ Marks.forgePoints F T N C fun y => (fun a => (a.1, a.2.1, L ++ a.2.2)) <$> A y) ∧
  Marks.forgePoints F T N C A ≤ Marks.success F T N
    (fun _ a g => (fun ok => ∃ v ∈ ok, v) <$> a.2.2.mapM ((scheme F T N).verify g.log.pub a.1.key a.2.1)) C A
/-- For the key and the message that A names, each released attempt of a request excuses one point at most. -/
def OnePoint : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C A, Marks.success F T N
  (fun l (x : Threshold.Holding types × Bytes) g => (fun p => ∃ f : Request types → Attempt → Bytes, ∀ y ∈ p, ∃ r o a,
    r.share = x.1 ∧ r.msg = x.2 ∧ Marks.ReleasedOn F T N l g.log r o a ∧ y = f r a) <$> Marks.picked F T N l g.log x.1 x.2) C A = 1
/-- If all blocks pass, two signatures at one point win both games after a whole run, for each fixed function lie that the
coordinator applies to the values it reports. -/
def TwinsWin : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) → ∀ lie,
  let A : ManyAdversary F T N := fun y => do
    let _ ← stopped F T N lie y.1.pk t I msg t.signers
    (fun p => (p.1.origin, p.1.msg, [p.1.sig, p.2])) <$> twins F T N y.1.pk msg
  Marks.forgePoints F T N C A = 1 ∧ Marks.forgeList F T N C A = 1

/-- Let all blocks pass and the builds be alike. After a lucky run with true reports, one signature at the point that the
attempts picked does not win, however B computes it from the log, unless the evaluator is wrong for the key or the
dealer's errors are long. The event asks all points that step W2 picks, for any attempt, to be that point, which is no
limit for a run on one attempt. -/
def ExcusesPoint : Prop := Honestly fun E F T N C t I msg => ∀ ε, N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike → (∀ b, E.passes b) →
  ∀ B : Log (scheme F T N) → Prog Oracle Oracle.Ans Sig, Marks.success F T N
    (fun l (pk : PK) g => do
      let σ ← B g.log
      let win ← Marks.pointGoal F T N l (⟨pk, committee T N⟩, msg, [σ]) g
      let r ← recompute (fun y => call (Oracle.H y)) pk msg σ
      let p ← (Marks.points F T N g.log msg fun _ _ _ a => a ∈ I).via (primitives F fun _ => 0)
      pure (win ∧ ∀ y ∈ p, y = r.1 ++ w1Encode r.2.1)) C
    (fun y => (fun _ => y.1.pk) <$> stopped F T N id y.1.pk t I msg t.signers) ≤
    1 - (Live.luck F T N C t I msg - (ε + 2 ^ (-193 : ℝ)))
/-- Some candidate of the coordinator is a valid signature under a protected key. As a list of one it wins neither by
points nor by hashes, and given twice it does not win the strong game. -/
def validExcused (msg : Bytes) (l : List Marks.Mark) : Goal (scheme F T N) (ByAttempt Sig) := fun σ g =>
  (fun ok => ∃ a, ok a) <$> each 56 fun a => (σ a).elim (pure False) fun s => do
    let f : Forgery types := ⟨⟨g.log.pub.pk, committee T N⟩, msg, s⟩
    let ok ← (model F T N).valid g.log 4 f
    let byPoint ← Marks.pointGoal F T N l (f.origin, msg, [s]) g
    let byHash ← Marks.listGoal F T N l (f.origin, msg, [s]) g
    let strong ← Marks.strongGoal F T N l (f, s) g
    pure (ok ∧ ¬ byPoint ∧ ¬ byHash ∧ ¬ strong)
/-- The chance of this event for the honest coordinator of Liveness. -/
def honestExcused (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes) : ℝ :=
  Marks.success F T N (validExcused F T N msg) C fun y =>
    Live.firstRounds F T N y.1.pk t I msg >>= Live.lastRound F T N y.1.pk t
/-- Let the builds be alike. A lucky honest run ends with such a signature, unless the evaluator is wrong for the key or
the dealer's errors are long. -/
def HonestLoses : Prop := Honestly fun E F T N C t I msg => ∀ ε, N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike →
  Live.luck F T N C t I msg - (ε + 2 ^ (-193 : ℝ)) ≤ honestExcused F T N C t I msg
/-- For some evaluator inside the premise, which is no program, and each hash and honest setting, some PRF gives the
event a chance of 1 / 50,001 or more. The PRF is chosen by averaging and is not secure. -/
def HonestLosesOften : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧
  ∀ hash T N C t I msg, #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty →
    (∀ a ∈ I, t.Has a) → ∃ prf, 1 / 50001 ≤ honestExcused (E := E) ⟨hash, prf⟩ T N C t I msg
end Graupel.Control
