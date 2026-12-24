import Graupel.Statement.Strong.Release.Points
import Graupel.Witness.OneMore.Spec
import Graupel.Witness.Strong.Release.Spec
/-! # Graupel: the record at a true release decides attempt by attempt

The statements test what the strong and one-more games at a true release add to the earlier games, which is that an
attempt that is not released excuses nothing, also beside a released one. MarkExact and OwnPick hold for each evaluator.
AtZero, AtZeroHash, AtPosition and Mixed ask for fixed ciphertexts. By reading, those that pass all blocks, as Mixed
asks, lie outside the premise Correct at a small ε. AtZeroHash and AtPosition have content only with a valid signature at a
picked hash, and no claim shows one for these builds. MixedValues holds for each evaluator that passes all blocks, the
correct ones among them. No claim bounds from below the chance that a run has a released attempt and another answered
one, so none shows a run of that kind. Under the premise, BitAlone in Witness/Release with OneIsPlain tests the bit alone
for one signature, and no claim does so beside a released attempt. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Release
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- A last step adds a mark exactly for each live attempt with a reported value on which Opens holds, and the mark holds
the hash that this attempt picked. -/
def MarkExact : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (g : Config (scheme F T N)) i run v' y ns m,
  m ∈ Marks.marked F T N g (entries F T N g (.step i run (.inr (.values v'))) (some (.responseShares y, ns))) ↔
    ∃ t rid view live a k l, State.run (g.state i) run = .told t rid view live ∧ live a = some k ∧ v' a = some l ∧
      Release.Opens g.state t.signers (State.secrets (g.state i)) a k l ∧
      m = ((i, run, padInputs F (State.secrets (g.state i)) (F.hash (.values view v')) a k l), some k.2.1)
/-- The hashes at the points that step W2 gives on the message msg for the requests, openers and attempts with P, computed
again from the log for each party. -/
def hashes (w : Log (scheme F T N)) (msg : Bytes) (P : Request types → (Attempt → ByParty Opener) → Attempt → Prop) :
    Prog Oracle Oracle.Ans (List Bytes) := do
  (← (Marks.points F T N w msg fun _ => P).via (primitives F fun _ => 0)).mapM fun y => take 48 <$> call (Oracle.H y)
/-- For each attempt x that the adversary names, the hashes in the record are those that step W2 gives for this attempt on
the openers on which it is released. -/
def OwnPick : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C A, Marks.success F T N
  (fun l (a : Threshold.Holding types × Bytes × Digest × Attempt) g => do
    let c ← hashes F T N g.log a.2.1 fun r o i => r.share = a.1 ∧ r.msg = a.2.1 ∧ Marks.ReleasedOn F T N l g.log r o i ∧
      i = a.2.2.2 ∧ ∃ I, r.aux = .inr (a.2.2.1, I)
    pure (∀ y, y ∈ c ↔ ∃ s, (a.2.2, s) ∈ Marks.releases F T N l g.log a.1 a.2.1 ∧ List.ofFn s = y)) C A = 1
/-- The answered attempts on which the coordinator reported the value 0. -/
def answeredAtZero (w : Log (scheme F T N)) (h : Threshold.Holding types) (msg : Bytes) : ℕ :=
  Set.ncard {x : Digest × Attempt | ∃ y r I, r.share = h ∧ r.msg = msg ∧ r.aux = .inr (x.1, I) ∧ (∃ v ∈ y.2.2 x.2, v.val = 0) ∧
    (model F T N).Enough w h (Finished F T N w y · r) ∧ ∀ c ∈ r.signers, (model F T N).Honest w h c → Finished F T N w y c r}
/-- If all ciphertexts hold 0, an attempt with another reported value does not count, for each adversary. -/
def AtZero : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : ManyAdversary F T N), Constant E 0 0 →
  (model F T N).adv (.random Oracle.dist) C ((model F T N).oneMore (answeredAtZero F T N)) A ≤ Marks.forgeMore F T N C A
/-- Then also a valid signature meets the first goal unless step W2 gives its hash, on this message, for an answered attempt
of any request with the reported value 0. So the hash of an attempt with a false value is not excused. -/
def AtZeroHash : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N), Constant E 0 0 →
  Marks.success F T N (fun _ f g => do
    let ok ← (model F T N).valid g.log 4 f
    let c ← hashes F T N g.log f.msg fun r o a => ∃ view, ∃ v' : ByAttempt (Fin P4), (∃ v ∈ v' a, v.val = 0) ∧
      ∀ j ∈ r.signers, (model F T N).Honest g.log r.share j → Finished F T N g.log (view, o, v') j r
    pure (ok ∧ f.sig.ct ∉ c)) C A ≤ Marks.success F T N (Marks.unmarked F T N) C A
/-- The builds accept at the position k₀ of a block alone. -/
def AcceptsAt (E : Evaluator) (k₀ : Fin 7) : Prop := ∃ y : Fin 7 → RQ, (∀ i table b k g, E.rejectAt i table b k g = (y k, 0)) ∧
  ∀ k, k ≠ k₀ → nearest P (coefficients (y k) 0) ≠ 0
/-- Then a valid signature meets the first goal unless step W2 gives its hash, on this message, for an attempt of any
request at that position. So the hash of a rejected attempt is not excused. -/
def AtPosition : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N) k₀, 0 < T → AcceptsAt E k₀ →
  Marks.success F T N (fun _ f g => do
    let ok ← (model F T N).valid g.log 4 f
    let c ← hashes F T N g.log f.msg fun _ _ a => a.position = k₀
    pure (ok ∧ f.sig.ct ∉ c)) C A ≤ Marks.success F T N (Marks.unmarked F T N) C A
/-- And 9 signatures win after a whole run on up to 56 attempts, for each fixed function lie that the coordinator applies to
the values it reports. -/
def Mixed : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  ∀ k₀, AcceptsAt E k₀ → ∀ lie, Marks.forgeMore F T N C (fun i => do
    let _ ← stopped F T N lie i.1.pk t I msg t.signers
    (fun a => (a.1, a.2.1, a.2.2.take 9)) <$> spread F T N i.1.pk msg) = 1
/-- If all blocks pass, there is a value such that two signatures nearly always win after the coordinator reports the true
value on the attempt a₀ and that value on all others. -/
def MixedValues : Prop := Honestly fun E F T N C t I msg => (∀ b, E.passes b) → ∀ a₀, ∃ v' : Fin P4, 1 - 56 / P4 ≤
  Marks.forgeMore F T N C fun i => do
    let r ← Live.firstRounds F T N i.1.pk t I msg
    let _ ← round F T N 1 (.inr (.values fun a => if a = a₀ then r.values a else (r.values a).map fun _ => v')) t.signers.toList
    (fun a => (a.1, a.2.1, a.2.2.take 2)) <$> spread F T N i.1.pk msg
/-- The premise of AtPosition and Mixed can be met at each position, by builds that pass all blocks, accept there, hold the
value 0 and form the same products. -/
def MetPosition : Prop := ∀ k₀, ∃ E : Evaluator, (∀ table streams, E.passes (E.eval table streams)) ∧ AcceptsAt E k₀ ∧
  (∀ i table b g, E.rejectAt i table b k₀ g = (0, 0)) ∧ (∀ i table b k c, E.valueAt i table b k c = (0, 0)) ∧
  ∀ i j, E.switch i = E.switch j
/-- The premise of AtZero and AtZeroHash can be met by builds that pass all blocks. -/
def MetZero : Prop := ∃ E : Evaluator, Constant E 0 0 ∧ ∀ table streams, E.passes (E.eval table streams)
/-- ExcusesPick has content on one attempt. For some evaluator inside the premise, which is no program, and each hash and
honest setting, some PRF brings its bound to 1 - 1 / 50,001. The PRF is chosen by averaging and is not secure. -/
def ExcusesPickOften : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ (∀ b, E.passes b) ∧
  ∀ hash T N C t a msg, #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → t.Has a →
    ∃ prf, let F : Primitives E := ⟨hash, prf⟩
    ∀ B : PK → ByAttempt Pick → Prog Oracle Oracle.Ans Sig, Marks.success F T N
      (fun l r g => (· ∧ ∀ a, ∀ c ∈ r.1 a, r.2.sig.ct = List.ofFn c.1) <$> Marks.unmarked F T N l r.2 g) C
      (fun y => do
        let c ← stopped F T N id y.1.pk t {a} msg t.signers
        (fun σ => (c, (⟨⟨y.1.pk, committee T N⟩, msg, σ⟩ : Forgery types))) <$> asks F T N (B y.1.pk c)) ≤ 1 - 1 / 50001
end Graupel.Control
