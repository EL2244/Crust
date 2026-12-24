import Graupel.Statement.Release.Clear
import Graupel.Witness.Release.Spec
/-! # Graupel: controls on the accept bit alone and on the value alone, under the premise

The rule of Release.Game notes an attempt on two tests, one on the reported value and one on the bit. Each variant below
keeps one test and cuts the other. On a run with true reports in which each live attempt is rejected, the forger's signature
counts under the rule and does not count without the test on the bit. After the false reports v ± 1, which keep the range,
it counts under the rule, and without the test on the value it often does not count.

The forger has unbounded time, as in Spec. The claims are for evaluators that pass all blocks, and the one shown is no
program. The figures 0.18 and 0.19 are for at most four signers, whose noise on v stays inside the margin of decoding under
each PRF. They rest on the bound 0.035 on the share of good challenges, and on 0.453 and 0.57 for the chance to accept. No
claim bounds the chance that several live attempts are all rejected. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold Graupel.Release
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- A test on an attempt, of the form of Opens. -/
abbrev Test (E : Evaluator) := (Party → State E) → Finset Party → Secrets → Attempt → Kept E × Pick → Fin P4 → Prop
/-- The two halves of Opens. -/
def onValue : Test E := fun state S p a k v' => plaintext state S P4 (E.valueAt p.id p.table k.1.block a.position k.2.2) = v'
def onBit : Test E := fun state S p a k v' => plaintext state S P (E.rejectAt p.id p.table k.1.block a.position (rangeOf v')) = 0
/-- The entries of Release.Game, with another test in place of Opens. -/
def entriesBy (test : Test E) (g : Config (scheme F T N)) : (x : Move (scheme F T N)) → x.Reply → List Entry
  | .step i run (.inr (.values v')), some (.responseShares _, _) =>
    let s : State E := g.state i
    match s.run run with
    | .told t _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if test g.state t.signers s.secrets a k l then some (i, run, padInputs F s.secrets (F.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
/-- The game's answer to a move, with these entries. -/
def answerBy (test : Test E) (x : Move (scheme F T N)) (g : Config (scheme F T N) × List Entry) :
    Prog Oracle Oracle.Ans (x.Reply × Config (scheme F T N) × List Entry) :=
  (fun r => (r.1, r.2, entriesBy F T N test g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1
/-- An event after step W2, on the keys, the coordinator's record and the states. -/
abbrev After (E : Evaluator) := Keys → Live.Record → (Party → State E) → Prop
variable (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes)
/-- An honest run with the reports lie v, and then the forger's signature. The chance that the event holds after step W2
and that the signature counts under the test. -/
def counted (test : Test E) (lie : Fin P4 → Fin P4) (event : After E) : ℝ := (Env.random Oracle.dist).Pr do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let r ← (Live.firstRounds F T N κ.table.pk t I msg).serve (answerBy F T N test)
    (⟨⟨κ.table, C.toList.map .corrupt⟩, fun i => ⟨dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩, ()⟩, [])
  let z ← (round F T N 1 (.inr (.values fun a => (r.1.values a).map lie)) t.signers.toList >>= fun _ =>
    breaker F T N κ.table.pk msg).serve (answerBy F T N test) r.2
  (· ∧ event κ r.1 r.2.1.state) <$> Release.goal F T N z.2.2 z.1 z.2.1
/-- Some attempt is live, and on each live attempt the coordinator's value is the true one and the bit rejects, on some
streams that give the block. -/
def Rejected : After E := fun κ r state => (∃ a, (r.values a).isSome) ∧ ∀ j ∈ t.signers, ∃ view live,
  (state j).run 1 = .told t r.rid view live ∧ ∀ a, ∀ k ∈ live a, ∃ α, k.1.block = E.eval κ.table α ∧
    let x := rejectionTest (generate (seedOf κ.sk) α) a.position k.2.2 κ.s κ.Γ; r.values a = some x.1 ∧ ¬ x.2 (rangeOf x.1)
/-- The chance of this event. -/
def rejected : ℝ := (Env.random Oracle.dist).Pr do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let (r, g) ← (Live.firstRounds F T N κ.table.pk t I msg).serve (model F T N).answer
    ⟨⟨κ.table, C.toList.map .corrupt⟩, fun i => ⟨dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩, ()⟩
  pure (Rejected t κ r g.state)
/-- Another value with the same higher digits in base P, and so with the same range. -/
def nearby (v : Fin P4) : Fin P4 := if v.val % P = 0 then v + 1 else v - 1

/-- With the test Opens and no event, counted is the chance of a forgery in the game. -/
def SameGame : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C t I msg lie,
  counted F T N C t I msg Release.Opens lie (fun _ _ _ => True) = Release.forge F T N C fun i => do
    let _ ← stopped F T N lie i.1.pk t I msg t.signers; breaker F T N i.1.pk msg
/-- On the event, the signature counts under the rule and does not count without the test on the bit, unless the evaluator
is wrong for the key or the dealer's errors are long. -/
def BitCounts : Prop := Honestly fun E F T N C t I msg => ∀ ε, N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike → (∀ b, E.passes b) →
  rejected F T N C t I msg - (ε + 2 ^ (-193 : ℝ)) ≤ counted F T N C t I msg Release.Opens id (Rejected t) ∧
    counted F T N C t I msg onValue id (Rejected t) ≤ ε + 2 ^ (-193 : ℝ)
/-- For one attempt, the event has chance 0.18 or more under each hash and PRF. ExcusesOften has an evaluator that meets
the premises. -/
def BitOften : Prop := Honestly fun E F T N C t I msg => ∀ ε, #I = 1 → #t.signers ≤ 4 → N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike →
  (∀ b, E.passes b) → 0.18 - (ε + 2 ^ (-193 : ℝ)) ≤ rejected F T N C t I msg
/-- The report nearby v is false and has the range of v. -/
def Nearby : Prop := ∀ v, nearby v ≠ v ∧ rangeOf (nearby v) = rangeOf v
/-- After these reports the signature counts under the rule, and without the test on the value it fails to count with chance
0.19 or more. After true reports it fails so under the rule, so the rule does note attempts. All hold under each hash and PRF. -/
def ValueCounts : Prop := Honestly fun E F T N C t I msg => ∀ ε, #t.signers ≤ 4 → N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike →
  (∀ b, E.passes b) → let δ := ε + 2 ^ (-193 : ℝ)
  1 - δ ≤ counted F T N C t I msg Release.Opens nearby (fun _ _ _ => True) ∧
    counted F T N C t I msg onBit nearby (fun _ _ _ => True) ≤ 1 - (0.19 - δ) ∧
    counted F T N C t I msg Release.Opens id (fun _ _ _ => True) ≤ 1 - (0.19 - δ)
/-- At the last message the signature fails to count at least as often as the event holds, whatever the coordinator reports.
With BitOften, the false value of FalseValue is answered with chance 0.18 or more in a run with one attempt. -/
def Answered : Prop := Honestly fun E F T N C t I msg => (∀ b, E.passes b) → ∀ lie, forge F T N .answered C (fun i => do
  let _ ← stopped F T N lie i.1.pk t I msg t.signers; breaker F T N i.1.pk msg) ≤ 1 - rejected F T N C t I msg
def BitAlone : Prop := SameGame ∧ BitCounts ∧ BitOften ∧ Nearby ∧ ValueCounts ∧ Answered
end Graupel.Control
