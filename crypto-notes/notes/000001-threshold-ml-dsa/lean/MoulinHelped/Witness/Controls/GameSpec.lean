import MoulinHelped.Witness.Controls.Spec
/-! # Controls in the game

Each control copies the steps with a flag. With all flags set the copy is the model. With one flag changed, some
setup, plan, payoff and adversary break the same proposition. -/
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
universe u
variable {G : Setup} {m : Type → Type u} [Monad m]

abbrev Member := ∀ {G : Setup}, Plan → Task G → Party G → PreCommit G (PrepResult G)
def engineC (lock fit pad : Bool) (P : Plan) (t : Task G) (i : Party G) : PreCommit G (PrepResult G) := do
  let a (n) := cell false n
  let (r, _) ← exchange { echo := t.parties, body := fun o =>
    { sum := o.padded t i 3 P.signs fun n => P.eval t i o (a n) ^ 2, toCoordinator := fieldF pad P t i o } }
  require ((∀ n < P.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts))
  let (out, seen, n) ← P.openings t i (P.program (fun n => (sqrtLow (r.sum n).1)⁻¹ • a n) (candidateOf t r)) (if · then P.firstKeptMask else P.signs)
    ((List.range P.signs).map fun n => (([(a n, a n)], 0), (r.sum n).1)) 4 fun o => if t.attempts = 0 then {} else P.audit t i o r
  checkF fit P t i seen n
  let _ ← if lock then (exchange { echo := t.parties, step := .commit } : PreCommit G _) else pure ({}, 0)
  pure ⟨out.revealed, fun i o x k => (P.eval t i o (out.shared x k), match x with
    | .tieMask => if t.attempts = 0 ∧ k < 1301 then (P.points t i o true k).2 else 0
    | .macKeys => let n := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
      if k < n.2 then (P.points t i o true (n.1 + k)).2 else 0
    | .tagTest => if t.attempts = 0 ∧ k < 112 then (P.points t i o true (2629 + k)).2 else 0
    | .nonce τ => if (out.revealed τ).isSome ∧ k < 2816 then (P.points t i o true (2816 * candidateOf t r τ + k)).2 else 0
    | _ => 0)⟩
def memberC (lock fit pad : Bool) : Member := fun P t i => do
  let _ ← exchange {}
  if t.slots ≠ 0 then Packed.engine t i else
  let _ ← exchange { body := fun o => { deal := fun b => P.entry t i o b } }
  if t.receivers = ∅ then engineC lock fit pad P t i else do
    let _ ← exchange { echo := t.parties ∪ t.receivers, step := .commit }
    pure ⟨fun _ => none, fun i o => fun
      | .keyMask => P.points t i o true | .part => if i ∈ t.parties then P.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩
abbrev own : Member := memberC true true true
def answerC (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G m) : (x : Move G) → World G → m (x.Reply × World G)
  | .online x, w => (·, w) <$> μ.online x
  | .look, w => pure ((w.tags, w.runs.length), w)
  | .start j t, w => do
    if t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ (← μ.takes t j) ∧
        (t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) then
      let a : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩
      World.settle { w with runs := w.runs ++ [a] } μ w.runs.length a (mem (ρ t) t j)
    else pure (.quiet, w)
  | .reply c r p, w => do
    let some a := w.runs[c]? | pure (.quiet, w)
    let n := a.transcript.past.length
    let some y := a.take w.tags (fun j => n = 2 ∧ w.KeysDiffer a j) r p | pure (.quiet, w)
    let y := if n = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) then .inl .quiet else y
    let .inr k := y | pure (y.getLeft?.getD .quiet, { w with runs := w.runs.set c { a with wait := none } })
    let d : Transcript G := ⟨a.transcript.task, r :: a.transcript.past⟩
    let w ← match d.sid with
      | some I => if (w.tables.lookup I).isSome then pure w else (fun T => { w with tables := (I, T) :: w.tables }) <$> μ.table w
      | none => pure w
    let b : PrepRun G := { a with transcript := d, wait := none }
    let v ← if n = 1 ∧ a.party ∈ d.task.rounders ∧ d.task.attempts ≠ 0 then μ.dither w b else pure a.own.2
    let named (j : Party G) := if j ∈ G.corrupt ∨ d.task matches .keygen _ ∨ j ∈ d.task.receivers ∨ a.party ∈ d.task.receivers then p.named j else none
    w.settle μ c { b with own := (⟨if n = 0 then named else a.own.1.named, d.task.receives n a.own.1.received p.received, ∅⟩, v) } k
  | .abort c, w => do
    let some a := w.runs[c]? | pure (.quiet, w)
    let w' := { w with runs := w.runs.set c { a with wait := none } }
    pure (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ (lock → ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) then
      .disclosed (w.own a).streams a.own.2 else .quiet, w')
variable {U : Above G}
def stepC (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U)) (x : Move G) (z : World G × U.σ) :
    PMF (x.Reply × World G × U.σ) :=
  ((answerC mem lock ρ μ x z.1).run z.2).map fun r => (r.1.1, r.1.2, r.2)
def worthC {α : Type} (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U)) (pay : Pay U α)
    (A : Prog (Move G) Move.Reply α) (s : U.σ) : ℝ≥0∞ :=
  Hop.val (stepC mem lock ρ μ) (fun a z => pay a z.2) A (.empty, s)
def AlwaysC (ok : Setup → Prop) (mem : Member) (lock : Bool)
    (p : ∀ (G : Setup), (Task G → Plan) → ∀ U : Above G, (Mode G (Laws U) → ℝ≥0∞) → Prop) : Prop :=
  ∀ G α ρ U (pay : Pay U α) A s, ok G → Fitting ρ → U.Ok pay → p G ρ U fun μ => worthC mem lock ρ μ pay A s
def OpensC (ok : Setup → Prop) (mem : Member) (lock : Bool) : Prop := AlwaysC ok mem lock fun G ρ U W =>
  W (mode' ρ U false (·.redraw ρ) 0) ≤ W (mode' ρ U true (·.redraw ρ) G.maxRuns) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ))
def StopsC (ok : Setup → Prop) (mem : Member) (lock : Bool) : Prop := AlwaysC ok mem lock fun G ρ U W => ∀ aim,
  W (mode' ρ U false aim 0) ≤ W (mode' ρ U true aim 0) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ))
def okC (more : Bool) (G : Setup) : Prop := if more then Plus G else G.Ok

def Same : Prop := (∀ (G : Setup) (P : Plan) (t : Task G) (i : Party G), own P t i = P.party t i) ∧
  (∀ (G : Setup) (ρ : Task G → Plan) (m : Type → Type) [Monad m] (μ : Mode G m), answerC own true ρ μ = answer ρ μ) ∧
  okC false = Setup.Ok

def ShowAfterLock : Prop := OpensC Setup.Ok own true ∧ ¬ OpensC Setup.Ok own false
def NoLock : Prop := OpensC Setup.Ok own true ∧ ¬ OpensC Setup.Ok (memberC false true true) true
def NoFit : Prop := StopsC Setup.Ok own true ∧ ¬ StopsC Setup.Ok (memberC true false true) true
def TooManyGame : Prop := OpensC (okC false) own true ∧ ¬ OpensC (okC true) own true
def Controls : Prop := Same ∧ ShowAfterLock ∧ NoLock ∧ NoFit ∧ TooManyGame
end MoulinHelped.Ablation.Game
