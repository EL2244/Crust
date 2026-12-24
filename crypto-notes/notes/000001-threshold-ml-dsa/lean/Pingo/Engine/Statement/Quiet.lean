import Pingo.Engine.Statement.Game

/-! # Pingo's engine: after a first pass

The last sentence of Theorem C. In the ideal world, apart from a collision of digests, all signers that pass on a name hold one
output, and no honest signer sends a message of the engine on a name after a first pass on it. A *watcher* stands between the
environment and the world. It hands each call on, and it learns from a call for bits, which changes nothing, whether a signer
has passed on a name. -/
noncomputable section
namespace Pingo.Engine
open Common Finset Function Classical

namespace Setting
variable {G : Setting}

variable (G) in
/-- The name of each run that has started, an output for each name, and whether a fault was seen. -/
structure Watch where
  name : G.Party → G.Nonce → Option G.Dg
  output : G.Dg → Option G.Output
  fault : Prop

/-- Whether an honest signer has passed on the name. -/
def hasPassed (pid : G.Dg) : Prog G.Call (Call.Ans G) Prop := (·.isSome) <$> call (Call.bits ∅ pid)

/-- The watcher. It notes a fault if a run starts or sends on a name after a pass on it, or if two outputs on a name differ. -/
def watcher : (c : G.Call) → G.Watch → Prog G.Call (Call.Ans G) (Call.Ans G c × G.Watch)
  | .start i ν x, w => do
    let a ← call (Call.start i ν x)
    match a with
    | none => pure (none, w)
    | some (pid, o) => do
      let p ← hasPassed pid
      pure (some (pid, o), { w with
        name := fun i' ν' => if i' = i ∧ ν' = ν then some pid else w.name i' ν', fault := w.fault ∨ p })
  | .reply i ν e, w => do
    let o ← call (Call.reply i ν e)
    match w.name i ν with
    | none => pure (o, w)
    | some pid => do
      let p ← hasPassed pid
      pure (o, { w with fault := w.fault ∨ (p ∧ o ≠ .stop) })
  | .result i ν, w => do
    let o ← call (Call.result i ν)
    match o, w.name i ν with
    | some y, some pid =>
      pure (o, { w with output := update w.output pid (some y), fault := w.fault ∨ ∃ y', w.output pid = some y' ∧ y' ≠ y })
    | _, _ => pure (o, w)
  | c, w => (·, w) <$> call c

/-- The run of the environment under the watcher, which returns whether a fault was seen. -/
def watched {α : Type} (A : Prog G.Call (Call.Ans G) α) : Prog G.Call (Call.Ans G) Prop :=
  (·.2.fault) <$> A.serve watcher ⟨fun _ _ => none, fun _ => none, False⟩

end Setting

/-- **After a first pass.** Under `Setting.Ok` and `Circuit.Good`, in the ideal world the watcher sees a fault with chance at most `Q² / |Dg|`, for every environment with
`Q` counted calls. -/
def Quiet : Prop := ∀ G : Setting, G.Ok → G.circ.Good → ∀ (α : Type) (A : Prog G.Call (Setting.Call.Ans G) α) (Q : ℕ),
  A.Calls Setting.Call.hashes Q → (G.ideal G.circ.law).Pr (Setting.watched A) ≤ Q ^ 2 / Fintype.card G.Dg

end Pingo.Engine
