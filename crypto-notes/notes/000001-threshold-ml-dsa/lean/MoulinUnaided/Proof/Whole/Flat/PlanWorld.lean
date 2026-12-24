import Moulin.Proof.Majority.Roster.FlatPlanBase
import Moulin.Proof.Majority.Roster.FlatPlanWorld
import MoulinUnaided.Statement.EngineShared
import MoulinUnaided.Whole.Commit.IdealToss
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Sides
open Classical Finset Function
open _root_.Common (ofCoins fixed)
open MoulinUnaided.Whole.Marking (Couples)
open Moulin.Engine.Maj.Sides (renum Aim Renames mid)
variable {G : Setup} {F : Face G} {α β : Type}

def retask (a : Run G) (t : Moulin.Engine.Task G) : Run G := { a with dg := (t, a.dg.2) }
def Inert (a : Run G) : Prop := a.dg.2 = [] ∧ ¬ a.Leads
structure Part (f : Moulin.Engine.Task G → Option (Moulin.Engine.Task G)) (w w' : World G) : Prop where
  runs : List.Forall₂ (fun a a' => (f a.dg.1).elim (Inert a') fun t => a' = retask a t) w.runs w'.runs
  tags : w'.tags = w.tags.filterMap fun τ => (f τ.dg.1).map fun t => { τ with dg := (t, τ.dg.2) }
  passed : ∀ c, c ∈ w'.passed ↔ c ∈ w.passed ∧ ∃ a ∈ w.runs[c]?, (f a.dg.1).isSome
structure Rel (aim : Aim G) (w : World G) (t : Bool → World G) : Prop where
  runs : ∀ a ∈ w.runs, (aim a.dg.1).isSome
  tags : ∀ τ ∈ w.tags, (aim τ.dg.1).isSome
  kept : ∀ a ∈ w.runs, a.kept.isSome → a.dg.2 ≠ []
  passed : ∀ c ∈ w.passed, c < w.runs.length
  part : ∀ s, Part (aim.on s) w (t s)
def heads (w : World G) : List (Party G × Moulin.Engine.Task G) := w.runs.map fun a => (a.party, a.dg.1)
def pass (w : World G) (c : ℕ) : World G := { w with passed := c :: w.passed }
def act (ρ : Rules G) (S : Crs G) (x : Move F) (w : World G) : Mid F (x.Reply × World G) := answer ρ (fun _ => S) (real ρ) x w

def Each (p : ∀ {G : Setup} (_ : Face G), Rules G → Aim G → World G → (Bool → World G) → Prop) : Prop :=
  ∀ (G : Setup) (F : Face G) (ρ : Rules G) aim w t, (∀ y n, ρ.lay (renum y n) = ρ.lay y) → Renames aim → Rel aim w t → p F ρ aim w t
def Wider : Prop := Each fun _ _ aim w t => (∀ aim' : Aim _, (∀ y, (aim y).isSome → aim' y = aim y) → Rel aim' w t) ∧
  ∀ e (d : Digest _) v s y', aim d.1 = some (s, y') → Rel aim (w.fix e d v) (update t s ((t s).fix e (y', d.2) v))
def Starts : Prop := Each fun {G} F ρ aim w t => ∀ (α : Type) (K : After F α) O z z' z'' S S' j y s y' (i : Party G × Moulin.Engine.Task G),
  aim y = some (s, y') → i.2.Ok → i.1 ∈ i.2.old \ G.C → (honest i.2.old).head? ≠ some i.1 →
  ((honest y.old).head? = some j ∧ y.to.isSome → w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R) →
  Couples (mid K O (act ρ S (.start j y) w) z) (mid K O (act ρ S (.start j y') (t s)) z') fun o o' =>
    o.1.1 = o'.1.1 ∧ o.2 = z ∧ o'.2 = z' ∧ (o.1.1 = none → o.1.2 = w ∧ o'.1.2 = t s) ∧
    (o.1.1 ≠ none → ∀ o'' ∈ (mid K O (act ρ S' (.start i.1 i.2) (t !s)) z'').support, o''.1.1 ≠ none ∧ o''.2 = z'' ∧
      Rel aim o.1.2 (update (update t s o'.1.2) (!s) o''.1.2) ∧ heads o.1.2 = heads w ++ [(j, y)])
def Replies : Prop := Each fun {_} F ρ aim w t => ∀ (α : Type) (K : After F α) O z z' c r held off a s y', w.runs[c]? = some a →
  aim a.dg.1 = some (s, y') → (a.wait.bind (·.1) = some .four →
    ∃ g, w.fours.lookup a.dg.near = some g ∧ (t s).fours.lookup (retask a y').dg.near = some g) →
  Couples (mid K O (act ρ noStr (.reply c r held off) w) z) (mid K O (act ρ noStr (.reply c r held off) (t s)) z') fun o o' =>
    o.1.1 = o'.1.1 ∧ o.2 = z ∧ o'.2 = z' ∧ Rel aim o.1.2 (update t s o'.1.2) ∧ heads o.1.2 = heads w
def Audits : Prop := Each fun {_} F ρ aim w t => ∀ c a s y', w.runs[c]? = some a → aim a.dg.1 = some (s, y') →
  ∃ o w₁ w₂, act (F := F) ρ noStr (.audit c) w = pure (o, w₁) ∧ act (F := F) ρ noStr (.audit c) (t s) = pure (o, w₂) ∧
    Rel aim w₁ (update t s w₂) ∧ heads w₁ = heads w
def Gates : Prop := Each fun {G} F ρ aim w t => ∀ c v a s y', w.runs[c]? = some a → aim a.dg.1 = some (s, y') →
  let go (w : World G) (e : Outputs G) : Mid F (Option F.T × World G) :=
    (fun r => (r, if r.isSome then pass w c else w)) <$> Common.Coin.call (Top.enter v e)
  Rel aim (pass w c) (update t s (pass (t s) c)) ∧
  ((act (F := F) ρ noStr (.pass c v) w = pure (none, w) ∧ act (F := F) ρ noStr (.pass c v) (t s) = pure (none, t s)) ∨
  ∃ e : Outputs G, e.t = a.dg.1 ∧ a.Leads ∧ a.kept.isSome ∧ act (F := F) ρ noStr (.pass c v) w = go w e ∧
    act (F := F) ρ noStr (.pass c v) (t s) = go (t s) { e with t := y' })
end MoulinUnaided.Engine.Shared.Sides
