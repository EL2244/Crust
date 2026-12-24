import MoulinUnaided.Proof.Box.WitSpec
import MoulinUnaided.Statement.OnEngine
import MoulinUnaided.Witness.EngineGame
open Moulin.Engine
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Join
open Moulin.Engine (Task Rules Setting After Fair chance)
open MoulinUnaided.Engine.Witness (Plain relays)
open Moulin.Proof.Box (X)

def Programs : Prop := ∀ (G : Engine.Setup) (P : Placing) (t : Engine.Task G) r, t.Ok → P.Ok (kindOf t) →
  Plain t (P.layout (kindOf t) r t.to) ((kindOf t).last - 3) ∧
    MoulinUnaided.Engine.Witness.Lives t (P.layout (kindOf t) r t.to)
def rules (G : MoulinUnaided.Box.Setup) (nb : ℕ) : Rules (eng G) := ⟨nb, layoutOf placing G.cls⟩
def Sets : Prop := ∀ (G : MoulinUnaided.Box.Setup) (α β : Type) (last : α → State G → X Bool) nb (event : β → State G → Prop), G.Ok →
  (eng G).Ok ∧ (rules G nb).Ok ∧ (after last).IdealRules (rules G nb).lay ∧
    Setting 0 (rules G nb) (after last).upper fun b w => event b w.1.1
def Through : Prop := ∀ (G : MoulinUnaided.Box.Setup) (α : Type) (last : α → State G → X Bool) nb (t : Engine.Task (eng G)) (s : State G) rid, G.Ok →
  t.Ok → 0 < (eng G).R → G.n ≤ nb → Disjoint (t.old ∪ t.new) G.C → Takes t s →
  0 < chance 0 (rules G nb) { (after last).upper with init := pure ((), (s, []), fun _ => none) }
    (fun _ _ => relays t ((rules G nb).lay t) ((kindOf t).last + 4) rid) fun r _ => r.isSome
def Met : Prop := ∃ G : MoulinUnaided.Box.Setup, G.Ok ∧ G.C.Nonempty ∧ 0 < (eng G).R ∧ ∀ k ∈ [Kind.keygen, .batch 8, .reshare],
  ∃ (t : Engine.Task (eng G)) (s : State G), kindOf t = k ∧ t.Ok ∧ Disjoint (t.old ∪ t.new) G.C ∧ Takes t s ∧ (k = .keygen → s = .init)
def Reached : Prop := ∀ c, ∃ O y, ∃ s : State (Wit.duet c), ∃ key k, Wit.Makes O y s key k ∧ ∃ no, recOf no = key ∧
  ∀ t ∈ [Task.mk (G := eng (Wit.duet c)) (.batch {0, 1} 0 no 32), ⟨.hand {0, 1} 0 no 1⟩], t.Ok ∧ Takes t s
def Pasts : Prop := ∀ (G : MoulinUnaided.Box.Setup) (t : Engine.Task (eng G)) g, G.Ok → t.Ok → ∃ a u out, a.t = t ∧ Passed G placing a u out ∧
  (honest t.old).head? = some a.h ∧ ∀ ρ ∈ t.to, Fair [(ρ, a.points u, g)] ρ a.last.g (a.points u)
def Witnesses : Prop := Programs ∧ Sets ∧ Through ∧ Met ∧ Reached ∧ Pasts
end Moulin.Proof.Wit
