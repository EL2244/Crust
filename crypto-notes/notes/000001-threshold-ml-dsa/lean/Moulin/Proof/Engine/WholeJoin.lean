import Quantum.Proof.BuiltOwn
import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Parts.Layouts
open Moulin.Engine MoulinUnaided.Join MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts
open Classical Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Rules Act Move Code After Task Coined Passing plain simulator Reader)
open _root_.Common (Layer Gains Nothing Sends)
open Common.Hop (Weigh)
open Moulin.Proof.Box (X)
open Quantum (Yields yields_bind)
variable {G : Box.Setup} {α : Type}

def Fitted : Prop := ∀ (E : Moulin.Engine.Setup) (place : Layout.Kind → Placing) (cls : ℕ → Moulin.Proof.Class),
  (∀ t : Moulin.Engine.Task E, t.Ok → (place (kindOf t)).Ok (kindOf t)) → ∀ nb, Rules.Ok (⟨nb, layoutOf place cls⟩ : Rules E)
theorem valid {E : Moulin.Engine.Setup} {t : Moulin.Engine.Task E} (h : t.Ok) : (kindOf t).Valid := by
  obtain ⟨k⟩ := t
  cases k with
  | batch P home no K =>
    have := h.2
    simp only at this
    exact ⟨by omega, by omega⟩
  | _ => trivial
theorem keeps_via {Q β : Type} {R : Q → Type} (ν : (z : Empty) → PMF (Nothing z)) (p : Prog Q R β) (T) :
    (p.via fun y => (call (Sum.inl y) : Prog (Q ⊕ Empty) (Two R Nothing) _)).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem relay_run (C : Unit → Prog (Join.Ask G) Join.Ask.Reply α) : (relay G).run C = fun i => (C i).via Join.translate := by
  funext i
  have a (p : Prog (Join.Ask G) Join.Ask.Reply α) : (p.serve (relay G (α := α)).host () >>= fun r => pure r.1) =
      (p.via Join.translate).via fun y => call (Sum.inl y) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih =>
      refine Eq.trans ?_ (Hop.via_bind _ (Join.translate x) _).symm
      refine (Law.bind_assoc ..).trans ((Law.map_bind ..).trans ?_)
      exact congrArg (Prog.bind _) (funext ih)
  refine (congrArg (aside _) (a (C ()))).trans ((congrArg (Prod.fst <$> ·) (keeps_via _ _ _)).trans ?_)
  rw [Functor.map_map]
  exact id_map _
theorem near_mono {l r r' x e : ℝ} (h : Near l r x e) (hr : r ≤ r') : Near l r' x e :=
  h.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add hr le_rfl)) le_rfl)

attribute [local irreducible] layoutOf placing trapdoor After.whole After.trapdoorTerms After.hidingTerms After.real
  Game.chance Layer.run Join.translate soundnessError
structure Parts : Prop where
  (gives : Realizes) (coined : Coined) (passing : Passing) (lawful : Join.Lawful) (fitted : Fitted) (annex : PlacingOk)

end MoulinUnaided.Whole.Parts.Layouts
