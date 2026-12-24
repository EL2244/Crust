import Moulin.Proof.Engine.WholeCalls
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts.Firm
open Classical Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Rules Act Move Code After Face Mid Top Mode World M plain simulator)
open Moulin.Engine (advance inTop family elt below real draws)
open _root_.Common (Layer Nothing onBelow)
open Common.Hop (lower)
open Shared.Gauss.Core (calls_map calls_if)
open Moulin.Proof.Chain (spends_any)
open Quantum (Yields yields_bind yields_all)
open Moulin.Proof.Box (X)
open Common.Hop.Pass (weigh_bind)
variable {E : Moulin.Engine.Setup} {F : Face E} {α : Type} {o : F.Q → Bool}
attribute [local irreducible] family elt Moulin.Engine.below crs trapdoor
structure Scaled (K : After F α) (o : F.Q → Bool) (w j : ℕ) (φ : K.σ → ℕ) : Prop extends Open F o where
  plain : ∃ g : (y : F.Q) → Prog K.Z K.V (F.R y), ∀ y s, o y → K.answer y s = (·, s) <$> g y ∧ Law.Plain (fun _ => true) (g y) 1
  init : Law.Spends (fun _ => true) K.init w fun y _ => φ y.2 = 0
  calls : ∀ x s, Law.Calls (fun _ => true) (K.around x s) (w * (asks x).toNat)
  adds : ∀ x s, Yields (K.around x s) fun r => True ∧ φ r.2 ≤ φ s + (asks x).toNat
  last : ∀ a s, Law.Calls (fun _ => true) (K.last a s) (w + j * φ s)

end MoulinUnaided.Whole.Parts.Layouts.Firm
