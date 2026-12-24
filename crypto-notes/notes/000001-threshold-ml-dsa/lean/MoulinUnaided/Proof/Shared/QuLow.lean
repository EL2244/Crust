import Moulin.Proof.Chain.TopSecret
import MoulinUnaided.Proof.Shared.Calls
import MoulinUnaided.Proof.Whole.Coins.FigureWitBase
import MoulinUnaided.Whole.Parts.Rules
open Moulin.Proof MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Quit
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (pulled Taking)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (upper text naming Supply)
open Shared.Gauss.Core (leaves_any)
open Common.Hop (leaves_bind leaves_map leaves_true)
open Moulin.Proof.Joint (via_leaves around_kept learning_zero)
open MoulinUnaided.Whole.Parts.Layouts (Cnt cnt_string)
open Moulin.Proof.Chain (toCore toOne toKey toSis)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 600
variable {G : Box.Setup} {α : Type} {a : α} (D : Finset (Fin 256)) (nb : ℕ) {K : Taking (ProtocolLayer.face G) α} {P : K.σ → Prop}
attribute [local irreducible] crs LatticeCommit.comKeys layoutOf placing

theorem cnt_planting {E : Moulin.Engine.Setup} {F : Face E} (ν : Engine.Shared.Naming E) :
    Cnt Layouts.asks (trapdoors (F := F) ν) 0 := Shapes.cnt_planting ν fun _ _ => rfl
attribute [local irreducible] trapdoors
def Loses (K : Taking (ProtocolLayer.face G) α) (P : K.σ → Prop) (a : α) : Prop :=
  Leaves (P ·.2) K.init ∧ ∀ s, P s → Leaves (· = false) (K.last a s)
theorem loses_bound {last : α → State G → X Bool} (h0 : Leaves (· = false) (last a .init)) (pads : Bool) :
    Loses (ProtocolLayer.bound pads last) (·.2.2.2.w.1 = State.init) a :=
  ⟨rfl, fun s e => show Leaves _ (last a s.2.2.2.w.1) from e ▸ h0⟩
section
variable {ι : Type} (n : ℕ) (c : ι → M (Option (Supply D (eng G)))) (h0 : Loses K P a)
include h0
theorem text_first (i) : Leaves (P ·.2.1.2.2.1) ((text D sidOf (fun no => (recOf no).run) K (rules G nb) n c).first i) :=
  leaves_any _ fun y => leaves_bind (Chain.leaves_served (P := (P ·.2.2.2.1))
    (via_leaves (leaves_any _ fun _ => leaves_bind h0.1 fun _ e => by exact e) _) _ _) fun _ e => by exact e
theorem text_last (s) (e : P s.1.2.2.1) :
    Leaves (· = false) ((text D sidOf (fun no => (recOf no).run) K (rules G nb) n c).last a s) :=
  leaves_bind (Chain.leaves_served (P := (· = false)) (leaves_bind
    (via_leaves (h0.2 _ e) _) fun _ e => by subst e; rfl) _ _) fun _ e => e
end
end MoulinUnaided.Whole.Parts.Quit
