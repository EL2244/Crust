import Moulin.Proof.Engine.WholeLift
import Moulin.Proof.Majority.End.AimFlow
import MoulinUnaided.Proof.Shared.LowAll
import MoulinUnaided.Proof.Shared.OneLift
import MoulinUnaided.Proof.Shared.OnePlan
import MoulinUnaided.Proof.Shared.Whole
import MoulinUnaided.Proof.Whole.Committees.WorldTop
import MoulinUnaided.Whole.Game
open Moulin.Engine Moulin.Proof MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Real
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.CrsLayer (naming entire)
open _root_.Common (Layer Gains Sends)
open Common.Hop (tools)
open MoulinUnaided.Whole.Parts.Layouts.Wide (Fwd)
open MoulinUnaided.Whole.Parts.Wide (act)
open Moulin.Proof.Chain (law21 toOne toCore)
open MoulinUnaided.Whole.Parts.Sizes (inLine)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {l : Places} {k : Kit G} {last : α → State G → X Bool}
  {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} {name : (ℕ → ℕ) → α → α}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

section
variable (l k last idle name) (out : α → Sim G → Box.Boxed Box.Output) (x : Fin 128) (r : ℕ)
theorem fwd_above (z) : Fwd (above l k last idle name out x r) (.inl (ora l k last z)) (.ora z) fun y => some (some ((y, none), []), []) := by
  have a : Fwd (toFlat l k last) (.inl (ora l k last z)) (act z) some := fun t =>
    (DigestLayer.OnKeys.host_free (y := act z) (f := call (Sum.inl (act z))) rfl _ t (if_pos (.inr rfl))).trans rfl
  have a' : Fwd (apart l k.nb last (idle x) x name) (act z) (act z) id := fun _ => rfl
  have b : Fwd (toCoins (α := α) k x) (act z) (.base (.inl (Wide.up z, none))) (·, []) := fun _ => rfl
  have c : Fwd (Engine.Shared.simulator (F := Relaxed.coordinator (Keyed G (but x))) (α := α) (CrsLayer.naming (but x) (eng G)) (rules G k.nb))
      (.base (.inl (Wide.up z, none))) (.inl (Wide.up z, none)) some := fun t => by
    simp only [Engine.Shared.simulator, Shapes.answer_base, Moulin.Engine.answer]
    rw [if_pos ⟨_, rfl⟩]; rfl
  have c' : Fwd (keeping (Keyed G (but x)) α) (.inl (Wide.up z, none)) (Wide.up z, none) id := fun _ => rfl
  have d : Fwd (ownOf (but x) out) (Wide.up z, none) (.ora z) fun y => ((y, none), []) := fun _ => rfl
  have e : Fwd (toOne G.caps r) (.ora z) (.ora z) id := fun _ => rfl
  exact a.comp (a'.comp (b.comp (c.comp (c'.comp (d.comp e)))))
variable {l k last idle name}
theorem same (A : Player l k last) (i) : Quantum.Same ((toCore G.caps).run ((toOne G.caps r).run ((ownOf (but x) out).run
    (boxedOf (but x) k.nb (lined idle name A x)))) i) ((down l k last idle name out x r).run A i) := by
  have := Chain.Wide.plants tools _ _ _ _ G.caps (above l k last idle name out x r) (Whole l k last) (fun rho => .inl (ora l k last (.a rho)))
    (fun _ r => (r.bind (·.1)).elim 0 (·.1.1))
    (fun rho t => ⟨_, fwd_above l k last idle name out x r (.a rho) t, fun _ => rfl⟩) ((ahead l k last).run A) i
  rw [show (down l k last idle name out x r).run A = _ from tools.composes ..]
  simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (toFlat l k last),
    tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (apart l k.nb last (idle x) x name), tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (toCoins k x),
    tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (Engine.Shared.simulator _ _), tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (keeping _ _),
    tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (CheckKeys.own _ _ out)] at this
  exact this
end
attribute [local irreducible] Game.chance Layer.run soundnessError
theorem signing_eq (x) (A : Player l k last) (v M a out) :
    signingOf (but x) k.nb (lined idle name A x) law21 a (split v M k) (24 * M + 148) out = signing idle name A v M a out x := by
  rw [signingOf, Chain.Wide.byLaw _ _ _ _ _ _ _ fun r => same out x r A,
    show 5 * (24 * M + 148) + 16 = 120 * M + 756 by ring]; rfl
theorem twice_eq (v M) : ((behind (split v M k) (24 * M + 148)).under id (2 * (5 * (24 * M + 148) + 16))).collide 1
    (1024 * (1300 * (24 * M + 148) + 4424)) (1 / 2 ^ 512) = twice v M k := by
  rw [show 5 * (24 * M + 148) + 16 = 120 * M + 756 by ring, show 1300 * (24 * M + 148) + 4424 = 31200 * M + 196824 by ring]; rfl
theorem side_of {A : Player l k last} {v : Gains} {M : ℕ} (ok : G.Ok) (hu : Unmarked last)
    {x y} (b : (split v M k).Bounds (inLine G) (lined idle name A x)) (n : Sends (inLine G) (lined idle name A x) (24 * M + 148))
    (h : Parts.chance (but x) last (boxedOf (but x) k.nb (lined idle name A x)) ≤ y) :
    (entire (but x) DigestLayer.sidOf (fun no => (recOf no).run) (ProtocolLayer.bound true last) (rules G k.nb)).chance (lined idle name A x) ≤
      side idle name A x v M y := by
  have f := near_of Parts.low b n ok hu h
  rw [show 24 * M + 148 + 2 = 24 * M + 150 by ring, show 2 * (24 * M + 148) + 4 = 48 * M + 300 by ring] at f
  exact Committees.le_of_near f
end MoulinUnaided.Whole.Real
