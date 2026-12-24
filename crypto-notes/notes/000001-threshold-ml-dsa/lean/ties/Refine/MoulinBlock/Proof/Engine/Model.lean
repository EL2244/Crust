import Refine.MoulinBlock.Statement.EngineModel
import Moulin.Proof.Engine.FactsStrandRing
/-! # The steps of the engine and the model's party -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Finset Common _root_.MoulinBlock.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream Landed Abort check)
open Refine.MoulinUnaided.Engine (elem inTurn kept stream chain secretsOf linkWeights challengeOf slotted keyMasks errorMasks OwnKey)
open Refine.MoulinUnaided
open Moulin.Engine (In_poly In_zero In_all Relation.stride Part.stride)
variable {G : Setup}

theorem on_draws : OnDraws := fun G j => ⟨rfl, fun x m => by
  refine ⟨fun D => ?_, fun F mw me c => ?_⟩
  · rfl
  · have same {p q : Prop} {i : Decidable p} {k : Decidable q} {β} {u v : Unit → Steps G β} (h : p = q) (e : ∀ a, u a = v a) :
        (@guard (Steps G) _ p i >>= u) = (@guard (Steps G) _ q k >>= v) := by subst h; rw [Subsingleton.elim i k]; exact bind_congr e
    unfold Front.back backBy Scene.finish
    refine same rfl fun _ => bind_congr fun cu => bind_congr fun ga => bind_congr fun ⟨_, D⟩ => ?_
    refine bind_congr fun _ => bind_congr fun _ => same rfl fun _ => ?_
    rw [LawfulMonad.bind_assoc]
    refine same rfl fun _ => ?_
    rw [LawfulMonad.bind_assoc]
    exact bind_congr fun ⟨_, D⟩ => same rfl fun _ => rfl⟩
attribute [local irreducible] elem In in
theorem in_got (D : Scene G) (l a e) (y : Field G) : In y.stride (got D l a e y) := by
  have e16 (x k) : In 16 (elem 16 x k) := by unfold elem; exact In_poly (by decide) _
  have e128 (x k) : In 128 (elem 128 x k) := by unfold elem; exact In_poly (by decide) _
  have z16 : In 16 0 := In_zero (by decide)
  have z128 : In 128 0 := In_zero (by decide)
  cases e <;> rcases y with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _) <;>
    simp only [got, linesIn, Field.stride, Relation.stride, Part.stride, In_all, e16, e128, z16, z128]
theorem on_streams : OnStreams := fun G H j s l a t f block => by
  refine ⟨fun _ => by simp only [drawnOf, formed], in_got _ l a, fun s' => ?_, fun z => ?_, by rw [block]; rfl,
    fun _ => by unfold OwnTerms; dsimp only; rw [block]; rfl, ?_, ?_⟩
  · rw [block]; unfold Held.projected check
    dsimp only; split <;> simp [*, bind, Except.bind, pure, Except.pure, eq_comm]
  · have e (D : Scene G) (w) (g z : O) : keyMessage D s.x w (fun _ => g) z =
        fun | .line (.ko r) => cut 41 (D.plain w (.ko r) + g - s.on + z) | _ => 0 := by
      funext y
      rcases y with (_ | _ | _ | _ | r | _) | _ | _ | _ | _ | _ | _ | _ <;> try simp only [keyMessage]
      obtain rfl : r = 0 := Subsingleton.elim ..
      simp only [noiseTerm, Held.on]
    simp only [e]; rfl
  · simp only [OwnKey, Unique.forall_iff]; rfl
  · have four {a b c d} {p q r u : Prop} (h : q → p) : (do check a p; check b q; check c r; check d u) = .ok () ↔ q ∧ r ∧ u := by
      by_cases p <;> by_cases q <;> by_cases r <;> by_cases u <;> simp_all [check, bind, Except.bind]
    exact four fun h => ⟨h.1, h.2.2⟩
end Refine.MoulinBlock.Engine
