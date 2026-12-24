import Graupel.Proof.Tamper.Middle
import Graupel.Proof.Tamper.Plan
import Graupel.Proof.TwoWholeWideFresh
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: draws that are read once are fresh draws -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common
open Common (Game Layer)
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Proof.Sign.Table (via_via via_call via_sample)

theorem fresh_le {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C H) {α β D : Type} (look : Look S α β) (v)
    (mv : D → Up.Keys E × Wide.Store S → Bool × Up.Keys E × Wide.Store S) (B) :
    (once Up.Draws.dist true).chance ((late (Wide.holders R C H look v) Ask.isOra any false fun d s => pure (mv d s)).run B) ≤
      (game (handedWith R C H look v) Ask.isOra mv).chance B := by
  refine (Up.once_le Up.Draws.dist _ B).trans (le_of_eq ?_)
  have first : ((Wide.holders R C H look v).first ()).via (Up.drawing Up.Draws.dist) = raise ((handedWith R C H look v).first ()) := by
    simp only [Wide.holders, handedWith, Game.on, raise_lower, Hop.via_bind, Sign.Table.via_via, Sign.Table.via_call,
      Sign.Table.via_sample, Hop.via_pure]; rfl
  have host (x s) : ((Wide.holders R C H look v).host x s).via (Up.drawing Up.Draws.dist) =
      raise ((handedWith R C H look v).host x s) := by
    simp only [Wide.holders, handedWith, Game.on, raise_lower, Hop.via_map, Wide.via_handing, Sign.Table.via_call]; rfl
  have last (a s) : ((Wide.holders R C H look v).last a s).via (Up.drawing Up.Draws.dist) =
      raise ((handedWith R C H look v).last a s) := by
    simp only [Wide.holders, handedWith, Game.on, raise_lower, Hop.via_map, Sign.Table.via_via, Sign.Table.via_call]; rfl
  rw [chance_on, chance_eq]
  refine congrArg (fun p => (lazy _ p _ true).toReal) (congrFun (congr (congr (congrArg play ?_)
    (funext fun x => funext fun ⟨b, s⟩ => ?_)) (funext fun a => funext fun ⟨b, s⟩ => ?_)) B)
  · exact ((Hop.via_map ..).trans (congrArg _ first)).trans (raise_map ..).symm
  · rcases x with x | d
    swap; · cases b <;> rfl
    by_cases h : b.isSome ∨ x.isOra
    · exact (congrArg _ (host_live _ _ _ _ _ x (b, s) h)).trans (((Hop.via_map ..).trans (congrArg _ (host ..))).trans
        ((raise_map ..).symm.trans (congrArg raise (host_live (handedWith R C H look v) _ _ _ _ x (b, s) h).symm)))
    · refine (congrArg _ (host_refused _ _ _ _ _ x (b, s) h)).trans (Eq.symm ?_)
      exact congrArg raise (host_refused (handedWith R C H look v) _ _ _ _ x (b, s) h)
  · cases b
    exacts [rfl, ((Hop.via_map ..).trans (congrArg _ (last ..))).trans (raise_map ..).symm]
theorem fresh : Fresh := fun _ _ _ _ _ _ B => fresh_le _ _ _ _ _ _ B
end Graupel.Tamper
