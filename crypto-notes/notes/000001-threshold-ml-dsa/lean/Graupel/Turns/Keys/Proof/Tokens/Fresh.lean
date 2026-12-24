import Graupel.Proof.IdealKeygen.Waits
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.Fresh
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: draws that are read once are fresh draws -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Function Common
open Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Ask Both handedWith)

theorem fresh_le {D D₀ α : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ)
    (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (μ : D₀ → Up.Keys E → PMF (Up.Keys E))
    (v : Up.Held.Ends E α) (move : D → Up.Keys E → Tokens.Store S → Tokens.Store S) (B) :
    let L := Whole.Pass.holders R C H v; let L' := Whole.Pass.handed R C H v
    (once Up.Tokens.Draws.dist true).chance
        ((IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id move).run B) ≤
      Game.chance (IdealKeygen.keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Ask.isOra id id move) B := by
  intro L L'
  refine (Up.once_le Up.Tokens.Draws.dist _ B).trans (le_of_eq ?_)
  let r : (y : _ ⊕ _) → Prog _ (Both S) (Two Up.Tokens.Draws.Ans (Both S) y) := Up.drawing Up.Tokens.Draws.dist
  have start : ((Tokens.holders R C H (fun a _ _ => a) v).first ()).via r = raise ((handedWith R C H (fun a _ _ => a) v).first ()) := by
    simp only [Tokens.holders, handedWith, Game.on, raise_lower]; rfl
  have host (x s) : ((Tokens.holders R C H (fun a _ _ => a) v).host x s).via r = raise ((handedWith R C H (fun a _ _ => a) v).host x s) := by
    simp only [Tokens.holders, handedWith, Game.on, raise_lower, Hop.via_map, Tokens.via_handing, Sign.Table.via_call]; rfl
  have last (a s) : ((Tokens.holders R C H (fun a _ _ => a) v).last a s).via r = raise ((handedWith R C H (fun a _ _ => a) v).last a s) := by
    simp only [Tokens.holders, handedWith, Game.on, raise_lower, Hop.via_map, Sign.Table.via_via, Sign.Table.via_call]; rfl
  have map {β γ : Type} {p : Prog _ (Two Up.Tokens.Draws.Ans (Both S)) β} {q} (f : β → γ) (e : p.via r = raise q) :
      (f <$> p).via r = raise (f <$> q) := ((Hop.via_map ..).trans (congrArg _ e)).trans (raise_map ..).symm
  have cases {β : Type} {c : Prop} {_ : Decidable c} {p p' : Prog _ (Two Up.Tokens.Draws.Ans (Both S)) β} {q q'}
      (e' : p'.via r = raise q') (e : p.via r = raise q) : (if c then p else p').via r = raise (if c then q else q') := by
    by_cases h : c
    · exact (congrArg _ (if_pos h)).trans (e.trans (congrArg raise (if_pos h).symm))
    · exact (congrArg _ (if_neg h)).trans (e'.trans (congrArg raise (if_neg h).symm))
  rw [chance_on, chance_eq]
  refine congrArg (fun p => (lazy _ p _ true).toReal) (congrFun (congr (congr (congrArg play ?_)
    (funext fun x => funext fun ⟨t, b, s⟩ => ?_)) (funext fun a => funext fun ⟨t, b, s⟩ => ?_)) B)
  · exact map _ (map _ (map _ (map _ start)))
  · rcases x with (x | d) | c
    · exact cases rfl (map _ (cases rfl (map _ (host ..))))
    · cases b <;> exact cases rfl rfl
    · cases t <;> rfl
  · cases b
    exacts [rfl, map _ (last ..)]
theorem fresh_holds : Fresh := fun E _ Z o C _ B => fresh_le (rosters E Z C) caps 0 Tamper.Change.passes Tamper.Change.low (low o)
  Graupel.Release.given (store E Z C) B
end Graupel.Turns.Keys.WithTokens
