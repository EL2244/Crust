import Ml87.Glaze.MoulinUnaided.Proof.EngineDrawn
import Common.Hops.Proof.LawPlay
-- A copy of `MoulinUnaided.Proof.EngineSharedDrawn`, cut to what is used here, with no constant changed.
/-! # A written draw under shared matrices -/
noncomputable section
namespace MoulinUnaided.Engine
open Classical Moulin.Engine Common
section
variable {Q Z σ β γ : Type} {RQ : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- Equal under random oracles. -/
def Alike (p p' : Prog Z V β) : Prop := ∀ T, lazyT ν p T = lazyT ν p' T
variable {ν}
theorem Alike.bind {p p' : Prog Z V β} {f f' : β → Prog Z V γ} (h : Alike ν p p') (hf : ∀ a, Alike ν (f a) (f' a)) :
    Alike ν (p >>= f) (p' >>= f') := fun T => by
  rw [lazyT_bind, lazyT_bind, h T]; exact congrArg _ (funext fun r => hf r.1 r.2)
theorem Alike.serve {h h' : (x : Q) → σ → Prog Z V (RQ x × σ)} (e : ∀ x w, Alike ν (h x w) (h' x w)) (p : Prog Q RQ β) (w) :
    Alike ν (p.serve h w) (p.serve h' w) := by
  induction p generalizing w with
  | ret a => exact fun _ => rfl
  | draw μ k ih => exact fun T => congrArg μ.bind (funext fun b => ih b w T)
  | ask x k ih => exact (e x w).bind fun r => ih r.1 r.2
theorem chance_of_laws {I α : Type} {Γ Γ' : Game I RQ α} {A}
    (h : lazy Γ.ν (Γ.play A) (fun _ => none) = lazy Γ'.ν (Γ'.play A) fun _ => none) : Γ.chance A = Γ'.chance A := by
  rw [Hop.plays.2, Hop.plays.2, h]
theorem Alike.lazy {p p' : Prog Z V β} (h : Alike ν p p') (T) : lazy ν p T = lazy ν p' T := by
  have (p : Prog Z V β) (T) : Common.lazy ν p T = (lazyT ν p T).map Prod.fst := by
    induction p generalizing T with
    | ret a => rw [Common.lazy, lazyT, PMF.pure_map]
    | draw μ k ih => rw [Common.lazy, lazyT, PMF.map_bind]; exact congrArg μ.bind (funext fun b => ih b T)
    | ask x k ih =>
      rw [Common.lazy, lazyT]
      cases T x with
      | some v => exact ih v T
      | none => dsimp only; rw [PMF.map_bind]; exact congrArg _ (funext fun v => ih v _)
  rw [this, this, h]
end
variable {G : Setup} {α : Type} {K : Rest G α} {R : Draw K} {lay : Task G → Layout G}
attribute [local irreducible] crs Alike in
theorem shared_drawn (h : R.Right lay) (ν ρ A) : (Shared.game ν ρ (R.after lay)).chance A = (Shared.game ν ρ (K.after lay)).chance A := by
  have refl {β} (p : Prog K.Z K.V β) : Alike K.ν p p := by unfold Alike; exact fun _ => rfl
  have a (x w) : Alike K.ν ((R.after lay).around x w) ((K.after lay).around x w) := by
    cases x; exacts [by unfold Alike; exact R.law_eq h _ w, refl _, refl _]
  refine chance_of_laws (Alike.lazy (ν := K.ν) ?_ fun _ => none)
  simp only [Game.play, Hop.play, Shared.game, Shared.under, (Hop.plays.1 _ _ _).1]
  exact (refl _).bind fun y => (Alike.serve (fun x t => (Alike.serve a _ _).bind fun _ => refl _) _ _).bind fun _ => refl _
theorem claimSharedDrawn : ClaimSharedDrawn := fun G α K R ρ ν A hG hν hρ h => by
  rw [← shared_drawn h]
  refine Shared.realizes G K.face α ν (R.after ρ.lay) ρ A hG hν hρ ?_
  obtain ⟨base, coins, takes, rules, last⟩ := K.lawful ρ.lay
  refine ⟨base, coins, takes, ?_, last⟩
  have e : (R.after ρ.lay).upper.answer = (K.after ρ.lay).upper.answer :=
    funext fun x => funext fun w => congrArg (fun p => ofLaw (PMF.map _ p)) (R.law_eq h x w.1 w.2)
  exact ⟨rules.set, rules.init, e ▸ rules.outer, rules.enter, rules.fits, e ▸ rules.toss, e ▸ rules.gate, e ▸ rules.refuse,
    rules.honest⟩
end MoulinUnaided.Engine
