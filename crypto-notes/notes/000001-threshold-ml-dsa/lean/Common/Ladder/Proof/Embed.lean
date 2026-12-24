import Common.Ladder.Statement.Further
import Common.Ladder.Proof.Convolve
import Common.Tools.Mean
import Common.Tools.Norm
/-! # ExpandA as a random oracle -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal

section Embed
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- A point that a host answers by a fixed value acts as a point that the table holds from the start. -/
theorem lazy_via (z₀ : Z) (v : V z₀) (h : (z : Z) → Prog Z V (V z)) (h0 : h z₀ = pure v) (h1 : ∀ z, z ≠ z₀ → h z = call z)
    (p : Prog Z V α) (T : (z : Z) → Option (V z)) : lazy ν (p.via h) T = lazy ν p (update T z₀ (some v)) := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => simp only [Prog.via, lazy, ih]
  | ask z k ih =>
    by_cases e : z = z₀
    · subst e
      rw [Prog.via, h0, lazy, update_self]; exact ih v T
    · rw [Prog.via, h1 z e, lazy, update_of_ne e]
      show lazy ν (.ask z fun r => (k r).via h) T = _
      rw [lazy]
      cases T z with
      | some w => exact ih w T
      | none => simp only [ih, update_comm e]
end Embed
theorem pair_bind {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : α × β → PMF γ) :
    (unif (α × β)).bind g = (unif α).bind fun a => (unif β).bind fun b => g (a, b) := by
  rw [Ladder.unif_prod, PMF.bind_bind]; simp only [PMF.bind_map]; rfl
theorem lazy_ask {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (k : V z → Prog Z V α) :
    lazy ν (.ask z k) (fun _ => none) = (ν z).bind fun v => lazy ν (k v) (update (fun _ => none) z (some v)) := rfl
theorem lazy_draw {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : PMF β) (k : β → Prog Z V α) (T) :
    lazy ν (.draw p k) T = p.bind fun b => lazy ν (k b) T := rfl
theorem embedMatrix : EmbedMatrix := fun Z α V ν f => by
  refine (law_random _ _).trans (Eq.trans ?_ (law_random _ _).symm)
  refine (lazy_draw _ (unif Rho) (fun rho => .ask (Sum.inr (Sum.inl rho)) fun A : Mat => f (rho, A)) _).trans
    (Eq.trans ?_ ((lazy_draw _ (unif (Rho × Mat)) (fun a => embed ν a (f a)) _).trans (pair_bind _)).symm)
  refine congrArg (PMF.bind (unif Rho)) (funext fun rho => (lazy_ask _ _ _).trans ?_)
  refine congrArg (PMF.bind (unif Mat)) (funext fun A =>
    (lazy_via _ (Sum.inr (Sum.inl rho)) A _ (if_pos rfl) (fun z hz => ?_) _ _).symm)
  rcases z with y | r | z
  · rfl
  · exact if_neg fun h => hz (congrArg (fun x => Sum.inr (Sum.inl x)) h)
  · rfl
end Common.Ladder
