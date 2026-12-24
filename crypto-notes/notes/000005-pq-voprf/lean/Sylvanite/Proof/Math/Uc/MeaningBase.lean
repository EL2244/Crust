import Sylvanite.Spec.Uc.Functionality
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Final.AverageRom
/-! The ideal world as a handler, and what a simulator's step can change. -/
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {W : World Q R O} (X : Simulator M W Leak) {free : Q → Prop} {α : Type}

def idealStep (v : Bool) (lim : ℕ∞) : ∀ q : (M.E ⊕ Q) ⊕ Call free, X.σ × Fn →
    W.M.Prog (SumR (SumR M.RE R) (Call.Ans R Leak) q × (X.σ × Fn))
  | .inl q, s => sim X (.inl q) s
  | .inr q, s => functionality S X v lim q s

theorem ideal_eq (v lim) (Z : Env M free Leak α) :
    ideal S X v lim Z = W.M.run (Prod.fst <$> Z.sim (idealStep S X v lim) (X.init, {})) := by
  unfold ideal; congr 3

theorem access_frame (q) (f : Fn) : access (W := W) q f =
    (fun o => (o.1, { f with tickets := o.2.tickets })) <$>
      access (W := W) q { corrupt := f.corrupt, tickets := f.tickets } := by
  rcases q with (e | q | p) | ⟨i, t, x⟩
  · simp only [access, map_def, bind_assoc', pure_bind']; rfl
  · simp only [access, map_def, bind_assoc', pure_bind']
  · have : f.locked p ↔ Fn.locked { corrupt := f.corrupt, tickets := f.tickets } p := by
      rcases p with ⟨_ | _, _⟩ <;> rfl
    by_cases h : f.locked p
    · simp [access, h, this.1 h, map_def]
    · simp only [access, h, mt this.2 h, map_def, bind_assoc', pure_bind', if_false]
  · simp only [access, Fn.spend]
    split_ifs <;> simp [map_def]

theorem sim_access_frame {β} (c : W.M.Adv Triple (fun _ => Option O) β) (f : Fn) : c.sim access f =
    (fun o => (o.1, { f with tickets := o.2.tickets })) <$>
      c.sim access { corrupt := f.corrupt, tickets := f.tickets } := by
  induction c generalizing f with
  | pure a => rfl
  | query q k ih =>
    rw [sim_query, sim_query, access_frame, access_frame q { corrupt := _, tickets := _ }]
    simp only [map_def, bind_assoc', pure_bind']
    congr 1; funext o
    rw [ih, ih _ { corrupt := _, tickets := _ }]
    simp only [map_def, bind_assoc', pure_bind']
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b f)

end Sylvanite.Final.Uc
