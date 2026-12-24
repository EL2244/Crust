import Graupel.Keygen.Joins.Proof.Wire.Plan
import Graupel.Keygen.Links.Proof.Opens
/-! # The real game is the program over the real key store -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Common.Channels (win)
open Counts (serve_below below_oracles)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α}
theorem below_closing (a : α) (s : Floor Λ F) (w : Ring Λ) :
    Prod.fst <$> (closing Λ F a s).serve (below Λ N C) w = (wire Λ T N C loads F).last a (s, w) := by
  rw [closing, serve_map, below_oracles, Functor.map_map, Functor.map_map]; rfl
theorem below_front (x : Call Λ F) (b : Bool) (s : Floor Λ F) (w : Ring Λ) :
    (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> (upper Λ T N C loads F (.inl x) (b, s)).serve (below Λ N C) w =
      (fun r => (r.1, b, r.2)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$> (front Λ T N C loads F x s).serve (below Λ N C) w := by
  rw [upper, serve_map, Functor.map_map, Functor.map_map]
theorem below_atop (A : Adversary Λ T N C loads F) :
    Prod.fst <$> (atop A).serve (below Λ N C) (.init Λ) = opened A := by
  refine serve_below (fun u : (Bool × Floor Λ F) × Ring Λ => (u.1.1, u.1.2, u.2)) (k := (wire Λ T N C loads F).ideal N C)
    (l := fun r => closing Λ F r.1 r.2.2) (g := upper Λ T N C loads F) (h := below Λ N C)
    (l' := fun r => (wire Λ T N C loads F).last r.1 r.2.2) (fun x ⟨⟨b, f⟩, w⟩ => ?_) (fun r w => below_closing r.1 r.2.2 w) (A ()) _ _
  rcases x with x | σ
  · exact below_front x b f w
  · cases b <;> rfl
theorem opens : Opens := fun Λ T N C loads α F A => by
  refine (congrArg (fun p => (Env.random _).law p True) (below_atop A).symm).trans ((Env.law_true ..).trans ?_)
  refine (mean_pure _ _).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
end Graupel.Keygen.Links.Joins
