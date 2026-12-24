import Graupel.Proof.BindSlot
import Graupel.Proof.RangeWitBase
import Graupel.Proof.TwoWholeWidePlan
import Shared.Circuit.Base1Graupel
open Graupel.Proof.Sign
noncomputable section
namespace Graupel.Proof.Two.Whole
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Reshare.Range (chance)
variable {E : Sign.Engine} (κ : Keys E)

theorem start_half (g : E.sub.R → ENNReal) :
    mean (lazy (Top.dist E) (start E) fun _ => none) (fun κ => g κ.table.a') = mean (unif E.sub.R) g := by
  have same {β : Type} (p : PMF β) {f : β → ENNReal} {c} (h : ∀ b, f b = c) : mean p f = c := by
    rw [funext h, mean_const]
  have new {z : Sign.Top} {T} (k : z.Ans E → Prog Sign.Top (Top.Ans E) (Keys E)) (h : T z = none) (G) :
      mean (lazy (Top.dist E) (.ask z k) T) G =
      mean (Top.dist E z) fun v => mean (lazy (Top.dist E) (k v) (@update _ _ (fun _ _ => propDecidable _) T z (some v))) G := by
    rw [lazy_ask_none k h, mean_bind]
  have other {i} {T : Tab (Top.Ans E)} {z z' v} (h : z' ≠ z) : @update _ _ i T z v z' = T z' :=
    @update_of_ne _ _ i _ _ h _ _
  refine (mean_bind ..).trans (same _ fun rho => (mean_bind ..).trans (same _ fun seed => ?_))
  refine (new (z := .inr (.a rho)) _ rfl _).trans (same _ fun A => ?_)
  refine (new (z := .inr (.main seed)) _ (other (by simp)) _).trans (same _ fun a => ?_)
  refine (new (z := .inr (.sub seed)) _ ((other (by simp)).trans (other (by simp))) _).trans
    (congrArg _ (funext fun a' => ?_))
  iterate 5 refine (mean_bind ..).trans (same _ fun _ => ?_)
  exact mean_pure ..
end Graupel.Proof.Two.Whole
