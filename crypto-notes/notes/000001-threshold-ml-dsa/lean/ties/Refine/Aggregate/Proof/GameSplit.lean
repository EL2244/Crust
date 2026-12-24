import Aggregate.Proof.Threshold
import Refine.Aggregate.Proof.Ahead

noncomputable section
namespace Aggregate
open Classical Common Aggregate.Form
open Refine.Aggregate (ending forging)
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}

theorem _root_.Refine.Aggregate.ending_only (Φ) (M : F.Machine U)
    (h : ∀ pk T s o ok w v, Φ pk o ok v → ok ∧ ¬ F.proof.rel (F.stmt T s o) w) :
    chance (ending Φ M) ≤ unextracted M := by
  have top : ∀ f : _ → _ → _ → F.Run U → Prop, onTables M (fun _ => unif D.Table) (fun k T s r => ind (f k T s r)) ≠ ⊤ :=
    fun f => ne_top_of_le_ne_top ENNReal.one_ne_top (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)
  rw [ending, unextracted, chance_eq, failure_eq]
  refine ENNReal.toReal_mono (top _) ?_
  simp only [bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw]
  refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun T => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (wp_mono _ fun r => ind_mono fun hr => h _ T s _ _ r.wit _ hr) _) _

end Aggregate
