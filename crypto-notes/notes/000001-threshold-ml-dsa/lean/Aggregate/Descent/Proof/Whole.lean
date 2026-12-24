import Aggregate.Descent.Statement.Whole
import Aggregate.Descent.Proof.Tuples
import Aggregate.Descent.Proof.Players
/-! The tree on tuples, against the challenger. -/
namespace Aggregate.Descent.Proof
open Common
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {ι κ Named : Type} {P : ℕ} (T : Parts ι)
  (tests : T.Node → Prop) (salt : T.Pub → F.Salt) (list : Named → F.List') (view : F.Held → Named → T.Run κ P)
theorem printedTree : PrintedTree T tests salt list view := fun X Z q J hq =>
  printed (registered T tests salt list view) (fun w => salt w.head.1) X Z q J
    (fun _ n _ h => ⟨list n, (congrArg salt h.2.1).symm ▸ h.1.2⟩) hq
theorem whole (Size : Type) [Preorder Size] : Whole T tests salt list view Size := by
  intro size h read lose Z ext grow εF εK a J g x C Z' top hl h0 hp hg
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) (bound C ext grow εF εK a J (tuples T tests) h0 hp g Z' hg).2 2
  rw [Real.sq_sqrt (pr_nonneg _ _)] at b
  rw [enters _ read lose Z J hl] at top
  exact top.trans (add_le_add_right b x)
end Aggregate.Descent.Proof
