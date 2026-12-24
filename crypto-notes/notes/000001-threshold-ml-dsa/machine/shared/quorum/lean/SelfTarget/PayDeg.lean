import SelfTarget.Terms
import SelfTarget.Still
import SelfTarget.UsesDeg
/-! The degree of the value of a solver in the table of SampleInBall. -/
namespace Threshold.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open E2E (Y Env Mat Sb Sol unifT matLaw flatT)
open MM (univ card)
open Fields (Fq)
variable {X : Type} {k e : Nat} {w : Sol → Y → Sb → Rat}

attribute [local irreducible] MM.FinT.elems lazy
theorem born_plain {i : DecidableEq X} {R : Reg X Y} (t : X → Y) (P : Prog X Y Sol) (v : R.V) :
    @QP.born X Y R X Y Sol i t (.ofProg P) v = P := QP.born_ofProg ..
theorem pay_tree {B : Sb → Prog Bytes Y Sol} (h : Uses k fun sb => (.ofProg (B sb) : QP still Bytes Y Sol))
    (hw : ∀ x y, Tree e 1 (w x y)) : Tree (k + e) 1 fun sb => pay (B sb) (w · · sb) :=
  (uses_tree (fun _ _ => rfl) h (fun _ _ => 0) (lazy (univ Y)) []
    (g := fun z sb => (lazy (univ Y) z.2 (input z.1)).E fun s => w z.1 s.1 sb)
    fun _ => Tree.E _ zero_le_one' fun _ _ => hw ..).congr fun sb => by beta_goal; rw [born_plain]; rfl
theorem pay_test (T : Prog Bytes Y Sol) {w : Sol → Y → Rat} (hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ 1) : 0 ≤ pay T w ∧ pay T w ≤ 1 :=
  have t : Test fun r : Sol × Table Bytes Y => (lazy (univ Y) r.2 (input r.1)).E fun s => w r.1 s.1 := fun _ =>
    ⟨Dist.E_test_nonneg _ fun _ => hw .., Dist.E_test_le_one _ fun _ => hw ..⟩
  ⟨Dist.E_test_nonneg _ t, Dist.E_test_le_one _ t⟩
theorem pay_add (T : Prog Bytes Y Sol) (w w' : Sol → Y → Rat) : pay T (fun x y => w x y + w' x y) = pay T w + pay T w' :=
  (Dist.E_congr _ fun _ => Dist.E_add ..).trans (Dist.E_add ..)
theorem pay_mono (T : Prog Bytes Y Sol) {w w' : Sol → Y → Rat} (h : ∀ x y, w x y ≤ w' x y) : pay T w ≤ pay T w' :=
  Dist.E_mono _ fun _ => Dist.E_mono _ fun _ => h ..
end Threshold.Target
