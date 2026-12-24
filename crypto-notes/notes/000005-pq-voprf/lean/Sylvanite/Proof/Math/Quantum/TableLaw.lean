import Sylvanite.Spec.Math.Quantum.TableLaw
import Sylvanite.Proof.Math.Quantum.Table
import Sylvanite.Proof.Math.Quantum.ThinFix
/-!
Table calls answered from a fixed `τ` (`fixTab`), and a lemma that the random table of a program may be drawn in
advance.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q₁ Q₂ X Y β α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {XR : X → Type} {RY : Y → Type}
  {N : Reg (Q₁ ⊕ Q₂)} {k : ℕ} [Fintype X] [DecidableEq X] [∀ x, Fintype (XR x)]
  [∀ x, Nonempty (XR x)] [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

def fixTab (τ : ∀ x, XR x) : ∀ q : Q₂ ⊕ X, Comp Q₂ R₂ (SumR R₂ XR q)
  | .inl q => ask q
  | .inr x => pure (τ x)

theorem out_right_eager (c : Comp (Q₂ ⊕ X) (SumR R₂ XR) α) (L : Log Q₂ R₂) :
    Sylvanite.out (unif _) c (onLeftLog L) = Sylvanite.out (unif R₂)
      (coin (PMF.uniformOfFintype (∀ x, XR x)) >>= fun τ => c.subst (fixTab τ)) L := by
  have l : (onLeftLog (XR := XR) L).left = L ∧ (onLeftLog (XR := XR) L).right = [] := by
    induction L with
    | nil => exact ⟨rfl, rfl⟩
    | cons e L ih => exact ⟨congrArg (e :: ·) ih.1, ih.2⟩
  have a := congrArg (PMF.map Prod.fst) (run_ro_split (unif (SumR R₂ XR)) c (onLeftLog L))
  have b := congrArg (PMF.map Prod.fst)
    (lazy_eq_eager_right (D := unif XR) (ro (unif R₂)) c L [])
  rw [l.1, l.2] at a
  simp only [PMF.map_comp, complete_nil, PMF.map_bind] at a b
  refine a.trans (b.trans ?_)
  rw [show Privacy.piPMF (unif XR) = _ from Privacy.piPMF_uniform, coin_bind, out_sample]
  refine congrArg _ (funext fun τ => ?_)
  rw [Sylvanite.out, run_subst]
  congr 2; funext q L
  rcases q with q | x <;> simp [fixR, fixTab]

end Sylvanite.Quantum
