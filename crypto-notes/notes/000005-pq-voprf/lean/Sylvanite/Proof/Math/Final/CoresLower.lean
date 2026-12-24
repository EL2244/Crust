import Sylvanite.Proof.Math.Final.LazySame
import Sylvanite.Proof.Math.Final.LawsLast
import Sylvanite.Proof.Math.Final.PoprfReal
import Sylvanite.Proof.Math.Final.TransferVia
import Sylvanite.Proof.Math.Final.Kdf
/-!
Lemmas for a scheme on typed queries and the scheme that reads them from strings: `undefined` evaluates the same, and
the zero core carries over.
-/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open _root_.Sylvanite.Comp hiding pure
variable {Q Q₁ Leak : Type} {R : Q → Type} {R₁ : Q₁ → Type} {S : Scheme (Q ⊕ Q₁) (SumR R R₁) Leak}
  {X : S.ClientSim} {L : S.Last} {ι ι' : ∀ q, Comp Q R (SumR R R₁ q)} {O : ∀ q, R q}
  {H H' : ∀ q, SumR R R₁ q}

section laws
variable (e : ∀ q, (ι q).eval O = PMF.pure (H q)) (hS : S.Stable H H')
include e hS

theorem eval_undefined (hL : L.Stable H H') (c) :
    ((S.lower ι).undefined (L.left ι) c).eval O = (S.undefined L c).eval H' := by
  simp only [undefined, eval_bind]
  refine (congrArg (PMF.bind · _) ((eval_subst_of _ _ _ e _).trans (hS.validate ..))).trans ?_
  congr 1; funext ⟨l, o⟩; cases o
  · rfl
  · simp only [eval_map]
    congr 1
    refine eval_every_congr fun tx _ => ?_
    simp only [eval_bind, eval_map, Scheme.lower, Last.left, eval_subst_of _ _ _ e,
      show ∀ a b c, eval H _ = _ from hL.permit, show ∀ a b c d, eval H _ = _ from hS.fn]
end laws

variable {M : Model Q R} {ok} (hM : M.Pointwise ok)
  (h : ∀ O, ∃ H H', (∀ q, (ι q).eval O = PMF.pure (H q)) ∧ (∀ q, (ι' q).eval O = PMF.pure (H' q)) ∧
    S.Stable H H' ∧ L.Stable H H')
include hM h

theorem ZeroCore.lower {j : ∀ q, Comp (Q ⊕ Q₁) (SumR R R₁) (R q)} (hj : ∀ q, (j q).subst ι' = ask q)
    (hj' : ∀ q, (j q).QBound 1) {ε} (hZ : S.ZeroCore (M.via ι') L ε) :
    (S.lower ι).ZeroCore M (L.left ι) ε := fun A qH u n hA => by
  refine le_trans (le_of_eq ?_) (hZ (upA ι' j A) qH u n (hA.upA hj'))
  rw [← run_down, down_bind, down_serve, downA_upA hj]
  have k : ∀ {Q R} (N : Model Q R) (p : Prop) [Decidable p] (c : Comp Q R Bool),
      (if p then hon c else pure true : N.Prog Bool) = hon (if p then c else .pure true) :=
    fun N p _ c => by split <;> rfl
  simp only [k, down_hon]
  refine hM.pr_eq fun O _ τ e t => ?_
  obtain ⟨H, H', a, b, c, d⟩ := h O
  rw [at_run_bind_hon, at_run_bind_hon]
  congr 2
  · congr 2; funext q; exact q.elim
  funext o
  rw [eval_subst_of _ _ _ b]
  split
  · exact eval_every_congr fun x _ => by rw [eval_map, eval_map, eval_undefined a c d]
  · rfl

end Sylvanite.Final.Scheme
