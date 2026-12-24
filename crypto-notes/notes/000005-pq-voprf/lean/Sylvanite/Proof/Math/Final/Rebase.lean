import Sylvanite.Spec.Math.Final.Rebase
import Sylvanite.Proof.Math.Final.Basic
/-! The programs of the games do not depend on how a model answers. `M.at H e t` is a case of
`M.re`. -/
namespace Sylvanite.Final
open Model Scheme
variable {Q : Type} {R : Q → Type} {Leak α G G' σ τ : Type} {RG : G → Type} {RG' : G' → Type}

variable {M : Model Q R} (i : PMF τ) (st : ∀ q : M.E ⊕ Q, τ → PMF (SumR M.RE R q × τ))
  (S : Scheme Q R Leak)

theorem serve_re (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s) :
    serve (M := M.re i st) h A s = serve (M := M) h A s := by
  unfold serve; congr 1; funext q s; cases q <;> rfl

theorem wrap_re (k : ∀ q, σ → M.Adv G' RG' (RG q × σ)) (A : M.Adv G RG α) (s) :
    wrap (M := M.re i st) k A s = wrap (M := M) k A s := by
  unfold wrap; congr 1; funext q s; cases q <;> rfl

theorem victim_re : S.victim (M := M.re i st) = S.victim (M := M) := by
  funext q s; cases q <;> rfl

theorem pw_re (g p A) : S.pw (M := M.re i st) g p A = S.pw (M := M) g p A := by
  unfold pw; rw [wrap_re (M := M) i st, victim_re (M := M) i st]

end Sylvanite.Final
