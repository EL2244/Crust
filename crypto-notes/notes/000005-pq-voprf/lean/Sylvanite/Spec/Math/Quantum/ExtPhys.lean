import Sylvanite.Spec.Math.Quantum.OmuDefs
import Sylvanite.Spec.Math.Quantum.Phys
/-! Extractors that respect the adversary's private register. -/
namespace Sylvanite.ProofSys.QExt
open Quantum
variable {St Ctx Wit : Type} {P : ProofSys St Ctx Wit} {Q₂ Y : Type} {R₂ : Q₂ → Type}
  {RY : Y → Type} (X : P.QExt R₂ Y RY)

/-- The register is the adversary's times `Z M`, instruments are forwarded, and all else is local.
This bounds no running time. -/
structure Physical where
  Z : Reg (P.Q ⊕ Q₂) → Type
  [finZ : ∀ M, Fintype (Z M)] [decZ : ∀ M, DecidableEq (Z M)]
  e : ∀ M, (X.reg M).W ≃ M.W × Z M
  z₀ : ∀ M, Z M
  init_eq : ∀ M w, (X.reg M).init.1 w = if (e M w).2 = z₀ M then M.init.1 (e M w).1 else 0
  act : ∀ ctx M (I : Instr M.W) t, X.step ctx (M := M) (.inl (.act I)) t = (·, t) <$>
    Comp.ask (Q := Op R₂ (X.reg M) ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY))
      (.inl (.act (I.onLeft (e M))))
  query : ∀ ctx M q t K, (Op.query q).Commutes K →
    Prog.Commutes (onLeft (e M) K) (X.step ctx (M := M) (.inl (.query q)) t)
  call : ∀ ctx M x t K, Prog.Commutes (onLeft (e M) K) (X.step ctx (M := M) (.inr x) t)
attribute [instance] Physical.finZ Physical.decZ

end Sylvanite.ProofSys.QExt
