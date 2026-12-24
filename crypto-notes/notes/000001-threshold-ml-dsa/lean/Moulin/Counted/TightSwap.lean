import Cost.Proof.Sim
import Cost.Proof.Table
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost.Tight
open Classical Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {I Q α β I' Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type}

section
variable {γ σ : Type}
theorem serve_bind' {Q' : Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R β) (k : β → Prog Q R γ) :
    ∀ s, (p.bind k).serve h s = (p.serve h s).bind fun r => (k r.1).serve h r.2 := by
  induction p with
  | ret => exact fun _ => rfl
  | draw _ _ ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x _ ih =>
    intro s
    change Prog.bind (h x s) _ = Prog.bind (Prog.bind (h x s) _) _
    rw [bind_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
end
end Cost.Tight
