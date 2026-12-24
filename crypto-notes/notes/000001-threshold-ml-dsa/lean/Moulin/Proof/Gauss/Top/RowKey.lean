import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BaseServe
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
noncomputable section
namespace Shared.Gauss.Top
open Classical Function Common
section
variable {I Q α I' Q' α' : Type} {R : Q → Type}
theorem calls_mark {c c' : Q → Bool} (l : ∀ x, c' x → c x) {p : Prog Q R α} {n : ℕ} (h : Law.Calls c p n) : Law.Calls c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have u : (c' x).toNat ≤ (c x).toNat := by
      cases e : c' x
      · exact Nat.zero_le _
      · rw [l x e]
    exact ⟨u.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
end
end Shared.Gauss.Top
