import Sylvanite.Spec.Code.Pw.CrowdOffKit
import Sylvanite.Proof.Impl.Pw.Joined
import Sylvanite.Spec.Passwords.CrowdOffline
/-! `Follows` carries over to code games in which each call first counts a fee: `Follows.charged`. -/
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {η K St SK G α : Type} {RG : G → Type}

theorem Follows.charged {ans : ∀ q : Call K St SK, η → q.Ans × η} {c : CodeGame η G RG α} {g : Game G RG α} {R}
    (h : Follows ans c g R) {τ} {τ' : ∀ {K St SK}, ℕ → g.σ K St SK → g.σ K St SK} (fee)
    (t : ∀ n s s', R s s' → R (τ n s) (τ' n s')) : Follows ans (c.charged τ fee) (g.charged τ' fee) R :=
  ⟨h.init, fun q _ _ a b => h.step q _ _ a (t _ _ _ b), t, h.judge⟩

end Sylvanite.Impl.Pw
