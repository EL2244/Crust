import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.HideSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Hide
open Classical Function Common

theorem sent : Sent := fun S B n h => by
  have all (p : Prog (Call S) (Call.Reply S) Bool) : ∀ n, Law.Calls (!Call.isOra ·) p n → Law.Calls Call.releases p n := by
    induction p with
    | ret a => exact fun _ _ => trivial
    | draw q k ih => exact fun n u b hb => ih b n (u b hb)
    | ask x k ih =>
      intro n u
      have l : (Call.releases x).toNat ≤ (!Call.isOra x).toNat := by
        rcases x with _ | ⟨_, _ | _⟩
        exacts [le_rfl, Nat.zero_le _, le_rfl]
      exact ⟨l.trans u.1, fun r => Law.calls_mono (ih r _ (u.2 r)) (Nat.sub_le_sub_left l n)⟩
  exact all _ n (h ())
theorem masks : Masks := fun M _ _ a => by
  ext b
  rw [PMF.map_apply, tsum_eq_single (b - a) fun c h => if_neg fun e => h (by rw [e]; abel)]
  simp
end Graupel.Proof.Hide
