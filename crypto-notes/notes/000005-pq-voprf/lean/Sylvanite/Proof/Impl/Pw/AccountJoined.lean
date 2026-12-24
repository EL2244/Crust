import Sylvanite.Spec.Code.Pw.AccountJoined
import Sylvanite.Proof.Impl.Pw.AccountPlays
import Sylvanite.Spec.Passwords.AccountClaims
import Sylvanite.Proof.Math.Passwords.AccountDefs
import Sylvanite.Proof.Impl.Pw.WebJoined
/-! `Veiled` for the game on code/pw/src/porter.rs and the core's API. -/
open ENNReal
namespace Sylvanite.Impl.Pw.AccountPlay
open Sylvanite.Pw Account Final Final.Model Code Ind
variable (X : Setting) {M : Model Bytes H} (N : M.Slices) (o : Oprf M (Option Bool)) (work : Budget → ℕ) (δ : ℕ → ℕ → ℝ≥0∞)

variable {o work δ}
theorem onCode (c : Veiled X.played X.shapes o work δ) :
    OnCode X N o work δ where
  obs A b T O h := (gap_of ((account_code X N A).1 O true) rfl rfl).trans_le (c.obs _ b T (covers_of (clip_cost _) h))
  swap A b T O h := by
    have e x := ((account_code X N _).1 O true).trans (congrArg (fun A => X.played (clients X.shapes).game A true) (WebPlay.clip_small _ (h x).2))
    exact (gap_of (e false) (e true) rfl).trans_le (c.swap A b T fun x => (h x).1)

end Sylvanite.Impl.Pw.AccountPlay
