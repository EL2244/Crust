import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Math.Quantum.RedLeakSuites
import Sylvanite.Proof.Math.Quantum.ThinUses
import Sylvanite.Proof.Math.Cost.SampGaussSuites
import Sylvanite.Proof.Impl.Final.QClaims
import Sylvanite.Proof.Impl.Final.Suites
/-! Steps towards the claims of Challenge/Qrom.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl Quantum sylvanite_core
set_option maxRecDepth 8000
variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]

protected theorem _root_.Sylvanite.SuiteId.q_leak_unforgeable_red (s : SuiteId) (pk) (M : Reg Bytes) (κ₁) (κ₂ : M.D ↪ K₂) :
    (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).Unforgeable (K₁ := K₁) κ₁ κ₂
      (s.D.specL.play s.D.good (Qrom M)) s.D.specL s.qtraced s.D.forgerL s.qloss :=
  s.thinUnforgeableL pk M κ₁ κ₂

protected theorem _root_.Sylvanite.SuiteId.q_code_red (s : SuiteId) (pk) (M : Reg Bytes) (κ₁) (κ₂ : M.D ↪ K₂) : Code.QHolds s.D s.rust.id fun Γ =>
    (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).Unforgeable (K₁ := K₁) κ₁ κ₂ Γ
      (s.D.spec.mapLeak Code.noAttempt) s.plain (s.D.forger Code.noAttempt) s.qloss :=
  Code.qholds (D := s.D) (fun O h => @SuiteId.code O h s _) (s.thinUnforgeable pk _ M κ₁ κ₂)

theorem q_red_runs : type_of% @Thin.Uses.runs := @Thin.Uses.runs
end Sylvanite.Headline
