import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Math.Quantum.ListSuites
import Sylvanite.Proof.Math.Quantum.ListRuns
import Sylvanite.Proof.HeadlineQRed
/-! Steps towards the claims of Challenge/Qrom.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl Quantum sylvanite_core
set_option maxRecDepth 8000
variable {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃]

protected theorem _root_.Sylvanite.SuiteId.q_code_search_red (s : SuiteId) (pk π) (M : Reg Bytes) (κ₁) (κ₂ : M.D ↪ K₂) : Code.QHolds s.D s.rust.id fun Γ =>
    (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).UnforgeableAll (K₁ := K₁) κ₁ κ₂ Γ
      (s.D.spec.mapLeak Code.noAttempt) s.plain
      ((s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).seekOmu s.setting π Code.noAttempt) ∧
    (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).GuessingOne κ₁ κ₂ Γ s.plain
      ((s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).seekPw s.setting π Code.noAttempt) :=
  Code.qholds (D := s.D) (fun O h => @SuiteId.code O h s _) (s.searches pk π _ M κ₁ κ₂)

protected theorem _root_.Sylvanite.SuiteId.q_code_prf_red (s : SuiteId) (pk p π) (M : Reg Bytes) (κ₁ κ₂ κ₃) : Code.QHolds s.D s.rust.id fun Γ =>
    (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).Pseudorandom (M := M) (K₁ := K₁) (K₂ := K₂)
      s.setting π κ₁ κ₂ Γ (s.D.spec.mapLeak Code.noAttempt) s.plain Code.noAttempt
      ((s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).simulator (K := K₃) s.setting π Code.noAttempt s.tags p κ₃) ∧
    (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).Guessing s.setting π κ₁ κ₂ Γ s.plain Code.noAttempt :=
  Code.qholds (D := s.D) (fun O h => @SuiteId.code O h s _) (s.stops pk p π _ M κ₁ κ₂ κ₃)

theorem q_lists_prf : type_of% @Thin.playWith_qbound := @Thin.playWith_qbound
theorem q_lists_table : type_of% @Thin.Starts.table := @Thin.Starts.table
theorem q_lists_runs : type_of% @QPrf.Counts.runs := @QPrf.Counts.runs
theorem q_lists_runs_prf : type_of% @QPrf.CountsM.runs := @QPrf.CountsM.runs
end Sylvanite.Headline
