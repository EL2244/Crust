import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.ReduceMachines
import Sylvanite.Proof.Impl.ReduceOmuSuites
import Sylvanite.Proof.Math.Cost.Suites
/-! One-more unforgeability from machines of bounded time, for each suite. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal
set_option maxRecDepth 8000

namespace Sylvanite.Impl
open Cost Nizk Suites Seeding Leak Leak.Bound
variable {cx : params_ctx.Ctx} {Lk : Type} {t qH qE qV l T : ℕ}

/-- The advantage of a forger is bounded by those of the machines, which run within the stated time. -/
protected theorem _root_.Sylvanite.SuiteId.reduceBase (s : SuiteId) (e : params_ctx.Ctx.new s.rust = .ok cx)
    {M : Machines s.suite Lk} (hM : Named (C := s.C) (c := s.cl) (kc := s.key) cx M s.gauss s.gaussBits) {A : Forger s.suite}
    (hA : Limits (S := s.suite) encD A t qH qE qV l) (hT : qH + 2 ^ 9 * qE + qV + 3 ≤ T) :
    wireOmuAdv s.codec s.bridge (eraseW (settled A)) ≤ (s.K : ℕ) * M.solves A
      + (s.K : ℕ) * T / 2 ^ num(level) + (s.K : ℕ) * T ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 ∧
    M.Run A (t + 2 ^ 58 + 2 ^ 13 * l + 2 ^ 17 * qH + 2 ^ 39 * qE + 2 ^ 33 * qV) qE qV := by
  have hC := s.codeOk e
  refine ⟨?_, machines_cheap hC hM hA (cost_le (start_le (hC.conf 0 0)) (by decide) (by decide)
    (by cases s <;> decide +kernel) (by decide))⟩
  have ep : partsOf s.C s.cl s.key (confOf s.gauss s.gaussBits 0 0) = s.parts := by
    rw [SuiteId.parts, gaussParts, ← s.gauss_eq.1, ← s.gauss_eq.2, List.length_map, partsOf, confOf_cs]; rfl
  rw [machines_solve hM (hC.sized hA) (hM.o ▸ hA.writes) hA.eval hA.few, ep]
  exact s.mid s.keyRate_le (factor_mul (a := s.keyRate) (b := 1000) (by cases s <;> decide) (by decide))
    (codeLaw hC.attempt (s.omuLinks cx (s.wf e).2 (s.wf e).1)) le_rfl hA.bounded hT

end Sylvanite.Impl
