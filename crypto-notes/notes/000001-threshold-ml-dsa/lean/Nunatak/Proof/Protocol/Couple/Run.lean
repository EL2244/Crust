import Nunatak.Proof.Protocol.Couple.Inv
import Common.Tools.Coupled
/-! # The coupling along a whole run

If every step of the ideal parties and of the simulator can be coupled with equal answers and related states, then a
test of the ideal end lies below a test of the simulator's end that dominates it on related states. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped ENNReal

theorem spent_zero {Q : Type} {R : Q → Type} {α : Type} (p : Prog Q R α) : p.Spent (fun _ => 0) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

/-- **The run.** -/
theorem mean_coupled
    (hstep : ∀ (x : Empty ⊕ Ask M) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece),
      Inv H E c a s piece u v →
      Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
        (hostIX H E c a s piece x u) (hostP H E c a s named x v))
    {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α) {u : State M × Extra M}
    {v : (SimState M × Nunatak.State) × List AttemptPiece} (hu : Inv H E c a s piece u v)
    (F : α × State M × Extra M → ℝ≥0∞) (F' : α × (SimState M × Nunatak.State) × List AttemptPiece → ℝ≥0∞)
    (h1 : ∀ r, F r ≤ 1) (hle : ∀ r r', r.1 = r'.1 → Inv H E c a s piece r.2 r'.2 → F r ≤ F' r') :
    mean (lawWith (hostIX H E c a s piece) p u) F ≤ mean (lawWith (hostP H E c a s named) p v) F' := by
  have hc := Coupled.run (Inv := fun _ u v => Inv H E c a s piece u v) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
    (fun x u v n _ h => by simpa using hstep x u v h) (spent_zero p) hu
  have := hc F F' h1 fun r r' hr => by obtain ⟨e, m, hi⟩ := hr; exact hle r r' e hi
  simpa using this
end Nunatak.Protocol
