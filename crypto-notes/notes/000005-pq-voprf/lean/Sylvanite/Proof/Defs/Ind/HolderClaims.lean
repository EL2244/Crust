import Sylvanite.Spec.Ind.Claims
import Sylvanite.Proof.Defs.Math.Ind.HolderLaws
/-! The claims for the bare client of Spec/Ind/Holder.lean, with the parameters of `Blinding`. -/
open ENNReal
namespace Sylvanite.Ind.Holder
open Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {Leak : Type} {M : Model Q R} {S : Scheme Q R Leak} (X : S.ClientSim) (Γ : Play M Leak)
  (ideal : Bool → ℕ∞ → M.Adv (Core X.Dev) (Core.Ans Leak) Bool → ℝ≥0∞)
  (ok : Env M Leak Bool → Count → ℕ → Prop) (work : Count → ℕ) (ε : ℕ → Count → ℕ → ℝ≥0∞)
  (slack : ℕ → ℝ≥0∞) (verifiable : Prop) (tries : ℕ → ℕ → ℝ≥0∞)

/-- Each client keeps its own limit `lim`, and the game keeps none. If outputs are shown, the suite is
verifiable, and the adversary steps the clients below `u` only and renews `p` times in all. The last claim
counts leakages (`classes`): except with chance `bound`, clients that were given inputs of equal lengths for a job
that has not started show at most two in the mode `job`, and any clients at most four in the mode `key`. -/
def Holds : Prop := ∀ (shows : Bool), (shows → verifiable) → ∀ lim u p n N T,
  let play A := ((machine lim shows).on M).play (leak lim shows) A
  let errors := if shows then lim * (u + p) else 0
  let fit A := ok (play A) n N ∧ work n + errors ≤ T ∧ (shows → Calls A (beyond u) 0 ∧ Calls A renewals p)
  let bound := (if shows then tries errors T else 0) + ε n.start n T + ε 0 n T + slack N
  (∀ A, fit A → gap (Γ.clients ⊤ (play A))
    (ideal shows ⊤ (((simulator lim shows X.one).on M).play A)) ≤ bound) ∧
  (∀ A, (∀ b, fit (swapped b A)) →
    gap (Γ.clients ⊤ (play (swapped false A))) (Γ.clients ⊤ (play (swapped true A))) ≤ 2 * bound) ∧
  ∀ A, fit (split kin ready classes A) → Γ.clients ⊤ (play (split kin ready classes A)) ≤ bound

end Sylvanite.Ind.Holder
