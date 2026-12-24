import Sylvanite.Proof.Math.Quantum.ListRuns
import Sylvanite.Spec.Uc.QClaimsMixLite
/-! What the counts of a program's calls mean for the algorithms. -/
namespace Sylvanite.Quantum
open Seeding Bridge Cost
open Sylvanite.Comp hiding pure
variable {Q₁ Q₂ Y β : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RY : Y → Type} {M : Reg Q₁}
  {D₂ : Finset Q₂} [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] [DecidableEq Q₁]
  [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]

theorem MProg.runs (κ₁ : M.D ↪ K₁) (κ₂ : D₂ ↪ K₂) {c : MProg β R₁ R₂ M D₂ 4 (Q₂ ⊕ Y) (SumR R₂ RY) Bool}
    {ops syms : ℕ} (ho : c.Cost (fun | .inl (.act _) => 0 | .inr (.inr _) => 0 | _ => 1) ops)
    (hs : c.Cost (fun | .inr (.inr _) => 1 | _ => 0) syms) (m₁ m₂ L) :
    (Algo.den (c.algo κ₁ κ₂ m₁ m₂ L)).QBound syms ∧ CProg.Tables (c.simE compileM []) ops ∧
    (Quantum.ops ((fun o => o.any (·.1)) <$> c.onList κ₁ m₁ []) L).Tables (L.length + ops) ∧
    ∀ n, c.Cost (fun | .inl (.act _) => 1 | _ => 0) n →
      (c.algo κ₁ κ₂ m₁ m₂ L).Cost (Sum.elim (fun _ => 1) fun _ => 0) (n + 27 * ops) := by
  refine ⟨cost_den (fun e => e.elim) ((MProg.cost_algo κ₁ κ₂ 0 (fun _ => 1) (hs.mono_weight
      fun x => ?_) _ _ _).mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl)),
    MProg.tables_inner (ho.mono_weight fun x => ?_),
    MProg.tables_outer κ₁ (ho.mono_weight fun x => ?_) _ _, fun n hn => MProg.cost_algo κ₁ κ₂ 1 (fun _ => 0)
      ((hn.add (ho.smul 27)).mono_weight fun x => ?_) _ _ _⟩ <;>
  rcases x with (_ | _ | _ | _ | _) | _ | _ <;> simp

end Sylvanite.Quantum
