import Sylvanite.Proof.Math.Quantum.OmuDefs
import Sylvanite.Proof.Math.Quantum.LocalInst
/-! From fixed functions to the random oracle, and from two oracles to one. -/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp

/-- A comparison under every fixed function holds in the random-oracle model. -/
theorem needP {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    {α β : Type} {c : Comp Q R α} {c' : Comp Q R β} {E : α → Prop} {E' : β → Prop}
    (h : ∀ H, Pr (c.eval H) E ≤ Pr (c'.eval H) E') (L : Log Q R) :
    Pr (Sylvanite.out (unif R) c L) E ≤ Pr (Sylvanite.out (unif R) c' L) E' := by
  classical
  simp only [pr_eq_ex] at h ⊢
  exact ((mean_out c (fun _ => by split <;> simp) L).le_add (ε := 0)
    (mean_out c' (fun _ => by split <;> simp) L) fun H => (h _).trans le_self_add).trans_eq
    (add_zero _)

/-- With the left oracle simulated, a quantum program is one over the right oracle. -/
theorem needRestrict {Q₁ Q₂ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} [DecidableEq Q₁]
    [DecidableEq Q₂] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] [∀ q, Fintype (R₂ q)]
    [∀ q, Nonempty (R₂ q)] [∀ q, Nonempty (SumR R₁ R₂ q)] (M : Reg (Q₁ ⊕ Q₂)) :
    ∃ M' : Reg Q₂, ∀ {α : Type} (c : Prog (SumR R₁ R₂) M (Q₁ ⊕ Q₂) (SumR R₁ R₂) α)
      (w : Q₂ → ℕ) (T : ℕ), c.Cost (weight 1 (Sum.elim (fun _ => 0) w)) T → ∀ L₁ : Log Q₁ R₁,
      ∃ c' : Prog R₂ M' Q₂ R₂ α, c'.Cost (weight 1 w) T ∧ ∀ L₂ : Log Q₂ R₂,
        ((den ask c).run (prodH (ro (unif R₁)) (ro (unif R₂))) (L₁, L₂)).map Prod.fst =
          Sylvanite.out (unif R₂) (den ask c') L₂ :=
  ⟨_, fun c _ _ hc L₁ => ⟨_, right_cost hc L₁, fun L₂ => (out_right c L₁ L₂).symm⟩⟩

end Sylvanite.Quantum
