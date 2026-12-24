import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Spec.Lemmas.Math.Quantum.LocalMore
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Local
/-!
A quantum adversary against `H = Φ H₁ H₂` is a quantum adversary against `H₁` that samples `H₂`
itself, with one query for one query.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp Final
variable {Q Q₁ Q₂ G : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RG : G → Type}
  {α σ : Type}

variable [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

namespace Local
variable (S : Local R R₁ R₂) {M : Reg Q}

theorem cl_cost (q : Q) (L) : (S.cl q L).QBound 1 := cost_keepL _ (S.link_cost q) L

theorem step_cost (x : Op R M ⊕ Q) (L) :
    (S.step x L).Cost (weight 1 fun _ => 1) (weight 1 (fun _ => 1) x) := by
  rcases x with (I | q) | q
  · exact (Cost.ask _).map _
  · exact .sample _ _ _ fun _ => (Cost.ask _).map _
  · exact (S.cl_cost q L).liftR

theorem prog_cost' {w : Q → ℕ} {w₁ : Q₁ → ℕ}
    (hw : ∀ q, (S.link q).Cost (Sum.elim w₁ fun _ => 0) (w q)) {c : Prog R M Q R α} {a n}
    (h : c.Cost (weight a w) n) (L) : (S.prog c L).Cost (weight a w₁) n := by
  refine (Cost.sim ?_ h L).map _
  rintro ((I | q) | q) L
  · exact (Cost.ask _).map _
  · exact .sample _ _ _ fun _ => (Cost.ask _).map _
  · exact (cost_keepL _ (hw q) L).liftR

theorem adv_cost {A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α} {a n} {w : G → ℕ}
    (h : A.Cost (Sum.elim (fun x => a * weight 1 (fun _ => 1) x) w) n) (L) :
    (S.adv A L).Cost (Sum.elim (fun x => a * weight 1 (fun _ => 1) x) w) n := by
  refine (Cost.sim ?_ h L).map _
  rintro (x | g) L
  · exact ((S.step_cost x L).smul a).liftL
  · exact (Cost.ask _).map _

end Local

namespace Local
variable (S : Local R R₁ R₂) {M : Reg Q}
  [DecidableEq Q] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₁ q)]

variable [∀ q, Fintype (R q)] [∀ q, Fintype (R₁ q)]

omit [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  [∀ q, Nonempty (R₁ q)] [∀ q, Fintype (R₁ q)] in
theorem serve_eq (h : ∀ g, σ → Comp Q R (RG g × σ)) (A : (qrom R M).Adv G RG α) (s : σ) :
    Model.serve h A s = Comp.sim (serveStep h) A s := by
  rw [Model.serve]; congr 1; funext x s; cases x <;> rfl

theorem qrom_serve {L₂} (law : S.Law L₂) (h : ∀ g, σ → Comp Q R (RG g × σ))
    (h₁ : ∀ g, σ → Comp Q₁ R₁ (RG g × σ)) (A : (qrom R M).Adv G RG α) (s : σ)
    (hh : ∀ H₁ H₂ g s, (h g s).eval (S.Φ H₁ (L₂.overlay H₂)) = (h₁ g s).eval H₁) :
    (qrom R M).run (Model.serve h A s) =
      (qrom R₁ (S.reg M)).run (Model.serve (M := qrom R₁ (S.reg M)) h₁ (S.adv A L₂) s) :=
  (congrArg _ (serve_eq h A s)).trans <| (qrom_run _).trans <| (law _ _).symm.trans <|
    (S.out_adv h h₁ A [] L₂ s hh).symm.trans <| (qrom_run _).symm.trans
      (congrArg _ (serve_eq (M := S.reg M) h₁ (S.adv A L₂) s)).symm

theorem hashes {A : (qrom R M).Adv G RG α} {n} (h : Model.Hashes A n) (L) :
    Model.Hashes (M := qrom R₁ (S.reg M)) (S.adv A L) n := by
  refine Cost.mono_weight ?_ (S.adv_cost (a := 1) (w := fun _ => 0) (Cost.mono_weight ?_ h) L) <;>
    rintro (((I | q) | q) | g) <;> exact le_rfl

theorem calls {A : (qrom R M).Adv G RG α} {w n} (h : Model.Calls A w n) (L) :
    Model.Calls (M := qrom R₁ (S.reg M)) (S.adv A L) w n := by
  refine Cost.mono_weight ?_ (S.adv_cost (a := 0) (w := w) (Cost.mono_weight ?_ h) L) <;>
    rintro (x | g) <;> first | exact le_rfl | simp

end Local
end Sylvanite.Quantum
