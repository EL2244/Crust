import Sylvanite.Spec.Math.Quantum.Phys
import Sylvanite.Spec.Math.Quantum.Alg
/-!
A work-register matrix applied by `onW` commutes with query swaps and controls (given `Commutes`) and database
projections; `Mixed.Commutes`; `CProg.run` on bind, map, `cop`.
-/
open Matrix
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false
variable {Q Q₂ Y β : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)]
  {M : Reg Q} {D₂ : Finset Q₂} {A : Matrix M.W M.W ℂ}

theorem toMatrix_comm {B : Type} [Fintype B] [DecidableEq B] {A : Matrix B B ℂ} {K : Lin B}
    (h : ∀ ψ, K (A *ᵥ ψ) = A *ᵥ K ψ) : A * LinearMap.toMatrix' K = LinearMap.toMatrix' K * A :=
  Matrix.ext_iff_mulVec.2 fun ψ => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, h]

theorem swapAt_onW {q : Query R M} (h : (Op.query q).Commutes A) (L) (ψ : Vec (Bas R M)) :
    swapAt L q (onW A ψ) = onW A (swapAt L q ψ) := by
  funext b
  have : ∀ w, A b.1 w * swapAt L q ψ (w, b.2) =
      A b.1 w * (target L q b.1).elim (ψ (w, b.2)) fun x => swap x ψ (w, b.2) := fun w => by
    by_cases e : A b.1 w = 0
    · simp [e]
    · rw [target_congr (h.2 _ _ e) fun _ _ => rfl]; rfl
  show _ = ∑ w, A b.1 w * swapAt L q ψ (w, b.2)
  simp only [this]
  cases e : target L q b.1 with
  | none => rw [swapAt_of_none e]; rfl
  | some x => rw [swapAt_of_some e, swap_onW]; rfl

theorem ctrl_onW {q : Query R M} (h : (Op.query q).Commutes A) (L) (ψ : Vec (Bas R M)) :
    ctrl L q (onW A ψ) = onW A (ctrl L q ψ) := by
  funext b
  set e := q.σ (view L b.2).total
  show ∑ w, A (e.symm b.1) w * ψ (w, b.2) = ∑ w, A b.1 w * ψ (e.symm w, b.2)
  rw [← Equiv.sum_comp e fun w => A b.1 w * ψ (e.symm w, b.2)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← h.1 (view L b.2).total, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem proj_onW (p : Db R M → Prop) (ψ : Vec (Bas R M)) :
    proj (fun b => p b.2) (onW A ψ) = onW A (proj (fun b => p b.2) ψ) := by
  funext b; by_cases h : p b.2 <;> simp [proj, onW, h]

/-- `A` commutes with the queries of `m` and with the measurement of its second input. -/
structure Mixed.Commutes (m : Mixed R M R₂ D₂) (A : Matrix M.W M.W ℂ) : Prop where
  q : ∀ H, (Op.query (m.q H)).Commutes A
  rgt : ∀ v w, A v w ≠ 0 → m.rgt v = m.rgt w

theorem CProg.run_bind {α γ : Type} (c : CProg β R R₂ M D₂ Y RY α)
    (f : α → CProg β R R₂ M D₂ Y RY γ) : (c >>= f).run = c.run >>= fun a => (f a).run :=
  Comp.subst_bind ..

theorem CProg.run_map {α γ : Type} (c : CProg β R R₂ M D₂ Y RY α) (f : α → γ) :
    (f <$> c).run = f <$> c.run := Comp.subst_map ..

theorem CProg.run_cop (o : COp β R R₂ M D₂) : (cop (RY := RY) o).run = o.run := Comp.subst_ask ..

end Sylvanite.Quantum
