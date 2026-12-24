import Block.Active.Statement.EngineParts
import Common.Tools.Product
/-! # The parts of tosses and of matrices are independent -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Subgaussian MoulinBlock.Engine Classical Function
open scoped ENNReal
variable {G : Setup} {β γ : Type}

theorem fair_unif {V ι : Type} {B : ι → Type} [Fintype V] [Nonempty V] (e : V ≃ ((i : ι) → B i)) (i : ι) [Fintype (B i)] [Nonempty (B i)] :
    unif V = (unif (B i)).bind fun b => (unif V).map fun v => e.symm (update (e v) i b) := ext_mean fun g => by
  let φ : B i × V ≃ B i × V := Involutive.toPerm (fun y => (e y.2 i, e.symm (update (e y.2) i y.1))) fun y => by simp
  have := mean_unif_equiv φ fun y => g y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  simp only [mean_bind, mean_map]
  exact this.symm
theorem fair_entries : (entries G).Fair (unif _) := by
  rintro ((x | x) | x | x | x | x)
  exacts [fair_unif (B := Entry.Value) (entries G).e (.inl (.inl x)), fair_unif (B := Entry.Value) (entries G).e (.inl (.inr x)),
    fair_unif (B := Entry.Value) (entries G).e (.inr (.inl x)), fair_unif (B := Entry.Value) (entries G).e (.inr (.inr (.inl x))),
    fair_unif (B := Entry.Value) (entries G).e (.inr (.inr (.inr (.inl x)))), fair_unif (B := Entry.Value) (entries G).e (.inr (.inr (.inr (.inr x))))]
theorem distM_then (p : M β) (f : β → M γ) : distM 0 (p >>= f) = (distM 0 p).bind fun a => distM 0 (f a) := by
  induction p with
  | ret a => rw [distM, PMF.pure_bind]; rfl
  | coin n k ih => rw [distM, PMF.bind_bind]; exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih =>
    rcases x with x | ⟨s, c⟩ | μ
    · exact ih _
    all_goals rw [distM, PMF.bind_bind]; exact congrArg (PMF.bind _) (funext ih)
theorem distM_all {n : ℕ} (p : Fin n → M β) : distM 0 (each n p) = each n fun i => distM 0 (p i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, distM_then, ih]; rfl
theorem distM_alike {n : ℕ} (p : M β) : distM 0 (family fun _ : Fin n => p) = each n fun _ => distM 0 p := by
  rw [family, ← bind_pure_comp, distM_then, distM_all, ← pi_eq_each, ← pi_eq_each]
  ext y
  refine (map_equiv_apply _ (Equiv.arrowCongr (Fintype.equivFin (Fin n)).symm (.refl β)) y).trans ?_
  simp only [pi_apply]
  exact Fintype.prod_equiv (Fintype.equivFin (Fin n)).symm _ _ fun _ => rfl
/-- A fresh part inside one entry of a vector. -/
theorem again_each {n : ℕ} {μ : PMF β} {ν : PMF γ} {put : β → γ → β}
    (h : ∀ g, mean μ g = mean ν fun b => mean μ fun v => g (put v b)) (k : Fin n) (g : (Fin n → β) → ℝ≥0∞) :
    mean (each n fun _ => μ) g = mean ν fun b => mean (each n fun _ => μ) fun u => g (update u k (put (u k) b)) := by
  rw [mean_each_update _ k, h]
  refine mean_congr _ fun b _ => ?_
  rw [mean_each_update (fun _ => μ) k fun u => g (update u k (put (u k) b))]
  simp only [update_self, update_idem]
theorem fair_cube {n m k : ℕ} (ν : PMF β) (a : Fin n) (b : Fin m) (c : Fin k) :
    (each n fun _ => each m fun _ => each k fun _ => ν) = ν.bind fun y => (each n fun _ => each m fun _ => each k fun _ => ν).map
      fun u a' b' c' => update (fun x : Fin n × Fin m × Fin k => u x.1 x.2.1 x.2.2) (a, b, c) y (a', b', c') := by
  refine ext_mean fun g => ?_
  rw [again_each (again_each (again_each (ν := ν) (put := fun _ y => y) (fun g => by simp only [mean_const]) c) b) a g]
  simp only [mean_bind, mean_map]
  refine mean_congr _ fun y _ => mean_congr _ fun u _ => congrArg g ?_
  funext a' b' c'
  simp only [update_apply, Prod.mk.injEq, ite_apply]
  by_cases a' = a <;> by_cases b' = b <;> by_cases c' = c <;> simp [*]
attribute [local irreducible] each distM elt PMF.bind PMF.map in
theorem fair_elements : elements.Fair (each 128 fun _ => matrix) := by
  rintro ⟨a, b, c⟩
  rw [matrix, distM_alike, distM_alike]
  have := fair_cube (distM 0 (elt 16 (MoulinBlock.Engine.below Q0))) a b c
  refine this.trans (congrArg (PMF.bind _) (funext fun y => congrArg (PMF.map · _) (funext fun u => ?_)))
  funext a' b' c'
  exact congrArg (fun i : DecidableEq (Fin 128 × Fin 32 × Fin 6) =>
    @update _ (fun _ => O) i (fun x => u x.1 x.2.1 x.2.2) (a, b, c) y (a', b', c')) (Subsingleton.elim _ fun _ _ => propDecidable _)
theorem fair_tables (Γ : Suite G) : ∀ x, (Γ.tables.σ x).Fair (Γ.tables.μ x)
  | .inl _ => fair_entries
  | .inr _ => fair_elements
end MoulinBlock.EngineWire
