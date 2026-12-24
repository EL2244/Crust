import Sylvanite.Spec.Math.Quantum.TableDefs
import Sylvanite.Proof.Math.Quantum.Alg
import Sylvanite.Proof.Math.Quantum.Closure
/-! A table filled from `τ` returns `τ x` at each loaded point `x`. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q₁ Q₂ X Y β α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {XR : X → Type} {RY : Y → Type}
  {N : Reg (Q₁ ⊕ Q₂)} {k : ℕ} [Fintype X] [DecidableEq X] [∀ x, Fintype (XR x)]
  [∀ x, Nonempty (XR x)] [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
  [∀ q, Nonempty (R₂ q)]

variable [DecidableEq Q₂] (H : ∀ q, R₂ q) (τ : ∀ x, XR x) (g : ∀ y, RY y)

theorem tab_loaded {p : Fin k → Option X} {j x} (h : p j = some x) :
    Slots.tab (fun j => (p j).map fun x => (⟨x, τ x⟩ : Σ x, XR x)) x = τ x := by
  unfold Slots.tab
  generalize hl : (List.ofFn _).filterMap id = l
  have all : ∀ e ∈ l, e.2 = τ e.1 := by
    subst hl; intro e he
    simp only [List.mem_filterMap, List.mem_ofFn, id] at he
    obtain ⟨_, ⟨i, rfl⟩, e'⟩ := he
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e'
    rfl
  have mem : x ∈ l.keys := by
    subst hl
    exact List.mem_keys_of_mem (s := ⟨x, τ x⟩) (by
      simp only [List.mem_filterMap, List.mem_ofFn, id]; exact ⟨_, ⟨j, rfl⟩, by simp [h]⟩)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.dlookup_isSome.2 mem)
  rw [hr]; exact all _ (List.of_mem_dlookup hr)

end Sylvanite.Quantum
