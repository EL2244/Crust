import Gyre.Async.Statement.Circuit.Maps
import Gyre.Async.Statement.Circuit.Replay
open Common

noncomputable section
namespace Gyre.Async.Arith
namespace Forms

variable {S : Type} [AddCommGroup S] [Module Fq S] {α : Type}

theorem exists_true_run [One S] {β : Type} (φ : S →ₗ[Fq] Fq) {ψ : α → β} (H : Bytes → Out) (sup : ℕ → S)
    {c : Circ S α} {c' : Circ Fq β} (hI : Image φ ψ c c') (u : ℕ) :
    ∃ ans a, Consistent φ H sup c u ans ∧ ends H sup c u ans = some a := by
  induction hI generalizing u with
  | ret a => exact ⟨[], a, fun j hj => absurd hj (by simp), rfl⟩
  | @fresh n k k' _ ih =>
    obtain ⟨ans, a, h, he⟩ := ih (fun i => sup (u + i)) (u + n)
    exact ⟨ans, a, fun j hj => by simpa [opens] using h j hj, by simpa [ends] using he⟩
  | @hash x k k' _ ih =>
    obtain ⟨ans, a, h, he⟩ := ih (H x) u
    exact ⟨ans, a, fun j hj => by simpa [opens] using h j hj, by simpa [ends] using he⟩
  | @reveal n v k k' _ ih =>
    obtain ⟨ans, a, h, he⟩ := ih (φ ∘ v) u
    refine ⟨List.ofFn (φ ∘ v) :: ans, a, fun j hj => ?_, by simp only [ends, getD_ofFn]; exact he⟩
    cases j with
    | zero => exact ⟨.reveal n v, by simp [opens], by simp [value]⟩
    | succ j =>
      obtain ⟨op, hop, hv⟩ := h j (by simpa using hj)
      refine ⟨op, ?_, by simpa using hv⟩
      simp only [opens, List.take_succ_cons, getD_ofFn, List.getElem?_cons_succ]
      exact hop
  | @multiply n x y l k k' _ ih =>
    obtain ⟨ans, a, h, he⟩ := ih ((φ ∘ x) * (φ ∘ y) - φ ∘ l) u
    refine ⟨List.ofFn ((φ ∘ x) * (φ ∘ y) - φ ∘ l) :: ans, a, fun j hj => ?_, by simp only [ends, getD_ofFn]; exact he⟩
    cases j with
    | zero => exact ⟨.multiply n x y l, by simp [opens], by simp [value]⟩
    | succ j =>
      obtain ⟨op, hop, hv⟩ := h j (by simpa using hj)
      refine ⟨op, ?_, by simpa using hv⟩
      simp only [opens, List.take_succ_cons, getD_ofFn, List.getElem?_cons_succ]
      exact hop

end Forms
end Gyre.Async.Arith
