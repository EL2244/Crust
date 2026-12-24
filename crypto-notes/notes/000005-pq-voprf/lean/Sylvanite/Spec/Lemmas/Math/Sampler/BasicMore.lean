import Sylvanite.Spec.Math.Sampler.Basic
/-!
A sampler reading at most n words, run on M ≥ n independent uniform words or on B uniform blocks flattened to words
(17B ≥ n), has output law `p.dist`.
-/
open PMF ENNReal
namespace Sylvanite

namespace Sampler
variable {α : Type}
/-- On `M ≥ n` independent uniform words, a program that reads at most `n` has law `dist`. -/
theorem Reads.uniform_run {p : Sampler α} {n M} (h : Reads p n) (hM : n ≤ M) :
    (uniformOfFintype (Fin M → Word)).map (fun w => (p.run (extend w)).1) = p.dist := by
  induction h generalizing M with
  | pure a n => exact map_const _ _
  | word k n _ ih =>
    obtain ⟨M, rfl⟩ : ∃ m', M = m' + 1 := ⟨M - 1, by omega⟩
    rw [uniform_fin_succ, map_bind, dist]
    congr 1; funext a
    rw [map_comp, ← ih a (M := M) (by omega)]
    congr 1; funext r
    simp only [Function.comp, run]
    have e0 : extend (Fin.cons a r : Fin (M + 1) → Word) 0 = a := by simp [extend]
    have e1 : (fun i => extend (Fin.cons a r : Fin (M + 1) → Word) (i + 1)) = extend r := by
      funext i
      simp only [extend, Nat.add_lt_add_iff_right]
      split
      · exact Fin.cons_succ (α := fun _ => Word) a r ⟨i, _⟩
      · rfl
    rw [e0, e1]

theorem extend_blocksEquiv {B} (x : Fin B → Block) :
    extend (blocksEquiv B x) = Hash.flat (extend x) := by
  funext i
  simp only [extend, Hash.flat]
  by_cases h : i < B * 17
  · rw [dif_pos h, dif_pos (by omega)]; rfl
  · rw [dif_neg h, dif_neg (by omega)]; rfl

/-- The same on `B` independent uniform blocks, read as a stream. -/
theorem Reads.uniform_run_blocks {p : Sampler α} {n B} (h : Reads p n) (hB : n ≤ 17 * B) :
    (uniformOfFintype (Fin B → Block)).map (fun x => (p.run (Hash.flat (extend x))).1) = p.dist := by
  rw [← h.uniform_run (M := B * 17) (by omega), ← uniform_map_equiv (blocksEquiv B), map_comp]
  simp only [← extend_blocksEquiv]; rfl

end Sampler
end Sylvanite
