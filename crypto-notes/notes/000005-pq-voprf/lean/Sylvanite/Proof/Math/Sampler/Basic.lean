import Sylvanite.Spec.Lemmas.Math.Sampler.BasicMore
import Sylvanite.Spec.Sampler
import Sylvanite.Spec.Oracle
/-!
A sampler that reads `n` words depends on the first `n` words only, and on a stream of blocks on the first `B` blocks
when `n ≤ 17 * B`; `words n` is uniform.
-/
open PMF ENNReal
namespace Sylvanite

namespace Sampler
variable {α β γ : Type}

/-- The result depends on the first `n` words only. -/
theorem Reads.run_congr {p : Sampler α} {n} (h : Reads p n) {s s' : ℕ → Word}
    (hs : ∀ i < n, s i = s' i) : (p.run s).1 = (p.run s').1 := by
  induction h generalizing s s' with
  | pure a n => rfl
  | word k n _ ih =>
    simp only [run]
    rw [hs 0 (by omega)]
    exact ih _ fun i hi => hs _ (by omega)

/-- On a stream, the result depends on the first `B` blocks only. -/
theorem Reads.run_flat {p : Sampler α} {n B} (h : Reads p n) (hB : n ≤ 17 * B) (x : ℕ → Block) :
    (p.run (Hash.flat x)).1 = (p.run (Hash.flat (extend fun j : Fin B => x j))).1 := by
  refine h.run_congr fun i hi => ?_
  simp only [extend, Hash.flat]
  rw [dif_pos (by omega)]

/-- `words n` is uniform. -/
theorem dist_words (n) :
    (words n).dist = (uniformOfFintype (Fin n → Word)).map List.ofFn := by
  rw [← (reads_words n).uniform_run le_rfl]
  congr 1; funext w
  simp [run_words, extend]

end Sampler
end Sylvanite
