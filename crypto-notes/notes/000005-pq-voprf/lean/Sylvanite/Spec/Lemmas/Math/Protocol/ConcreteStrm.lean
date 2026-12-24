import Sylvanite.Spec.Concrete
import Sylvanite.Spec.Lemmas.Math.Sample.Words
/-! The first words of a uniform stream are uniform words. -/
namespace Sylvanite.Strm

theorem law_take {α : Type} {B n : ℕ} (h : n ≤ 17 * B) (f : List Word → α) :
    (law B fun s => f (s.take n)) = (Sample.words n).map f := by
  rw [← Sample.dist_words, ← (Sampler.reads_words n).uniform_run_blocks h, PMF.map_comp]
  congr 1; funext s
  simp only [Function.comp, Sampler.run_words, take, word]

end Sylvanite.Strm
