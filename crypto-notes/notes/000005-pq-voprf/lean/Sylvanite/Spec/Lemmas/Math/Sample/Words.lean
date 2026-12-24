import Sylvanite.Spec.Lemmas.Math.Sample.Pool
import Sylvanite.Spec.Sampler
import Sylvanite.Spec.Lemmas.Eqns.Spec.Sampler
/-! The coin words of the samplers are the words that a `Sampler` program reads. -/
namespace Sylvanite.Sample

theorem dist_bind_pure {α β : Type} (p : Sampler α) (f : α → β) :
    (p.bind fun a => .pure (f a)).dist = p.dist.map f := by
  induction p with
  | pure a => simp [Sampler.bind, Sampler.dist, PMF.pure_map]
  | word k ih => simp [Sampler.bind, Sampler.dist, PMF.map_bind, ih]

theorem dist_words (n : ℕ) : (Sampler.words n).dist = words n := by
  induction n with
  | zero => simp [Sampler.words, Sampler.dist]
  | succ n ih => simp only [Sampler.words, Sampler.dist, words_succ, ← ih, ← dist_bind_pure]

end Sylvanite.Sample
