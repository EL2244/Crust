import Rime.Proof.Lemmas.Sampler.Alias
import Rime.Proof.Lemmas.Sampler.Bound

namespace Rime.Lemmas.Sampler

theorem exact_facts (num den : ℕ) (hden : 0 < den) (h : WeightsOK (weights num den)) :
    AliasExact (weights num den) ∧ MagLaw (blk num den) (weights num den) ∧
      ValueLaw (blk num den) (weights num den) ∧ BoundHolds num den := by
  have hA := alias_exact _ h
  obtain ⟨thr, al, ht, -, -, hb, -, -⟩ := hA
  refine ⟨alias_exact _ h, mag_law_blk num den h, ?_, bound_holds num den hden (alias_exact _ h)⟩
  refine value_law _ _ (mag_law_blk num den h) (fun i hi => ?_)
  have : (blk num den).al = al := by unfold blk; dsimp only; rw [ht, Option.getD_some]
  rw [this]
  exact (hb i hi).2.2

end Rime.Lemmas.Sampler
