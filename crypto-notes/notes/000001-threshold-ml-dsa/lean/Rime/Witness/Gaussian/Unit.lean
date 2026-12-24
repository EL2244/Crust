import Rime.Witness.Controls.Varied
import Rime.Witness.Live.Text
namespace Rime.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Rime.Live Rime.Lemmas.Sampler
attribute [local irreducible] blk value zeroBits ofBits unitStr
theorem samp_unit_at (a b : ℕ) (w : Live.Even (a, 256) [] ∧ Live.Even (b, 256) [] ∧ 2 ^ 61 ≤ (blk a 256).thr.getD 1 0) :
    gaussianSample (a, 256) (b, 256) unitStr = some unit := by
  obtain ⟨⟨e₁, t₁, a₁⟩, ⟨e₂, t₂, a₂⟩, t⟩ := w
  have val : ∀ i < 64, ∀ g < 44, value (unitStr.bit i) (blk a 256) (blk b 256) g = (if i = 0 ∧ g = 0 then 1 else 0, false) := by
    intro i hi g hg
    have zero (x) (p : idxOf x g = 0) (h : hiOf x g = 1) : value x (blk a 256) (blk b 256) g = (0, false) := by
      by_cases k : g < 20
      · refine value_zero _ _ _ _ p h ?_ ?_ ?_ <;> rw [if_pos k]
        exacts [t₁, a₁, by rw [show (blk a 256).m = [] from e₁]; rfl]
      · refine value_zero _ _ _ _ p h ?_ ?_ ?_ <;> rw [if_neg k]
        exacts [t₂, a₂, by rw [show (blk b 256).m = [] from e₂]; rfl]
    rw [unit_bit i hi]
    by_cases k : i = 0
    · by_cases l : g = 0
      · subst l; rw [if_pos k, if_pos ⟨k, rfl⟩]; exact value_unit e₁ t
      · rw [if_pos k, if_neg fun q => l q.2]; exact zero _ ((unit_bits g hg).1.trans (if_neg l)) (unit_bits g hg).2.1
    · rw [if_neg k, if_neg fun q => k q.1]; exact zero _ (flat₀ g hg).1 (flat₀ g hg).2.1
  unfold gaussianSample
  generalize blk a 256 = B₁ at val ⊢; generalize blk b 256 = B₂ at val ⊢; generalize unitStr.bit = X at val ⊢
  have tie : (sampleVec X B₁ B₂).2 = false := List.any_eq_false.2 fun i hi => by
    rw [ties, List.filter_eq_nil_iff.2 fun g hg => by rw [val i (List.mem_range.1 hi) g (List.mem_range.1 hg)]; simp]
    decide
  have get : ∀ k < 2816, (sampleVec X B₁ B₂).1.getD k 0 = if k = 0 then 1 else 0 := fun k hk => by
    unfold sampleVec
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
      val _ (by omega) _ (by omega)]
    exact if_congr (by omega) rfl rfl
  generalize sampleVec X B₁ B₂ = r at tie get ⊢
  simp only [tie, Bool.false_eq_true, if_false]
  refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;> have := k.2
  · exact get _ (by omega)
  · exact (get _ (by omega)).trans (if_neg (by omega))
def pieceWidths : List (ℕ × ℕ) := [(14689, 557), (13998, 552), (13852, 552), (13994, 571), (14270, 557), (14109, 588),
  (16377, 599), (14052, 557), (14306, 581)]
set_option maxRecDepth 100000
theorem wide₀ : Live.Even (14689, 256) [] ∧ Live.Even (557, 256) [] ∧ 2 ^ 61 ≤ (blk 14689 256).thr.getD 1 0 := by decide +kernel
theorem wide₁ : Live.Even (13998, 256) [] ∧ Live.Even (552, 256) [] ∧ 2 ^ 61 ≤ (blk 13998 256).thr.getD 1 0 := by decide +kernel
theorem wide₂ : Live.Even (13852, 256) [] ∧ Live.Even (552, 256) [] ∧ 2 ^ 61 ≤ (blk 13852 256).thr.getD 1 0 := by decide +kernel
theorem wide₃ : Live.Even (13994, 256) [] ∧ Live.Even (571, 256) [] ∧ 2 ^ 61 ≤ (blk 13994 256).thr.getD 1 0 := by decide +kernel
theorem wide₄ : Live.Even (14270, 256) [] ∧ Live.Even (557, 256) [] ∧ 2 ^ 61 ≤ (blk 14270 256).thr.getD 1 0 := by decide +kernel
theorem wide₅ : Live.Even (14109, 256) [] ∧ Live.Even (588, 256) [] ∧ 2 ^ 61 ≤ (blk 14109 256).thr.getD 1 0 := by decide +kernel
theorem wide₆ : Live.Even (16377, 256) [] ∧ Live.Even (599, 256) [] ∧ 2 ^ 61 ≤ (blk 16377 256).thr.getD 1 0 := by decide +kernel
theorem wide₇ : Live.Even (14052, 256) [] ∧ Live.Even (557, 256) [] ∧ 2 ^ 61 ≤ (blk 14052 256).thr.getD 1 0 := by decide +kernel
theorem wide₈ : Live.Even (14306, 256) [] ∧ Live.Even (581, 256) [] ∧ 2 ^ 61 ≤ (blk 14306 256).thr.getD 1 0 := by decide +kernel
theorem wide_all : ∀ v ∈ pieceWidths, Live.Even (v.1, 256) [] ∧ Live.Even (v.2, 256) [] ∧ 2 ^ 61 ≤ (blk v.1 256).thr.getD 1 0 := by
  simp only [pieceWidths, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨wide₀, wide₁, wide₂, wide₃, wide₄, wide₅, wide₆, wide₇, wide₈⟩
theorem unit_rows : ∀ ρ ∈ rows, ρ.dist = .uniform ∨ (ρ.vp1, ρ.vp2) ∈ pieceWidths := by decide +kernel
end Rime.Witness.Controls
