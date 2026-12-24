import Graupel.Proof.Rejection.AdDefs

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad.Inter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} [Countable V]
variable {β : Type} [Fintype β] [DecidableEq β]

lemma prod_split (Φ : β → St ι J V → ℝ) (B0 : β) (sB : β → St ι J V) (s' : St ι J V) :
    ∏ B, Φ B (Function.update sB B0 s' B) = Φ B0 s' * ∏ B ∈ univ.erase B0, Φ B (sB B) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ B0), Function.update_self]
  congr 1
  exact prod_congr rfl fun B hB => by rw [Function.update_of_ne (ne_of_mem_erase hB)]

lemma prod_sub_le {κ : Type} [DecidableEq κ] (s : Finset κ) (a b : κ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, b i ≤ a i) :
    ∏ i ∈ s, a i - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (a i - b i) * ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk, sum_insert hk, erase_insert hk]
    have ha : ∀ i, 0 ≤ a i := fun i => (hb i).trans (hab i)
    have hsum : ∑ i ∈ s, (a i - b i) * ∏ j ∈ (insert k s).erase i, a j =
        a k * ∑ i ∈ s, (a i - b i) * ∏ j ∈ s.erase i, a j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [erase_insert_of_ne hik.symm, prod_insert (fun h => hk (mem_of_mem_erase h))]
      ring
    rw [hsum]
    have h1 : 0 ≤ ∏ i ∈ s, b i := prod_nonneg fun i _ => hb i
    have h2 : ∏ i ∈ s, b i ≤ ∏ i ∈ s, a i := prod_le_prod₀ (fun i _ => hb i) fun i _ => hab i
    have h3 : 0 ≤ ∑ i ∈ s, (a i - b i) * ∏ j ∈ s.erase i, a j :=
      sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (hab i)) (prod_nonneg fun j _ => ha j)
    nlinarith [hab k, hb k, ha k]

end Mldsa.LawG.Ad.Inter
