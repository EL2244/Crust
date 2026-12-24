import Rime.Proof.Figures.Defs
open Common
namespace Rime.Constants
open Classical Finset
open scoped ENNReal
variable {α β ι : Type}
theorem avg_bind (p : PMF α) (k : α → PMF β) (F : β → ℝ≥0∞) : avg (p.bind k) F = avg p fun x => avg (k x) F := by
  simp only [avg, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem avg_pure (a : α) (F : α → ℝ≥0∞) : avg (PMF.pure a) F = F a := by
  rw [avg, tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]; simp
theorem avg_map (p : PMF α) (f : α → β) (F : β → ℝ≥0∞) : avg (p.map f) F = avg p fun x => F (f x) := by
  rw [PMF.map, avg_bind]; simp only [Function.comp, avg_pure]
theorem avg_mono {p : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ x, F x ≤ F' x) : avg p F ≤ avg p F' :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x) _
theorem avg_add (p : PMF α) (F F' : α → ℝ≥0∞) : avg p (fun x => F x + F' x) = avg p F + avg p F' := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem avg_sum (p : PMF α) (s : Finset ι) (F : ι → α → ℝ≥0∞) : avg p (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, avg p (F i) := by
  simp only [avg, mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem avg_one (p : PMF α) : avg p (fun _ => 1) = 1 := by simp [avg]
theorem chance_eq (p : PMF α) (E : α → Prop) : chance p E = avg p fun x => if E x then 1 else 0 := by
  rw [chance, PMF.toOuterMeasure_apply, avg]
  exact tsum_congr fun x => by by_cases h : E x <;> simp [Set.indicator, h]
theorem chance_map (p : PMF α) (f : α → β) (E : β → Prop) : chance (p.map f) E = chance p fun x => E (f x) := by
  rw [chance_eq, chance_eq, avg_map]
theorem chance_add_not (p : PMF α) (E : α → Prop) : chance p E + chance p (¬ E ·) = 1 := by
  rw [chance_eq, chance_eq, ← avg_add]
  exact (congrArg (avg p) (funext fun x => by by_cases h : E x <;> simp [h])).trans (avg_one p)
theorem avg_unif [Fintype α] [Nonempty α] (F : α → ℝ≥0∞) : avg (unif α) F = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ x, F x := by
  simp only [avg, PMF.uniformOfFintype_apply, tsum_fintype, mul_sum]
theorem chance_unif [Fintype α] [Nonempty α] (E : α → Prop) :
    chance (unif α) E = .ofReal (#{x | E x} / Fintype.card α) := by
  have h : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [chance_eq, avg_unif, ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, sum_boole,
    ENNReal.div_eq_inv_mul]
theorem avg_prod [Fintype ι] [Fintype β] [Nonempty β] [DecidableEq ι] [Fintype (ι → β)] (F : ι → β → ℝ≥0∞) :
    avg (unif (ι → β)) (fun x => ∏ i, F i (x i)) = ∏ i, avg (unif β) (F i) := by
  simp only [avg_unif, prod_mul_distrib, prod_const, card_univ]
  rw [prod_univ_sum, ← ENNReal.inv_pow, ← Nat.cast_pow, ← Fintype.card_fun]
  congr!
  ext; simp
theorem avg_coord [Fintype ι] [Fintype β] [Nonempty β] [DecidableEq ι] [Fintype (ι → β)] (j : ι) (F : β → ℝ≥0∞) :
    avg (unif (ι → β)) (fun x => F (x j)) = avg (unif β) F := by
  have := avg_prod (ι := ι) (fun i b => if i = j then F b else 1)
  simp only [prod_ite_eq', mem_univ, if_true] at this
  rw [this, prod_eq_single j (fun i _ h => by simp [h, avg_one]) (by simp)]
  simp
end Rime.Constants
