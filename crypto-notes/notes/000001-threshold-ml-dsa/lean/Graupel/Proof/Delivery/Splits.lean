import Graupel.Proof.Delivery.IdealSpec
import Graupel.Proof.Delivery.SplitsLaw
import Graupel.Proof.Signer.EBaseEachLaw
open Moulin.Base
/-! # Graupel: in the generator's ideal game, the passes of the blocks and the rest of the draw are independent -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open Common (mean)
open scoped ENNReal
variable {E : Evaluator}

/-- The blocks of the batch pass on their streams. -/
def passesAll (E : Evaluator) (t : Task) (blocks : Fin 8 → Streams × PlainBlock) : Prop :=
  ∀ k : Fin 8, k.val ≤ t.extra.val → E.passes (E.eval anyTable (blocks k).1)
/-- The chance, over the draws after the blocks, that the block b gives a good attempt a. -/
def goodRest (t : Task) (a : Attempt) (b : PlainBlock) : ℝ≥0∞ :=
  mean testedKey fun s => mean (roundedGamma (gammaCentre s)) fun Γ => mean (unif Mat) fun A => mean challengeDraw fun pick =>
    mean (unif (Party → Use.Coins .wideNoise)) fun u => mean (unif (Party → Use.Coins .narrowNoise)) fun u' =>
      mean (unif (Party → Vec 6 Fq)) fun P => if (∃ jc ∈ pick, (let r := rejectionTest b a.position jc.2 s Γ; r.2 (rangeOf r.1)) ∧
        (responseClear t.signers A s (sharesClear t.signers (nonce b a.position) u u') P jc.1 jc.2).Fits) then 1 else 0
/-- The block of attempt a. -/
def home (a : Attempt) : Fin 8 := ⟨a.val / 7, by omega⟩
theorem lawBy_toGenerator (t : Task) (a : Attempt) : lawBy (fun _ => idealAnswer) (toGenerator (E := E) t a) true =
    mean (each 8 fun _ => idealAnswer) fun bl => (if passesAll E t bl then 1 else 0) * goodRest t a (bl (home a)).2 := by
  rw [← mean_point']
  simp only [toGenerator, lawBy_bind, lawBy_each, lawBy_call, lawBy_sample, lawBy_pure, mean_bind'', mean_pure'']
  refine mean_congr' _ fun bl _ => ?_
  by_cases hA : passesAll E t bl
  · have hA' : ∀ k : Fin 8, k.val ≤ t.extra.val → E.passes (E.eval anyTable (bl k).1) := hA
    simp only [hA, if_true, one_mul, decide_eq_true_eq, goodRest, home, eq_true hA', true_and]
    congr!
  · have hA' : ¬ ∀ k : Fin 8, k.val ≤ t.extra.val → E.passes (E.eval anyTable (bl k).1) := hA
    simp only [hA, if_false, zero_mul, eq_false hA', false_and, decide_false, Bool.false_eq_true, mean_const']
/-- The law of one block in the ideal game. -/
def blockLaw : PMF PlainBlock := (unif Residues).map fun φ j t π => stepMaps π (φ j t π)
theorem outer_eq_mean {α : Type} (p : PMF α) (P : α → Prop) : p.toOuterMeasure {x | P x} = mean p fun x => if P x then 1 else 0 := by
  rw [PMF.toOuterMeasure_apply]; unfold mean
  refine tsum_congr fun x => ?_
  by_cases h : P x <;> simp [Set.indicator, h]
theorem mean_goodRest (t : Task) (a : Attempt) :
    mean blockLaw (goodRest t a) = drawLaw.toOuterMeasure {d | Good t.signers a.position d} := by
  rw [outer_eq_mean]
  unfold drawLaw blockLaw
  simp only [mean_bind''', mean_pure''', mean_bind'', mean_pure'', mean_map'', goodRest, Good,
    Draw.Accepted, Draw.response, plainBlock]
  unfold plainBlock
  congr!
  all_goals funext x y; split_ifs with h <;> simp only [h, if_true, if_false, not_false_eq_true]
/-- The mean of a product of a function of the streams and a function of the block, in one answer of the ideal game. -/
theorem mean_idealAnswer (f : Streams → ℝ≥0∞) (g : PlainBlock → ℝ≥0∞) :
    mean idealAnswer (fun x => f x.1 * g x.2) = mean (unif Streams) f * mean blockLaw g := by
  have h (M : ℝ≥0∞) : (mean (unif Streams) fun α => f α * M) = mean (unif Streams) f * M := by
    rw [show (fun α => f α * M) = fun α => M * f α from funext fun _ => mul_comm _ _, mean_mul', mul_comm]
  unfold idealAnswer blockLaw
  simp only [mean_bind'', mean_map'', mean_mul']
  exact h _
theorem card_upto (e : Fin 8) : (univ.filter fun i : Fin 8 => i.val ≤ e.val).card = e.val + 1 := by
  revert e; decide
/-- The blocks pass independently, each with chance at least p, and the block of attempt a is independent of the streams. -/
theorem mean_each_passes {p : ℝ} (t : Task) (a : Attempt)
    (hp : ∀ T, ENNReal.ofReal p ≤ (unif Streams).toOuterMeasure {α | E.passes (E.eval T α)}) (g : PlainBlock → ℝ≥0∞) :
    ENNReal.ofReal p ^ (t.extra.val + 1) * mean blockLaw g ≤
      mean (each 8 fun _ => idealAnswer) fun bl => (if passesAll E t bl then 1 else 0) * g (bl (home a)).2 := by
  let c (i : Fin 8) (α : Streams) : ℝ≥0∞ := if i.val ≤ t.extra.val then (if E.passes (E.eval anyTable α) then 1 else 0) else 1
  let d (i : Fin 8) (b : PlainBlock) : ℝ≥0∞ := if i = home a then g b else 1
  have point (bl : Fin 8 → Streams × PlainBlock) :
      (if passesAll E t bl then 1 else 0) * g (bl (home a)).2 = ∏ i, c i (bl i).1 * d i (bl i).2 := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · have e (i : Fin 8) : c i (bl i).1 = if (i.val ≤ t.extra.val → E.passes (E.eval anyTable (bl i).1)) then 1 else 0 := by
        by_cases h : i.val ≤ t.extra.val
        · simp only [c, h, if_true, true_implies]
        · simp only [c, h, if_false, false_implies, if_true]
      simp only [e]
      rw [Finset.prod_boole]
      simp only [Finset.mem_univ, true_implies]
      unfold passesAll
      congr!
    · simp [d]
  rw [mean_congr' _ fun bl _ => point bl]
  rw [show (mean (each 8 fun _ => idealAnswer) fun bl => ∏ i, c i (bl i).1 * d i (bl i).2) =
      ∏ i, (mean (unif Streams) (c i) * mean blockLaw (d i)) from
    (Four.Base.mean_each_prod (fun _ => idealAnswer) (fun i x => c i x.1 * d i x.2)).trans
      (Finset.prod_congr rfl fun i _ => mean_idealAnswer (c i) (d i))]
  have lower (i : Fin 8) : (if i.val ≤ t.extra.val then ENNReal.ofReal p else 1) * (if i = home a then mean blockLaw g else 1) ≤
      mean (unif Streams) (c i) * mean blockLaw (d i) := by
    gcongr
    · by_cases h : i.val ≤ t.extra.val
      · simp only [c, h, if_true]
        rw [← outer_eq_mean]; exact hp anyTable
      · simp only [c, if_neg h, mean_const', le_refl]
    · by_cases h : i = home a
      · simp [d, h]
      · simp [d, h, mean_const']
  refine le_trans (le_of_eq ?_) (Finset.prod_le_prod' fun i _ => lower i)
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, card_upto,
    Finset.prod_ite_eq' Finset.univ (home a), if_pos (Finset.mem_univ _)]
/-- In the generator's ideal game, the chance of the reduction is at least p ^ b times the chance of a good draw. -/
theorem splits : Splits := by
  intro E t p a _ hst
  obtain ⟨hp0, -, hp⟩ := hst
  rw [genIdeal_eq]
  have key : ENNReal.ofReal p ^ (t.extra.val + 1) * drawLaw.toOuterMeasure {d | Good t.signers a.position d} ≤
      lawBy (fun _ => idealAnswer) (toGenerator (E := E) t a) true := by
    rw [lawBy_toGenerator, ← mean_goodRest]; exact mean_each_passes t a hp _
  unfold chance
  rw [show p ^ (t.extra.val + 1) * (drawLaw.toOuterMeasure {d | Good t.signers a.position d}).toReal =
      (ENNReal.ofReal p ^ (t.extra.val + 1) * drawLaw.toOuterMeasure {d | Good t.signers a.position d}).toReal by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp0]]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) key
end Graupel.Luck.Ideal
