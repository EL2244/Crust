import Refine.MoulinMajorityFull.Proof.ClaimSpec
import MoulinMajority.Proof.Combined.WatchShort
open Common MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof
open scoped ENNReal

theorem fold_counter (f : ℕ → ℤ) (l : List (Fin 256)) (s : (ℕ → ℤ) × ℕ) :
    (l.foldl (place f) s).2 = l.foldl (fun i j => if i < 256 ∧ j.val ≤ i then i + 1 else i) s.2 := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    unfold place
    split_ifs <;> rfl

theorem short_one {o : Out} (h : Short o) : MoulinMajority.OnBytes.Short o := by
  let f (i : ℕ) : ℤ := if (o (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) then -1 else 1
  have hf (i) : f i ≠ 0 := by simp only [f]; split_ifs <;> norm_num
  have d : (List.ofFn o).drop 8 = List.ofFn (tailOf o) := drop_ofFn (by norm_num) o
  obtain ⟨⟨-, -, -, a4⟩, -⟩ := fold_filled hf (List.ofFn (tailOf o)) (s := (fun _ => 0, 207))
    ⟨le_rfl, by norm_num, fun _ _ => rfl, by simp⟩
  have e (k : Fin 256) : sampleInBall o k = ((List.ofFn (tailOf o)).foldl (place f) (fun _ => 0, 207)).1 k := by
    unfold sampleInBall; rw [d]; generalize List.ofFn (tailOf o) = l; rfl
  have c := fold_counter f (List.ofFn (tailOf o)) (fun _ => 0, 207)
  unfold Short at h
  rw [d, ← c] at h
  generalize (List.ofFn (tailOf o)).foldl (place f) (fun _ => 0, 207) = s at *
  have w : #{i | sampleInBall o i ≠ 0} = #{n ∈ range 256 | s.1 n ≠ 0} := by
    simp only [e]
    rw [← card_map Fin.valEmbedding]; congr 1; ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ ⟨i.2, hi⟩, fun ⟨l, hn⟩ => ⟨⟨n, l⟩, hn, rfl⟩⟩
  unfold MoulinMajority.OnBytes.Short
  rw [w]
  omega

theorem ballChance_le310 : ballChance ≤ 1 / 2 ^ 310 := by
  have m : (PMF.uniformOfFintype Out).toOuterMeasure {o | Short o} ≤ .ofReal (1 / 2 ^ 310) :=
    ((PMF.uniformOfFintype Out).toOuterMeasure.mono fun o h => short_one h).trans short_rare
  have e : ballChance = ((PMF.uniformOfFintype Out).toOuterMeasure {o | Short o}).toReal := rfl
  rw [e]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) m
end Refine.MoulinMajorityFull
