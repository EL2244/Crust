import Refine.Gauss.Statement
import Rime.Proof.Lemmas.Sampler.WAllMain
/-! # Facts on ladders, and the size of a value -/
namespace Refine.Gauss
open Rime.Lemmas.Sampler

theorem map_range_getD {α : Type} (f : ℕ → α) (d : α) {n k : ℕ} (h : k < n) : ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
theorem ladderJ_eq {num den j : ℕ} (hj : j < 64) (h : num ≤ 496 * 4 ^ j * den) (lo : ∀ i < j, 496 * 4 ^ i * den < num) :
    ladderJ num den = j := by
  have : (List.range 64).find? (fun j => decide (num ≤ 496 * 4 ^ j * den)) = some j := by
    rw [List.find?_range_eq_some]
    exact ⟨by simpa using h, by simpa using hj, fun i hi => by simpa using lo i hi⟩
  rw [ladderJ, this]; rfl
theorem ladderJ_le {v : ℕ × ℕ} (h : Allowed v) : ladderJ v.1 v.2 ≤ 12 := by
  have e : ∃ j, v.1 ≤ 496 * 4 ^ j * v.2 := ⟨12, h.2.2⟩
  have hle : Nat.find e ≤ 12 := Nat.find_min' e h.2.2
  rw [ladderJ_eq (j := Nat.find e) (by omega) (Nat.find_spec e) fun i hi => not_le.1 (Nat.find_min e hi)]
  exact hle
theorem levelBits_eq {num den l k : ℕ} (hk : k < 11) (h : theta (4 + k) * (4 ^ l + 2) * den ≤ num)
    (lo : ∀ i < k, num < theta (4 + i) * (4 ^ l + 2) * den) : levelBits num den l = 4 + k := by
  have : (List.range' 4 11).find? (fun m => decide (theta m * (4 ^ l + 2) * den ≤ num)) = some (4 + k) := by
    rw [List.find?_range'_eq_some]
    refine ⟨by simpa using h, by simp; omega, fun i h1 h2 => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    simpa using lo i (by omega)
  rw [levelBits, this]; rfl
theorem ladder_len (num den : ℕ) : (ladder num den).length = ladderJ num den := by
  have : ((List.range (ladderJ num den)).map (levelBits num den)).length = ladderJ num den := by simp
  unfold ladder; split <;> rename_i e <;> rw [e] at this <;> simpa using this
theorem ladder_getD (num den l : ℕ) : (ladder num den).getD l 0 = if l < ladderJ num den then
    levelBits num den l + (if l = 0 then levelBits num den l % 2 else 0) else 0 := by
  have out : ∀ l, ¬ l < ladderJ num den → (ladder num den).getD l 0 = 0 := fun l h =>
    List.getD_eq_default _ _ (by rw [ladder_len]; omega)
  by_cases h : l < ladderJ num den
  swap
  · rw [out l h, if_neg h]
  have e := map_range_getD (levelBits num den) 0 h
  rw [if_pos h, ← e]
  unfold ladder
  generalize (List.range (ladderJ num den)).map (levelBits num den) = m
  cases m <;> cases l <;> simp
theorem ladder_small (num den l : ℕ) : (ladder num den).getD l 0 ≤ 14 := WAll.ladder_le num den l
theorem range_sum (f : ℕ → ℤ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := list_range_sum f n
/-- The largest sum of a ladder of at most 12 levels with at most 14 bits each. -/
theorem most_le {m : List ℕ} (few : m.length ≤ 12) (small : ∀ l, m.getD l 0 ≤ 14) :
    ∑ l ∈ Finset.range m.length, (m.getD l 0 : ℤ) * 2 ^ l ≤ 57330 :=
  calc _ ≤ ∑ l ∈ Finset.range m.length, (14 : ℤ) * 2 ^ l :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (by exact_mod_cast small l) (by positivity)
    _ ≤ ∑ l ∈ Finset.range 12, (14 : ℤ) * 2 ^ l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 few) fun _ _ _ => by positivity
    _ = 57330 := by decide
theorem half_div (m : List ℕ) : half m = (∑ l ∈ Finset.range m.length, (m.getD l 0 : ℤ) * 2 ^ l) / 2 := by
  rw [half, range_sum, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
theorem half_le {m : List ℕ} (few : m.length ≤ 12) (small : ∀ l, m.getD l 0 ≤ 14) : 0 ≤ half m ∧ half m ≤ 28665 := by
  have := most_le few small
  have : 0 ≤ ∑ l ∈ Finset.range m.length, (m.getD l 0 : ℤ) * 2 ^ l := Finset.sum_nonneg fun _ _ => by positivity
  rw [half_div]; omega
theorem ladSum_bound {m : List ℕ} (few : m.length ≤ 12) (small : ∀ l, m.getD l 0 ≤ 14) (bit : ℕ → Bool) :
    0 ≤ ladSum m bit ∧ ladSum m bit ≤ 57330 := by
  refine ⟨ladSum_nonneg m bit, (ladSum_le m bit).trans ?_⟩
  have := most_le few small
  rwa [← range_sum] at this
theorem bound_lt {v : ℕ × ℕ} (h : Allowed v) : bound v.1 v.2 < 2 ^ 21 := by
  have few : (ladder v.1 v.2).length ≤ 12 := by rw [ladder_len]; exact ladderJ_le h
  have := half_le few (ladder_small v.1 v.2)
  have p : (2 : ℤ) ^ (ladder v.1 v.2).length ≤ 2 ^ 12 := pow_le_pow_right₀ (by decide) few
  have q : ((min 255 (Nat.sqrt (144 * v.1 / (4 ^ (ladder v.1 v.2).length * v.2))) : ℕ) : ℤ) ≤ 255 := by
    exact_mod_cast min_le_left _ _
  have := mul_le_mul p q (by positivity) (by positivity)
  unfold bound; dsimp only; omega
/-- A value lies within the bound of its variance. -/
theorem lane_le {v : ℕ × ℕ} (h : Allowed v) (L : ℕ) (X : ℕ → Bool) (g : ℕ) (rung : ℕ → Bool) :
    |lane L X (blk v.1 v.2) g rung| ≤ bound v.1 v.2 := by
  obtain ⟨num, den⟩ := v
  obtain ⟨thr, al, ht, _, _, hrange, _, hpos⟩ := alias_exact _ (WAll.weightsOK_all num den h.1 h.2.1 h.2.2)
  have hblk : blk num den = ⟨ladder num den, thr, al⟩ := by unfold blk; rw [ht]; rfl
  unfold lane
  dsimp only
  rw [hblk]
  dsimp only
  set m := ladder num den with hm
  set cut := min 255 (Nat.sqrt (144 * num / (4 ^ m.length * den)))
  have hidx : index L X g < 256 := bitsNat_lt X _ 8
  have hmag : magOf ⟨m, thr, al⟩ (index L X g) (high L X g) (low L X g) ≤ cut := by
    unfold magOf
    dsimp only
    split_ifs with hlt
    · exact le_cut_of_pos num den _ h.1 hidx ((hpos _ hidx).1 (lt_of_le_of_lt (Nat.cast_nonneg _) hlt))
    · exact le_cut_of_pos num den _ h.1 (hrange _ hidx).2.2 ((hpos _ hidx).2 (hrange _ hidx).2.1)
  have hL0 := ladSum_nonneg m rung
  have hL1 := ladSum_le m rung
  have hh := half_eq m (ladder_even num den)
  have hsgn : |(1 : ℤ) - 2 * (if X (8 * L + g) then 1 else 0)| = 1 := by split_ifs <;> norm_num
  unfold bound
  rw [← hm]
  have hZ : ((magOf ⟨m, thr, al⟩ (index L X g) (high L X g) (low L X g) : ℕ) : ℤ) ≤ (cut : ℤ) := by exact_mod_cast hmag
  have h2 : (0 : ℤ) < 2 ^ m.length := by positivity
  rw [add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, hsgn, mul_one, abs_mul, abs_of_pos h2, abs_of_nonneg (Nat.cast_nonneg _)]
  refine add_le_add (mul_le_mul_of_nonneg_left hZ h2.le) ?_
  rw [abs_le]; constructor <;> linarith
end Refine.Gauss
