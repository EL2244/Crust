import Ogive.Proof.Plan.Grid
import Rime.Proof.Figures.SampMask
import Rime.Proof.Lemmas.Sampler.WAllMain
/-! # One lane of Sample: its masses and its size -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Function Common
open Rime.Lemmas.Sampler

theorem laneMass : LaneMass := fun T y => by
  refine (Rime.Constants.map_eq_count _ y _ fun _ => Iff.rfl).trans (congrArg _ ?_)
  unfold PV valCount
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
  push_cast; ring

/-- The size of a value, for each index, sign, threshold word and bits of the ladder. -/
theorem value_le {num den : ℕ} (h0 : 0 < den) (h1 : den ≤ 4 * num) (h2 : num ≤ 496 * 4 ^ 12 * den) {i : ℕ} (hi : i < 256) (a b : ℕ) (s : Bool)
    (lad : ℕ → Bool) : |2 ^ (blk num den).m.length * (magOf (blk num den) i a b : ℤ) * (1 - 2 * if s then 1 else 0) +
      ladSum (blk num den).m lad - Rime.Lemmas.Sampler.half (blk num den).m| ≤ bound num den := by
  obtain ⟨thr, al, ht, _, _, range, _, pos⟩ := (WAll.exact_all num den h0 h1 h2).1
  have e : blk num den = ⟨ladder num den, thr, al⟩ := by unfold blk; rw [ht]; rfl
  rw [e]
  have mag : magOf ⟨ladder num den, thr, al⟩ i a b ≤ min 255 (Nat.sqrt (144 * num / (4 ^ (ladder num den).length * den))) := by
    unfold magOf
    dsimp only
    split_ifs with l
    · exact le_cut_of_pos num den _ h0 hi ((pos _ hi).1 ((Nat.cast_nonneg _).trans_lt l))
    · exact le_cut_of_pos num den _ h0 (range _ hi).2.2 ((pos _ hi).2 (range _ hi).2.1)
  have l0 := ladSum_nonneg (ladder num den) lad
  have l1 := ladSum_le (ladder num den) lad
  have hh := half_eq _ (ladder_even num den)
  have sign : |(1 : ℤ) - 2 * (if s then 1 else 0)| = 1 := by split_ifs <;> norm_num
  rw [add_sub_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩))
  rw [abs_mul, sign, mul_one, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast mag) (by positivity)

theorem laneSize : LaneSize := fun _ _ h0 h1 h2 _ X _ => value_le h0 h1 h2 (bitsNat_lt X _ 8) _ _ _ _

theorem bound_pad : bound (2 ^ 31) 1 ≤ 584763 := by decide +kernel

theorem joined_le {a b c d : ℤ} (ha : |a| ≤ 584763) (hb : |b| ≤ 584763) (hc : |c| ≤ 584763) (hd : |d| ≤ 584763) :
    |a + 2 ^ 14 * b + 2 ^ 28 * c + 2 ^ 42 * d| ≤ padMax := by
  rw [abs_le] at *
  unfold padMax
  omega

theorem lane_le {y : ℤ} (h : y ∈ (lane padTable).support) : |y| ≤ 584763 := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact (value_le (num := 2 ^ 31) one_pos (by norm_num) (by norm_num) ω.1.2 _ _ _ _).trans bound_pad

theorem freeSize : FreeSize := fun g h => by
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  have l (i) : |x i| ≤ 584763 := lane_le fun z => hx (by rw [each_apply]; exact prod_eq_zero (mem_univ i) z)
  exact joined_le (l 0) (l 1) (l 2) (l 3)

theorem le_lt {n : ℕ} (x : Rime.B n) : Rime.le x < 256 ^ n := by
  have := (finFunctionFinEquiv x).2
  rwa [finFunctionFinEquiv_apply] at this

theorem padSize : PadSize := fun b d ξ h => by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold Lanes.draw at hx
  split_ifs at hx
  obtain rfl := Option.some_injective _ hx
  have l (X p) : |Lanes.value (4 * 1) padTable X p| ≤ 584763 :=
    (laneSize (2 ^ 31) 1 one_pos (by norm_num) (by norm_num) _ X p).trans bound_pad
  exact ⟨joined_le (l ..) (l ..) (l ..) (l ..), joined_le (l ..) (l ..) (l ..) (l ..), (le_lt d).trans_eq (by norm_num)⟩
end Ogive.Ints
