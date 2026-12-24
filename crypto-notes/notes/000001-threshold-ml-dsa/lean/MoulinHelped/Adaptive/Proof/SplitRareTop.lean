import MoulinHelped.Adaptive.Proof.SplitRareView
/-! # The two bounds in the static game, from the families -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags
open scoped ENNReal
variable {G : Setup} {g : Oracles} {i : Kin G}

/-- The weight keeps at least half of the members. -/
theorem half_kept (fine : Fine g i) (cap : G.maxRuns ≤ 2 ^ 340) (c : ℝ≥0∞) : c ≤ i.mean fun _ => 2 * c := by
  have len := fine.good.len
  have count (p : ℕ → Prop) [DecidablePred p] : #{no ∈ range i.ds.length | p no} ≤ 2 ^ 340 :=
    (card_filter_le ..).trans ((card_range _).trans_le (len.trans cap))
  have lost : avg (unif (Noise G)) (fun n => if i.W n then 0 else 1) ≤ 2⁻¹ := by
    refine fine.weighed.mass.trans ((ENNReal.div_le_div_right (Nat.cast_le.2 (add_le_add (count _) (count _))) _).trans ?_)
    rw [ENNReal.div_le_iff (by simp) (by simp), show (2 : ℝ≥0∞) ^ 346 = 2 * 2 ^ 345 by rw [pow_succ'], ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    exact_mod_cast (by norm_num : 2 ^ 340 + 2 ^ 340 ≤ 2 ^ 345)
  have all : avg (unif (Noise G)) (fun n => if i.W n then 1 else 0) + avg (unif (Noise G)) (fun n => if i.W n then 0 else 1) = 1 := by
    rw [← Up.mean_add]
    exact (congrArg _ (funext fun n => by split_ifs <;> simp)).trans (Up.mean_const _ 1)
  have kept : 2⁻¹ ≤ avg (unif (Noise G)) (fun n => if i.W n then 1 else 0) := by
    refine (ENNReal.add_le_add_iff_right (a := 2⁻¹) (by simp)).1 ?_
    exact ENNReal.inv_two_add_inv_two.trans_le (all.symm.trans_le (add_le_add le_rfl lost))
  have e : i.mean (fun _ => 2 * c) = 2 * c * avg (unif (Noise G)) (fun n => if i.W n then 1 else 0) := by
    rw [← Up.mean_mul, Kin.mean]
    refine congrArg _ (funext fun n => ?_)
    split_ifs <;> simp
  rw [e]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right kept _)
  rw [mul_comm 2 c, mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
theorem rates_of (mixes : Mixes) (rare : ∀ k ∈ [2, 4, 5], Rare k) : Rates := by
  intro G β g B aim I k hk hG cap
  refine mixes G β g _ _ B hG (fun o s h => if_neg fun x => x.1 h) fun o i fine un => ?_
  by_cases t : ∃ m ∈ aim o, Tries g i.s k I m
  · obtain ⟨m, hm, t⟩ := t
    have e : (i.mean fun z => if ∃ m ∈ aim o, Tries g z.2.1 k I m then 400 / 2 ^ 346 else 0) = i.mean fun _ => 2 * (200 / 2 ^ 346) := by
      unfold Kin.mean
      refine congrArg _ (funext fun n => if_congr Iff.rfl ((if_pos ⟨m, hm, tries_at.2 t⟩).trans ?_) rfl)
      rw [← mul_div_assoc]; norm_num
    rw [e]
    refine le_trans (Up.mean_mono _ fun n _ => ?_) ((rare k hk G g i I m hG fine un).trans (half_kept fine cap _))
    dsimp only
    by_cases z : Strikes g (i.at n).2.1 k I m
    · rw [if_pos z]
      split_ifs
      exacts [le_rfl, zero_le, zero_le]
    · have no : ¬ (¬ Broken (i.at n).2.1 ∧ ∃ m ∈ aim o, Strikes g (i.at n).2.1 k I m) :=
        fun ⟨_, m', hm', y⟩ => z (Option.some.inj (hm'.symm.trans hm) ▸ y)
      rw [if_neg no, ite_self]
      exact zero_le
  · refine le_trans (Up.mean_le (c := 0) _ fun n _ => ?_) zero_le
    dsimp only
    split_ifs with x y
    · obtain ⟨-, m, hm, y⟩ := y
      exact absurd ⟨m, hm, tries_at.1 (strikes_tries y)⟩ t
    all_goals exact le_rfl
theorem wholes_of (mixes : Mixes) (lasts : Lasts') (guesses : Guesses) : Wholes := by
  intro G β g B hG
  refine le_antisymm ((mixes G β g _ (fun _ _ => 0) B hG (fun o s h => if_neg fun x => x.1 h) fun o i fine un => ?_).trans ?_) zero_le
  · refine le_trans (Up.mean_le (c := 0) _ fun n _ => ?_) zero_le
    dsimp only
    split_ifs with x y
    · rcases y.2 with t | t
      · exact absurd (Fast.Key.split_of_shares t) (lasts G g i.s i.Γ i.w i.ds n hG fine.good un)
      · exact absurd (guesses G g i n hG fine un t) y.1
    all_goals exact le_rfl
  · refine Hop.val_le_falls (fun _ => 0) (fun o z => ?_) (fun _ _ => (Up.mean_const ..).le) _ _
    unfold heldOf
    split_ifs
    · exact le_rfl
    · cases o <;> exact le_rfl
end MoulinHelped.Adaptive.Rift
