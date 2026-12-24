import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Proof.FloodLock
import Graupel.Proof.FloodTheta
import Graupel.Proof.StockKey
import Graupel.Proof.UpElseExact
/-! # Key generation: secrets that pass both tests are bounded, but for the three tails -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Common
open Checks (P')
open Moulin (Fp)
open scoped ENNReal
namespace AllTails
open Graupel.Proof.Up.Sums.Wit (of_each trit_small)

theorem ranges {κ : Made} (h : κ ∈ Made.law.support) :
    (∀ a k, |κ.sk a k| ≤ 1) ∧ (∀ k, |κ.ok k| ≤ 1) ∧ (∀ j i, |κ.g j i| ≤ 1) ∧ (∀ i, |κ.s.1 i| ≤ 4) ∧ ∀ i, |κ.s.2 i| ≤ 4 := by
  simp only [Made.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨sk, hsk, ok, hok, g, hg, s, hs, rfl⟩ := h
  refine ⟨fun a k => ?_, fun k => trit_small (of_each hok k), fun j i => ?_, Proof.Sign.mem_stockKey.1 hs⟩
  · obtain ⟨i, -, e⟩ := (PMF.mem_support_map_iff ..).1 (of_each (of_each hsk a) k)
    show |sk a k| ≤ 1
    rw [← e]; split_ifs <;> norm_num
  · have := of_each (of_each hg j) i
    show |g j i| ≤ 1
    split_ifs at this
    · exact trit_small this
    · rw [(PMF.mem_support_pure_iff ..).1 this]; norm_num
/-- A test that reads its value with no reduction bounds the value over the integers. -/
theorem capped {κ : Made} (h : κ.bit = 1) (b : Fin 2) (h0 : 0 ≤ κ.tested b) (h1 : κ.tested b < P') : κ.tested b ≤ cap b := by
  have e : κ.bit b = 1 := congrFun h b
  have c : (κ.tested b : Fp).val ≤ cap b := by
    by_contra c
    rw [Made.bit, if_neg c] at e
    exact zero_ne_one e
  have v : ((κ.tested b : Fp).val : ℤ) = κ.tested b := (ZMod.val_intCast _).trans (Int.emod_eq_of_lt h0 h1)
  rw [← v]; exact_mod_cast c
theorem total : ENNReal.ofReal (2 ^ (-200 : ℝ)) + (.ofReal (2 ^ (-140 : ℝ)) + .ofReal (2 ^ (-150 : ℝ))) ≤
    .ofReal (2 ^ (-139.9 : ℝ)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have a := Proof.Flood.two_small (k := 200) 200 (by norm_num)
  have b := Proof.Flood.two_small (k := 140) 140 (by norm_num)
  have c := Proof.Flood.two_small (k := 150) 150 (by norm_num)
  have d := Proof.Flood.le_two (x := -139.9) (-140) 1 10 1.07 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ENNReal.ofReal_le_ofReal ((add_le_add a (add_le_add b c)).trans (le_trans (by norm_num) d))
end AllTails
open AllTails

theorem tails : TailSquare → TailProduct → TailKey → Tails := fun hs hp hk => by
  refine le_trans ?_ ((add_le_add hs (add_le_add hp hk.1)).trans total)
  refine le_trans ?_ ((mean_ind_or_le ..).trans (add_le_add le_rfl (mean_ind_or_le ..)))
  refine mean_ind_mono _ fun κ m ⟨bit, bad⟩ => ?_
  by_contra c
  simp only [not_or, not_not, not_lt] at c
  obtain ⟨⟨s0, s1⟩, p, low, k1⟩ := c
  obtain ⟨r1, r2, r3, r4, r5⟩ := ranges m
  have a0 : 0 ≤ κ.value (.auto 0) := le_trans (by norm_num) low
  have k := capped bit 1 (add_nonneg (mul_nonneg (by norm_num) a0) (sum_nonneg fun _ _ => sq_nonneg _)) k1
  exact bad ⟨⟨r1, r2, fun j n => r3 j _, r4, r5, capped bit 0 s0 s1, p, low, k⟩, hk.2 κ a0 k⟩
end Graupel.Keygen.Whole
