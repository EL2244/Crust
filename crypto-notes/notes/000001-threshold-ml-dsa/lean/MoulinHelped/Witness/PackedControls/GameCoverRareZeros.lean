import MoulinHelped.Witness.PackedControls.GameCoverRareZero
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover.Rare
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Packed.Ablation.Walk (own₀C)
open scoped ENNReal

theorem lt_per' {a n c : ℕ} (hc : 0 < c) (h : a < n) : a / c < ceilDiv n c := by
  rw [ceilDiv, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hc]
  have := Nat.div_mul_le_self a c
  rw [add_mul]; omega

theorem keys_bad_shift (T : Table Gc) (δ' : Party Gc → ℕ → Pair) (g : ℕ) (y : Fp) :
    (own₀C (T + Dz g y) Kc δ' s0').streams bad = (own₀C T Kc δ' s0').streams bad := by
  simp [own₀C, bad_mem]

theorem entry_shift (T : Table Gc) (δ' : Party Gc → ℕ → Pair) {g : ℕ} (h : g % 5 = 3 ∨ g % 5 = 4) (hg : g < 2 ^ 21)
    (hgp : g < ceilDiv (count tc false).1 (width tc)) (y : Fp) :
    (entry tc s0' (own₀C (T + Dz g y) Kc δ' s0') false bad g).1 =
      (entry tc s0' (own₀C T Kc δ' s0') false bad g).1 + (MoulinMajority.weight Gc.point (D0 g) s1' (Gc.point bad)).1 * y := by
  have hbt : bad ∈ toldParties tc false s0' g := by rw [told_high h]; simp
  unfold entry
  simp only [cut, if_pos hgp, if_pos hbt, Prod.fst_sub, poly_shift T δ' h hg y, keys_bad_shift]
  ring

def Hs (T : Table Gc) (δ' : Party Gc → ℕ → Pair) (p : ℕ) : Fp :=
  (outputs tc (fun i => entry tc i (own₀C T Kc δ' i) false bad) p).1

theorem H_shift (T : Table Gc) (δ' : Party Gc → ℕ → Pair) {p : ℕ} (h : p / width tc % 5 = 3 ∨ p / width tc % 5 = 4)
    (hg : p / width tc < 2 ^ 21) (hgp : p / width tc < ceilDiv (count tc false).1 (width tc)) (y : Fp) :
    Hs (T + Dz (p / width tc) y) δ' p = Hs T δ' p +
      ((Gc.point s0' : Twin) ^ (p % width tc)).1 * ((MoulinMajority.weight Gc.point (D0 (p / width tc)) s1' (Gc.point bad)).1 * y) := by
  unfold Hs outputs
  rw [Prod.fst_sum, Prod.fst_sum]
  have hterm : ∀ i ∈ tc.parties, ((Gc.point i : Twin) ^ (p % width tc) *
      entry tc i (own₀C (T + Dz (p / width tc) y) Kc δ' i) false bad (p / width tc)).1 =
      ((Gc.point i : Twin) ^ (p % width tc) * entry tc i (own₀C T Kc δ' i) false bad (p / width tc)).1 +
      if i = s0' then ((Gc.point s0' : Twin) ^ (p % width tc)).1 *
        ((MoulinMajority.weight Gc.point (D0 (p / width tc)) s1' (Gc.point bad)).1 * y) else 0 := by
    intro i _
    by_cases hi : i = s0'
    · subst hi
      rw [Prod.fst_mul, Prod.fst_mul, entry_shift T δ' h hg hgp y, if_pos rfl]
      ring
    · rw [entry_fst i (keys_shift_ne T δ' _ y hi) false bad, if_neg hi, add_zero]
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', if_pos (hu_tc s0')]

theorem H_low (T : Table Gc) (δ' : Party Gc → ℕ → Pair) {p : ℕ} (h : p / width tc % 5 < 3) : Hs T δ' p = 0 := by
  unfold Hs outputs
  rw [Prod.fst_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [Prod.fst_mul]
  unfold entry
  simp only [cut, if_neg (told_low h i), ite_self, Prod.fst_zero, mul_zero]

theorem ones_ne (p : ℕ) : (outputs tc (fun _ => (1 : Vals)) p).1 ≠ 0 := by
  have hw : width tc = 4 := rfl
  unfold outputs
  rw [Prod.fst_sum, hw]
  simp only [Pi.one_apply, mul_one, Prod.pow_fst, Prod.fst_natCast]
  have hr := Nat.mod_lt p (show 0 < 4 by decide)
  generalize p % 4 = r at hr ⊢
  show ∑ j : Fin 5, ((j.val + 1 : ℕ) : Fp) ^ r ≠ 0
  simp only [Fin.sum_univ_five]
  interval_cases r <;> norm_num <;> decide
end MoulinHelped.Packed.Ablation.Game.Cover.Rare
