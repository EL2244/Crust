import Pingo.Coin.Proof.Log
import Ml87.Pingo.Proof.Base.Coin.Mass
import Ml87.Pingo.Statement.Base.Coin
-- A copy of `Pingo.Coin.Proof.Window`, cut to what is used here.
/-! # Lemma 9 (c) of proofs/pingo.md: a value in the window -/
noncomputable section
namespace Pingo.Coin.Proof
open Common Finset Classical

lemma units_le {x : ℤ} (h : (x : ℝ) * delta ≤ 7.3) : x ≤ 2696 := by
  by_contra c
  have c' : (2697 : ℝ) ≤ x := by exact_mod_cast (show (2697 : ℤ) ≤ x by omega)
  have := Real.log_two_gt_d9
  have d : 7.3 < 2697 * delta := by unfold delta; linarith
  nlinarith [delta_pos]

/-- The value that the window reads is the coin plus all scores, modulo `2¹³`. -/
lemma total_eq {ι : Type} [DecidableEq ι] {A H : Finset ι} (E : ℤ) {ρ o : ι → Score} {n : ι → ℤ} {nC : ℤ} (hH : H ⊆ A)
    (ho : ∀ i ∈ H, o i = shown (n i) (ρ i)) (hC : ∑ j ∈ A \ H, (o j + ρ j) = (nC : Score)) :
    total (masked E A ρ) A o = (E + ∑ i ∈ H, n i + nC : ℤ) := by
  have e : ∑ i ∈ H, (o i + ρ i) = ∑ i ∈ H, (n i : Score) :=
    sum_congr rfl fun i hi => by rw [ho i hi, shown, sub_add_cancel]
  have s := sum_sdiff (f := fun j => o j + ρ j) hH
  rw [e, hC, sum_add_distrib] at s
  unfold total masked
  push_cast
  linear_combination -s

/-- The five facts on integers that part (c) reads. -/
def Apart (r : Row) : Prop := r.v1 + 2696 ≤ r.far ∧ r.far + 255 + 2696 < r.v0 + 8192 ∧ r.far + 256 ≤ 8192 ∧
  256 * r.nE + 2696 ≤ 8192 + r.v0 ∧ r.v1 + 2696 ≤ 8192

/-- Part (c) on integers. -/
lemma window_int {r : Row} (hr : Apart r) (b : CoinBits r.nE) {x : ℤ} (h1 : -2696 ≤ x) (h2 : x ≤ 2696)
    (hw : r.InWindow (r.coin b + x : ℤ)) :
    ones b.2 < r.nE ∧ (((r.coin b + x : ℤ) : Score).val : ℤ) = r.coin b + x := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hr
  obtain ⟨w0, w1⟩ := hw
  have v : (((r.coin b + x : ℤ) : Score).val : ℤ) = (r.coin b + x) % 8192 := ZMod.val_intCast _
  have d := digits_lt low high b.1
  have c : r.coin b = (if ones b.2 < r.nE then 256 * ones b.2 else r.far) + digits low high b.1 := rfl
  split_ifs at c <;> omega

lemma window_of {r : Row} (hr : Apart r) : r.Window := by
  intro ι _ A H b ρ o n nC top bottom hH ho hC hb ht h1 h2 hw
  have u1 := abs_le.1 (units_le h1)
  have u2 := abs_le.1 (units_le h2)
  rw [total_eq _ hH ho hC, add_assoc] at hw ⊢
  obtain ⟨k, v⟩ := window_int hr b (x := ∑ i ∈ H, n i + nC) (by omega) (by omega) hw
  obtain ⟨w0, w1⟩ := hw
  exact ⟨k, v, by omega, by omega⟩

end Pingo.Coin.Proof
