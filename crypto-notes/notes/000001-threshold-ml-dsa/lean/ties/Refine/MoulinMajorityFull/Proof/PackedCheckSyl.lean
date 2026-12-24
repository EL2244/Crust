import Refine.MoulinMajorityFull.Proof.Game.Field
import Refine.MoulinMajorityFull.Proof.MixerMath
import MoulinMajority.Model.PackedDeal
open Moulin MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Finset Moulin.Proof Refine.MoulinMajorityFull.Mixer Refine.MoulinMajorityFull.Slots

variable {A : Type} [AddCommGroup A]

def stageG (a : ℕ → A) (m k : ℕ) : A := ∑ j ∈ range m, syl (k % m) j • a (m * (k / m) + j)

theorem stageG_one (a : ℕ → A) (k : ℕ) : stageG a 1 k = a k := by
  have : syl 0 0 = 1 := by decide
  simp [stageG, Nat.mod_one, this]

theorem stageG_step (a : ℕ → A) {t : ℕ} (ht : t < 8) (k : ℕ) :
    stageG a (2 * 2 ^ t) k = layer (2 ^ t) (fun _ x y => x + y) (fun _ x y => x - y) (stageG a (2 ^ t)) k := by
  have hb := syl_half t ht
  have m0 : 0 < 2 ^ t := by positivity
  generalize 2 ^ t = m at *
  obtain ⟨b, j, hj, rfl⟩ : ∃ b j, j < 2 * m ∧ k = 2 * m * b + j :=
    ⟨k / (2 * m), k % (2 * m), Nat.mod_lt _ (by omega), (Nat.div_add_mod ..).symm⟩
  have dm (c x : ℕ) (hx : x < m) : (m * c + x) / m = c ∧ (m * c + x) % m = x :=
    ⟨by rw [Nat.mul_add_div m0, Nat.div_eq_of_lt hx, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]⟩
  have d2 : (2 * m * b + j) / (2 * m) = b ∧ (2 * m * b + j) % (2 * m) = j :=
    ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
  have low (x : ℕ) (hx : x < m) : stageG a m (2 * m * b + x) = ∑ i ∈ range m, syl x i • a (2 * m * b + i) := by
    rw [stageG, show 2 * m * b + x = m * (2 * b) + x by ring, (dm _ _ hx).1, (dm _ _ hx).2, show m * (2 * b) = 2 * m * b by ring]
  have high (x : ℕ) (hx : x < m) : stageG a m (2 * m * b + x + m) = ∑ i ∈ range m, syl x i • a (2 * m * b + (m + i)) := by
    rw [stageG, show 2 * m * b + x + m = m * (2 * b + 1) + x by ring, (dm _ _ hx).1, (dm _ _ hx).2]
    exact sum_congr rfl fun i _ => by ring_nf
  rw [layer, stageG, d2.1, d2.2, two_mul, sum_range_add, ← two_mul]
  split
  · next h =>
    rw [low j h, high j h]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [(hb j h i (mem_range.1 hi)).1])
  · next h =>
    obtain ⟨x, rfl⟩ : ∃ x, j = m + x := ⟨j - m, by omega⟩
    have hx : x < m := by omega
    rw [show 2 * m * b + (m + x) = 2 * m * b + x + m by ring, add_tsub_cancel_right, low x hx, high x hx, sub_eq_add_neg,
      ← sum_neg_distrib]
    exact congrArg₂ _ (sum_congr rfl fun i hi => by rw [(hb x hx i (mem_range.1 hi)).2.1])
      (sum_congr rfl fun i hi => by rw [(hb x hx i (mem_range.1 hi)).2.2, neg_smul])

theorem stageG_all (a : ℕ → A) {k : ℕ} (h : k < 256) : stageG a 256 k = ∑ v ∈ range 256, syl k v • a v := by
  simp [stageG, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

theorem syl_smul [Module Fp A] (i j : ℕ) (x : A) : syl i j • x = ((-1 : Fp) ^ Nonce.pop (i &&& j) 8) • x := by
  unfold syl
  split
  · next h => rw [(Nat.even_iff.2 h).neg_one_pow, one_smul, one_smul]
  · next h => rw [(Nat.odd_iff.2 (by omega)).neg_one_pow, neg_smul, one_smul, neg_smul, one_smul]

theorem stageG_mix [Module Fp A] (a : ℕ → A) {k : ℕ} (h : k < 256) : stageG a 256 k = mix a k := by
  rw [stageG_all a h, mix, if_pos h]
  exact sum_congr rfl fun v _ => syl_smul k v (a v)
end Refine.MoulinMajorityFull.Packed
