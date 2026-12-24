import LargeFew.Statement.Wire.Rings
import LargeFew.Proof.Guess.Ring

/-! # Cut terms give the key back -/
noncomputable section
namespace LargeFew.Witness
open Finset Function Classical LargeFew.Wire

theorem cut_sum {ι : Type} (H : Finset ι) (a : ι → ℕ) {g s x : ℕ} (hg : g ≤ 63) (hH : #H ≤ 2 ^ g) (h : ∑ j ∈ H, a j ≡ 2 ^ 63 * x [MOD 2 ^ (64 + s)]) :
    ∃ r < 2 ^ g, ∑ j ∈ H, a j / 2 ^ (63 - g) + r ≡ 2 ^ g * x [MOD 2 ^ (s + 1 + g)] := by
  have pos : 0 < 2 ^ (63 - g) := by positivity
  have e₁ : 2 ^ 63 = 2 ^ (63 - g) * 2 ^ g := by rw [← pow_add]; congr 1; omega
  have e₂ : 2 ^ (64 + s) = 2 ^ (63 - g) * 2 ^ (s + 1 + g) := by rw [← pow_add]; congr 1; omega
  have split : ∑ j ∈ H, a j = 2 ^ (63 - g) * ∑ j ∈ H, a j / 2 ^ (63 - g) + ∑ j ∈ H, a j % 2 ^ (63 - g) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => (Nat.div_add_mod ..).symm
  rw [e₁, e₂, mul_assoc] at h
  obtain ⟨r, hr⟩ : 2 ^ (63 - g) ∣ ∑ j ∈ H, a j % 2 ^ (63 - g) := by
    have := ((h.of_mul_right _).dvd_iff dvd_rfl).2 (dvd_mul_right _ _)
    rwa [split, Nat.dvd_add_right (dvd_mul_right _ _)] at this
  rw [split, hr, ← mul_add] at h
  refine ⟨r, ?_, h.mul_left_cancel' pos.ne'⟩
  have : ∑ j ∈ H, a j % 2 ^ (63 - g) ≤ #H * (2 ^ (63 - g) - 1) := sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ pos)
  have lt : #H * (2 ^ (63 - g) - 1) < 2 ^ (63 - g) * 2 ^ g :=
    (Nat.mul_le_mul_right _ hH).trans_lt (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt pos one_pos) (by positivity))
  exact Nat.lt_of_mul_lt_mul_left (hr ▸ this.trans_lt lt)
/-- The sum, rounded up to a multiple of 2^g and divided by it. -/
def rounded {p : Profile} {R : Rings p} (c : Cut R) : Xi R.w R.s := fun b => ((c b + (2 ^ R.g - 1 : ℕ)).val / 2 ^ R.g : ℕ)
/-- **The cut loses nothing of a key.** If the terms of up to T signers and the coordinator's part u sum to 2^63 ξ, the sum of these terms after the cut, rounded up to a
multiple of 2^g, gives ξ. -/
theorem cut_returns (p : Profile) (R : Rings p) (ok : R.Ok) (S : Finset p.Signer) (hS : #S ≤ p.T) (t : p.Signer → R.P) (u : R.P) (ξ : Xi R.w R.s)
    (h : ∑ j ∈ S, t j + u = R.wide.top ξ) : rounded (∑ j ∈ S, cut (t j) + cut u) = ξ := funext fun b => by
  let t' : Option p.Signer → R.P := fun j => j.elim u t
  have e : ((∑ j ∈ insertNone S, (R.wide.digits.repr (t' j) b).val : ℕ) : ZMod (2 ^ (64 + R.s))) = (2 ^ 63 * (ξ b).val : ℕ) := by
    rw [← Guess.repr_top, ← h, map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, sum_insertNone]; simp [t', add_comm]
  obtain ⟨r, lt, m⟩ := cut_sum _ _ ok.cut.2 (by rw [card_insertNone]; exact hS.trans_lt ok.cut.1) ((ZMod.natCast_eq_natCast_iff ..).1 e)
  have x := ZMod.val_lt (ξ b)
  have c : (∑ j ∈ S, cut (t j) + cut u) b + (2 ^ R.g - 1 : ℕ) = (2 ^ R.g * (ξ b).val + (2 ^ R.g - 1 - r) : ℕ) := by
    rw [Pi.add_apply, Finset.sum_apply]; simp only [cut]
    rw [sum_insertNone] at m
    have m' := (ZMod.natCast_eq_natCast_iff ..).2 m
    rw [← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_add (2 ^ R.g * _), ← m', ← Nat.cast_add]
    congr 1; simp only [t', Option.elim]; omega
  have small : 2 ^ R.g * (ξ b).val + (2 ^ R.g - 1 - r) < 2 ^ (R.s + 1 + R.g) := by
    have := Nat.mul_le_mul_left (2 ^ R.g) (Nat.succ_le_of_lt x)
    rw [pow_add (2 : ℕ) (R.s + 1), mul_comm (2 ^ (R.s + 1))]; rw [Nat.mul_succ] at this; omega
  rw [rounded, c, ZMod.val_cast_of_lt small, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), add_zero, ZMod.natCast_zmod_val]

end LargeFew.Witness
