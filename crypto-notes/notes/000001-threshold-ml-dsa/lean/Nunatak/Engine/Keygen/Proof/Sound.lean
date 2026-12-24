import Nunatak.Engine.Keygen.Proof.Sound.Game
/-! # Soundness of the corrupt party's proof under Fiat–Shamir

Each call of `Chain` is one chance of at most `30 / (|E| - 2^16)` to leave a doomed state, for the one proof that its run's
name and digests name. A new digest, run's name or pair of fresh strings meets at most six values of each earlier call or
run, which sums to at most `3 t^2 / 2^512`; the bound states `4 t^2 / 2^512`. -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

namespace Sound
theorem B_le (G : FieldQ) (t : ℕ) : B G t t ≤ t * ε G + (4 * t ^ 2 : ℕ) / 2 ^ 512 := by
  have h : ∑ j ∈ range t, 6 * (t - (j + 1)) ≤ 4 * t ^ 2 := by
    have e := sum_range_reflect (fun j => j) t
    have e' := sum_range_id_mul_two t
    have : ∑ j ∈ range t, (t - (j + 1)) = ∑ j ∈ range t, (t - 1 - j) := sum_congr rfl fun j _ => by omega
    rw [← mul_sum, this, e]
    have : t * (t - 1) ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left t (Nat.sub_le _ _)
    omega
  simp only [B, cost, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  gcongr
end Sound

/-- **Soundness of the corrupt party's proof under Fiat–Shamir.** -/
theorem sound : SoundClaim := by
  intro G κ Yb _ _ F expandA c A n d q hE hn _ hq
  have hs : A.Calls Sound.isStart n := hn.of_le fun x h => by
    rcases x with x | x | _ | _ | _ <;> first | rfl | cases h
  have h := (Sound.false_le (F := F) (c := c) (expandA := expandA) hE (Sound.spent_of_two 4096 hq hs)
    (t := q + d + 4096 * n) (by omega)).trans (Sound.B_le G _)
  have ht : calls n d q = ((q + d + 4096 * n : ℕ) : ℝ) := by simp only [calls]; push_cast; norm_num
  rw [ht]
  generalize q + d + 4096 * n = t at h
  have hN : 0 < Fintype.card G.E - 2 ^ 16 := Nat.sub_pos_of_lt hE
  unfold Sound.ε at h
  generalize Fintype.card G.E - 2 ^ 16 = N at h hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine Env.pr_le_ofReal _ (by positivity) (h.trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos hN', ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    show (4 : ℝ) * (t : ℝ) ^ 2 = ((4 * t ^ 2 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_ofNat, mul_div_assoc]
  gcongr
  norm_num

end Nunatak.Engine.Keygen
