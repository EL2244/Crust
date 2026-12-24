import Ml87.Pingo.Proof.Base.Size.Sound
import Ml87.Pingo.Proof.Base.Small.Cheater
import Ml87.Pingo.Proof.Base.Small.Honest
/-! # The program bounds the mean mass of the lack -/
set_option exponentiation.threshold 400
noncomputable section
namespace Pingo.Room.Size
open Real Polynomial Common Pingo.Coin Pingo.Scores Pingo.Relation Pingo.Bound.Size
open scoped ENNReal

lemma room {lo m x₀ : ℤ} {k : ℕ} (h : ℕ) (k1 : k ≤ 8) (h1 : lo ≤ 0) (h2 : m < 16 * 2 ^ 20) (h3 : 128 ≤ x₀) :
    0 ≤ x₀ - h * lo - k * (m / 2 ^ 20) := by
  nlinarith [mul_nonneg (Int.natCast_nonneg h) (neg_nonneg.2 h1), (Int.ofNat_le.2 k1 : (k : ℤ) ≤ (8 : ℕ)),
    mul_le_mul_of_nonneg_left (show m / 2 ^ 20 ≤ 16 by omega) (Int.natCast_nonneg k)]

lemma least_le {b K : ℕ} {M : ℤ} {next : ℕ → ℕ → Bool} (h : honestPack b K M next = true) : least b M ≤ 0 := by
  simp only [honestPack, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

lemma residue_lt (A : ℤ) : (A % 2 ^ 20).toNat < 2 ^ 20 := by omega

/-- **The program is sound.** -/
theorem check_sound {r : Row} {z : ℕ} {A : ℤ} {m : ℕ} (h : check r z A m = true) : worst r lackMean * (2 ^ 72 * 10 ^ 5) ≤ z := by
  simp only [check, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨b1, b2, b3, n1, n2, A1, A2, A3, v0, v1, f8⟩, go⟩ := h
  have lo := least_le go
  obtain ⟨P, P', cp, tp, sp, sp', go⟩ := honestPack_spec b1 b2 (fun _ => plus_le (B := dev r) rfl) go
  have lo' := least_le go
  obtain ⟨V, V', cv, tv, sv, sv', go⟩ := honestPack_spec b1 b2 (fun _ => minus_le (B := dev r) rfl) go
  have A4 : A < 32 * 2 ^ 20 := A3.trans (by norm_num)
  obtain ⟨U, U', cu, tu, su, su', go⟩ := cheaterPack_spec b1 b3 (residue_lt _) go
  obtain ⟨Y, Y', cy, ty, sy, sy', go⟩ : ∃ Y Y', Covers ((bottomLaw r).map Neg.neg) Y (A / 2 ^ 20) (2 ^ 128) (3 * 2 ^ 128) 0 ∧
      Tilts 0 Y Y' ∧ Y.eval 1 < 2 ^ 129 ∧ Y'.eval 1 < 2 ^ 129 ∧ tests r z (129 * r.active + 1) A
        (P.eval (2 ^ (129 * r.active + 1))) (P'.eval (2 ^ (129 * r.active + 1))) (U.eval (2 ^ (129 * r.active + 1)))
        (U'.eval (2 ^ (129 * r.active + 1))) (V.eval (2 ^ (129 * r.active + 1))) (V'.eval (2 ^ (129 * r.active + 1)))
        (Y.eval (2 ^ (129 * r.active + 1))) (Y'.eval (2 ^ (129 * r.active + 1))) = true := by
    split_ifs at go with c
    · exact ⟨U, U', cu _ A (under_bottom r A1) c A4, tu, su, su', go⟩
    · obtain ⟨Y, Y', cy, rest⟩ := cheaterPack_spec b1 b3 (residue_lt _) go
      exact ⟨Y, Y', cy _ A (under_bottom r A1) rfl A4, rest⟩
  simp only [tests, List.all_eq_true, List.mem_range, force_eq, decide_eq_true_eq] at go
  rw [worst, ← ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by finiteness))]
  refine Finset.sup_le fun k hk => (ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by finiteness))).2 ?_
  have k0 := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  have k1 := (k0.trans (min_le_left _ _)).trans f8
  have k2 := (k0.trans (min_le_right _ _)).trans (Nat.sub_le _ _)
  have x1 : (128 : ℤ) ≤ r.v0 := by exact_mod_cast v0
  have x2 : (128 : ℤ) ≤ 256 * r.nE - r.v1 := le_sub_iff_add_le'.2 (by exact_mod_cast v1)
  exact (mul_le_mul_left (lackMean_le r _ k) _).trans (combine n1
    (side_le n1 n2 k2 cp (cu _ _ (under_top r) rfl (A2.trans_lt A4)) tp tu ⟨sp, sp', su, su'⟩ (le_trans (by norm_num) x1)
      (room _ k1 lo (A2.trans_lt A3) x1))
    (side_le n1 n2 k2 cv cy tv ty ⟨sv, sv', sy, sy'⟩ (le_trans (by norm_num) x2) (room _ k1 lo' A3 x2))
    (go k (Finset.mem_range.1 hk)))

end Pingo.Room.Size
