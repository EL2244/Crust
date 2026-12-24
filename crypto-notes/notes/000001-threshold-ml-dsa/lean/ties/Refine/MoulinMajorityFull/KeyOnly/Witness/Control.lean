import Refine.MoulinMajorityFull.KeyOnly.Statement
import Refine.MoulinMajorityFull.Proof.ClaimStopValues
import Refine.MoulinMajorityFull.Stock.Controls.Proof.Chance
/-! # A control: the claims fail for a program that panics

At a setup with no key generation and a stand-in KEM with no ciphertext the bound is small, and the program of Stock.Controls
whose start panics loses with chance near 1. No such control exists here for a forgery, a key or a share. -/
open MoulinMajority MoulinMajority.OnBytes Common
noncomputable section
namespace Refine.MoulinMajorityFull.KeyOnly.Control
open Classical Shared.Games Moulin.Proof Finset Stock.Controls

set_option exponentiation.threshold 1100 in
/-- With no key and no advantage against the KEM, the bound and the stops stay below 1/2. -/
theorem low (adv : ℕ → ℝ) : keyOnlyBound (trio 0) (0 : ℕ) (0 : ℕ) (1 + own 4 : ℕ) 0 adv + (stops (Gains.counted 1) 4 + clashes (kit 0 0)) < 1 / 2 := by
  obtain ⟨-, -, caps, reach, clash⟩ := kit_meets (R := 0) (m := 0) (M := 4) (by norm_num) (by norm_num) le_rfl
  have s := counted_atS (kit 0 0) 4 0 (by norm_num) caps reach clash
  rw [pow_zero] at s
  have e : (trio 0).maxKeys = 0 := rfl
  simp only [keyOnlyBound, e, range_zero, sum_empty, own, Nat.cast_zero, zero_div, Real.sqrt_zero, mul_zero]
  have q : √(0 + ((1 + 2 ^ 40 * (4 + 2) : ℕ) : ℝ) / 2 ^ 254 + 1 / 2 ^ 82 + 0) ≤ 1 / 2 ^ 40 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have q0 := Real.sqrt_nonneg (0 + ((1 + 2 ^ 40 * (4 + 2) : ℕ) : ℝ) / 2 ^ 254 + 1 / 2 ^ 82 + 0)
  generalize √(0 + ((1 + 2 ^ 40 * (4 + 2) : ℕ) : ℝ) / 2 ^ 254 + 1 / 2 ^ 82 + 0) = x at q q0
  have s' : stops (Gains.counted 1) 4 + clashes (kit 0 0) ≤ 1 / 8 := s.trans (by simp only [zpow_neg]; norm_num)
  have x2 : (0 + 1 / 2 ^ 160 + x) ^ 2 ≤ 1 / 8 := by nlinarith
  linarith
/-- Both claims are false of the program that panics, for each verdict. -/
theorem panic_fails (win : Verdict) (N : ℕ) : ¬ KeyOnlyOnCode win N panics ∧ ¬ KeyOnlyAtCircuits win N panics := by
  obtain ⟨ok, tk, caps, reach, -⟩ := kit_meets (R := 0) (m := 0) (M := 4) (by norm_num) (by norm_num) le_rfl
  let A : Attacker (trio 0) (Named (trio 0)) := starting fun _ => pure (.inr (.inl ([], noSig)))
  have calls (i) : Law.Calls Move.isOra (A i) 1 := ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => trivial⟩⟩
  have sends : Sends Move.isOra A 4 := fun _ => ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => trivial⟩⟩
  have wins (v) : 1 / 2 ≤ chance (kit 0 0) N (panics _) rest0 v A := (half_le 256 (by norm_num)).trans (chance_panics N rest0 _ v)
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have h := (H _ (kit 0 0) 4 ok tk caps reach rest0 A 1 calls (by simp [own]) sends false []).1
    rw [show ManyKeys.advantage (kit 0 0) _ = 0 from cca_none _ _] at h
    exact absurd ((wins _).trans h) (not_le.2 (low _))
  · obtain ⟨⟨⟨kem⟩, some⟩, h⟩ := ((H _ (kit 0 0) 4 ok tk caps reach rest0 false).2 A 1 calls (by simp [own]) sends []).1
    have h := (h kem (fun κ => (some κ).1.some) fun κ => (some κ).2.some).2.2
    rw [show ManyKeys.cca (kit 0 0).K _ (kit 0 0).m _ = 0 from cca_none _ _] at h
    exact absurd ((wins _).trans h) (not_le.2 (low _))
end Refine.MoulinMajorityFull.KeyOnly.Control
