import Pingo.Squares.Proof.Meets
import Pingo.Squares.Proof.Forms

/-! # The five calls of the scan -/
namespace Pingo.Squares
open Finset Coin Relation Secrets

theorem call_of_roots {n : ℤ} {b J : ℕ} (hb : Even b) (h0 : 0 < n) (h1 : n < 2 ^ b) (h : Roots (scan n b J) n) :
    0 ≤ n ∧ n < 2 ^ b ∧ ∀ L : ℕ → ℕ, (∀ j, length b j ≤ L j) → standing n L J = some (scan n b J) := by
  refine ⟨h0.le, h1, fun L hL => (standing_proof n b J L hb h0.le h1 hL).1 (by_contra fun hn => ?_)⟩
  have h2 := h.1
  rw [(returns_proof n b J hb h0.le h1).2 hn] at h2
  simp at h2
  omega

theorem calls_proof : Calls := by
  intro r P x hr h hp
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := pad_mem h
    have hb := bt_le hr
    have p1 := hp.1
    have p2 := hp.2.1
    obtain ⟨k1, k2⟩ := x.rank_number P
    simp only [calls, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · exact call_of_roots (by decide) (by omega) (by omega) (short_proof.1 _ (by omega) (by omega) (by omega))
    · generalize hn : 4 * x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) + 1 = n at *
      have n0 : 0 ≤ n := by rw [← hn, mul_assoc]; omega
      have n4 : n % 4 = 1 := by rw [← hn, mul_assoc]; omega
      have s1 := isqrt_sq_le n0
      have s2 := sub_isqrt_le n0
      have s0 := isqrt_nonneg n
      have s3 : isqrt n < 2 ^ 32 := isqrt_lt n0 (by norm_num) (by omega)
      obtain ⟨k, hk⟩ : ∃ k, evenRoot n = 2 * k := ⟨isqrt n / 2, by unfold evenRoot; omega⟩
      have e1 : isqrt n = 2 * k ∨ isqrt n = 2 * k + 1 := by unfold evenRoot at hk; omega
      have m4 : (n - evenRoot n ^ 2) % 4 = 1 := by rw [hk, show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
      have m0 : 0 ≤ n - evenRoot n ^ 2 := by rw [hk]; rcases e1 with e | e <;> rw [e] at s1 s0 <;> nlinarith
      have m1 : n - evenRoot n ^ 2 < 2 ^ 34 := by rw [hk]; rcases e1 with e | e <;> rw [e] at s2 s0 s3 <;> nlinarith
      exact call_of_roots (by decide) (by omega) m1 (long_proof _ m0 m1 m4)
    · have hl := (x.shell_mem P).1
      have a1 := h.radius.1
      have a2 := h.radius.2
      have e : ∀ l < 16, Scores.ends l ≤ 98377 := by decide
      have e' : (Scores.ends (x.shell P) : ℤ) ≤ 98377 := by exact_mod_cast e _ hl
      have r0 : 0 ≤ x.radius := le_trans (Int.natCast_nonneg _) a1
      have := mul_le_mul e' e' (le_trans r0 a2) (by norm_num : (0 : ℤ) ≤ 98377)
      exact call_of_roots (by decide) (by nlinarith) (by nlinarith [sq_nonneg ((Scores.ends (x.shell P) : ℤ) - 2 * x.radius)])
        (radii_proof.1 _ hl _ a1 a2)
    · exact call_of_roots (by decide) (by omega) (by omega) (short_proof.2 _ (by omega) (by omega) (by omega))
    · exact call_of_roots (by decide) (by omega) (by omega) (short_proof.2 _ (by omega) (by omega) (by omega))
  · obtain ⟨-, -, -, -, a, b, c, d, -⟩ := fixedSteps_proof
    simp [calls, a, b, c, d]

end Pingo.Squares
