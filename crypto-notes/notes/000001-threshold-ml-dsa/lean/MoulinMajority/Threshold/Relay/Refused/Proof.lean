import MoulinMajority.Threshold.Relay.Refused.Statement
import MoulinMajority.Threshold.Proof.RelayQuantum
import MoulinMajority.Threshold.Refused.Proof
/-! # The coordinator adds nothing in the model that bears all corrupt parties either -/
open Common Common.Hop Common.Threshold
noncomputable section
namespace MoulinMajority.Threshold.Relay.Refused.Proof
open Classical Function Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
set_option exponentiation.threshold 6000

theorem strip_le (G : Setup) (level A) : (coordinated G).adv (.random Ora.law) G.corrupt ((coordinated G).bearing.unapproved level) A ≤
    Threshold.Refused.forgery G level ((forming G).strip G.corrupt A) := by
  have := coordinator_adds_nothing _ _ _ _ _ (forming G) (model G).bearing (.random Ora.law) G.corrupt level A
  rw [Common.Threshold.Refused.Proof.adv_bearing, show (model G).bearing.coordinated (forming G) = (coordinated G).bearing from rfl,
    Common.Threshold.Refused.Proof.adv_bearing] at this
  exact this
theorem unforgeableCoordinated : UnforgeableCoordinated := fun G M n level A ok s c a m =>
  have k := strip_counts _ _ _ _ _ _ (forming G) G.corrupt A 40 n M few_notes a m
  (strip_le G level A).trans
    (Threshold.Refused.Proof.unforgeable G M (n + 40 * M) level _ ok s c (fun i => (k i).1) fun i => (k i).2)
theorem coordinatedQuantum : UnforgeableCoordinatedQuantum := fun G M n d h level A ok hs hn hA hM => by
  obtain ⟨hv₀, hS₀⟩ := strip_passes ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h hA) hM
  obtain ⟨hv, hS⟩ := passes hv₀ hS₀
  have big : M ≤ 2 ^ 90 := by have := hs.2.2.2; omega
  intro N v B
  refine (strip_le G level _).trans (((Threshold.Refused.Proof.inOurGame G level _).2 ok).trans
    ((KeyOnly.wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv hS
      (e := v.search 1 (4096 * N + 40 * (M + 2)) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, le_rfl⟩) false).2.trans_eq ?_))
  · simp only [v, Gains.quantum, Gains.under, id, mul_zero, add_zero, one_mul]
    have : ((j + 40 * (M + 2) : ℕ) : ℝ) ≤ (4096 * N + 40 * (M + 2) : ℕ) := by exact_mod_cast Nat.add_le_add_right hj _
    refine max_le (sq_nonneg _) ?_
    gcongr
  · simp only [Gains.quantum, Gains.under]; unfold Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + 1 * (40 * (M + 2)) + 1 * h)) (by omega) hs.2.2.1
    simp only [Gains.quantum, Gains.under, id, mul_zero, add_zero]; exact_mod_cast this
  · rw [MoulinMajority.Forms.bound_eq]
    simp only [Gains.under, id, mul_zero, add_zero, one_mul]; rfl
end MoulinMajority.Threshold.Relay.Refused.Proof
