import HelpedWhiteout.Proof.VeilEarly
import HelpedWhiteout.Proof.VeilLate
/-! # Openings are hidden until they are shown -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical
set_option exponentiation.threshold 600

namespace Veil
theorem card_seed : Fintype.card Seed = 2 ^ 384 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
theorem card_dig : Fintype.card Dig = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
theorem card_pad {b : ℕ} (h : 1 ≤ b) : 2 ^ 512 ≤ Fintype.card (Pad b) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by omega)
end Veil
open Veil in
theorem Plan.veils_of (h : Sealing) : Plan.Veils := fun G b w n B v hB hv => by
  have commits := veil_calls (j := 0) (k := 1) Sealed.Call.isCommit (fun _ _ => rfl) (fun _ _ _ => le_rfl) (fun _ => Nat.zero_le _)
    (fun _ _ => le_rfl) (Nat.zero_le _) hB
  have looks := veil_calls (j := 1) (k := G.N) Sealed.Call.isLook (fun _ _ => rfl) (fun _ _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    (fun _ _ => le_rfl) (Nat.mul_one _).le hB
  obtain ⟨top, low⟩ := h (Label G) Seed Dig Pair (Pad G.b) (2 ^ 512) n (G.N * n) (mine G n w) ((veil G w).run B) _ (by positivity)
    card_dig.ge (by simpa using commits) looks (by unfold mine; nlinarith) (veil_gains hB hv)
  simp only [Gains.under, max_self, mul_zero, add_zero, card_seed, Nat.cast_pow, Nat.cast_ofNat] at top low
  have pad : (n : ℝ) / Fintype.card (Pad G.b) ≤ n / 2 ^ 512 :=
    div_le_div_of_nonneg_left n.cast_nonneg (by positivity) (by exact_mod_cast card_pad b)
  intro k μ root
  have le : _ ≤ root := add_le_add_left (Real.sqrt_le_sqrt (x := (Sealed.late (Label G) Seed Dig Pair (Pad G.b)).chance ((veil G w).run B) +
    v.hideE 1 k μ + v.factor 1 k (2 ^ 512) + k * n / 2 ^ 512 + n / Fintype.card (Pad G.b)) (by
      have := late_le_veiled B
      rw [add_mul, one_mul, add_div]; linarith)) _
  refine ⟨(game_le_early B).trans (top.trans ?_), low.trans le⟩
  rw [show (2 : ℝ) * 2 ^ 384 = 2 ^ 385 from (pow_succ' ..).symm]
  exact add_le_add_right (pow_le_pow_left₀ low le 2) _
end HelpedWhiteout.Sessions
