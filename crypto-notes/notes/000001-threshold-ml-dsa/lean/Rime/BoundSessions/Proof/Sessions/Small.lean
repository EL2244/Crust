import Rime.BoundSessions.Proof.Sessions.Spec
import Rime.Proof.Bound.SmallCore
import Rime.Proof.Bound.SmallKey
import Rime.Witness.Live.KeyEval
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.BoundSessions.Bound
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound
variable {v : Gains} {κ : ℝ}
theorem loose_small (hκ : 1 ≤ κ) (L : Bound.Low v (2 ^ 139)) {ρ : Row} (hl : ρ ∈ allowed) {W : World ρ.n} (cap : Capped W) {C' : PieceSet (Masked.setting ρ W)}
    (few : #W.C < ρ.t) (hP : 1 / 2 ≤ Core.passRate (Masked.setting ρ W)) {weak B N} (hN : N ≤ 2 ^ 94)
    (box : HardBox (Core.Many.frame ρ W 480) weak ((Core.Many.toIdeal C').run ((Share.toSums C').run B)) (κ * (1 / 2 ^ 73))) :
    loose C' chosen weak B v N ≤ κ * (1307 / 10 / 2 ^ 76) := by
  obtain ⟨-, -, ho, ht, hq⟩ := cap
  obtain ⟨k, n5, -⟩ := entryMasked ρ hl
  have w : Share.work ρ ≤ 2 ^ 14 := (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by omega) (show ρ.K + 1 ≤ 251 by omega)).trans (by norm_num)
  have n : Share.mine ρ N ≤ 2 ^ 109 := (Nat.mul_le_mul w (show N + 2 ≤ 2 ^ 95 by omega)).trans (by norm_num)
  obtain ⟨y₀, y⟩ := many_le hκ (B := 2 ^ 138) (L.under (c := (max · 2)) (n₀ := Share.mine ρ N) (fun _ h => max_le h (by norm_num)) (by omega))
    (by norm_num) hl hq few hP box
  have o : 1 ≤ 8 := by norm_num
  have b : Share.mine ρ N ≤ 2 ^ 139 := by omega
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le ht (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 141) by norm_num); hop_le L o b 141 u.1 u.2
  have a₁ := square_le (show W.qOff + W.qC ≤ 2 ^ 93 by omega) (s := 2 ^ 385) (c := 1 / 2 ^ 198) (by norm_num) (by norm_num)
  rw [Nat.cast_add] at a₁
  have a₂ := square_le ht (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have d : (Share.drawn ρ W : ℝ) ≤ 1250 * 2 ^ 68 := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul ht k) n5).trans (by norm_num)
  have e : exp (1280 * Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) ≤ 1 / (1 - 3 / 2000) :=
    exp_le ((show _ ≤ 1280 * (1250 * 2 ^ 68) * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116 by gcongr).trans (by norm_num)) (by norm_num) (by norm_num)
  have r := rpow_near (η := 1 / ((2 ^ 18 : ℕ) : ℝ)) y₀ y (by linarith only [hκ]) (by norm_num) (by norm_num)
  have c := L.collide 1 o _ b (1 / 2 ^ 512) (by norm_num)
  have t := root_at hκ (A := 1143 / 100 / 2 ^ 38) (by norm_num) ((add_le_add (add_le_add (add_le_add
    (mul_le_mul e r (rpow_nonneg y₀ _) (by norm_num)) (L.factor 1 o _ b (2 ^ 512))) c) e₁).trans (by push_cast; linarith only [hκ])) x₁ y₁
  exact (add_le_add (add_le_add (add_le_add c a₁) a₂) t).trans (by linarith only [hκ])
end Rime.BoundSessions.Bound
