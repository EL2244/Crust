import Rime.Estimates.Proof.Bound.SmallKey
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Bound
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Keygen
open Rime.Estimates.Num (root_le exp_le rpow_near)
open Rime.Bound (root_at exists_scale)
variable {v : Gains} {κ : ℝ}
theorem row_caps : ∀ ρ ∈ rows, ρ.n ≤ 10 ∧ ρ.t ≤ 8 ∧ ρ.n.choose (ρ.t - 1) ≤ 252 ∧ ρ.K ≤ 1000 := by decide
theorem work_small {ρ : Row} (hl : ρ ∈ rows) : Rest.Share.work ρ ≤ 2 ^ 16 :=
  let ⟨n, _, _, k⟩ := row_caps ρ hl
  (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 44 by omega) (show ρ.K + 1 ≤ 1001 by omega)).trans (by norm_num)
theorem masked_end (hκ : 1 ≤ κ) (L : Low v (2 ^ 138) (2 ^ 141)) {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} (cap : Capped W)
    {C' : PieceSet (Masked.setting ρ W)} (few : #W.C < ρ.t) {weak B N} (hN : N ≤ 2 ^ 94)
    (hG : Piece.problem ρ.dist ρ.family ((Rest.Core.toGrid (Rest.Core.Many.frame ρ W 512) (.claim weak)).run
      ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run B))) ≤ κ * (1 / 2 ^ 73))
    (hS : ∀ v', Low v' (2 ^ 137) (2 ^ 141) → Rest.Core.endAdv (Rest.Core.Many.frame ρ W 512) v'
      ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run B)) ≤ κ * (1 / 2 ^ 73) + 1 / 2 ^ 86) :
    masked C' chosen weak B v N ≤ κ * (7074 / 100 / 2 ^ 76) := by
  obtain ⟨-, -, ho, ht, hq⟩ := cap
  obtain ⟨n10, -, -, k⟩ := row_caps ρ hl
  have n : Rest.Share.mine ρ N ≤ 2 ^ 111 := (Nat.mul_le_mul (work_small hl) (show N + 2 ≤ 2 ^ 95 by omega)).trans (by norm_num)
  have L' := L.under (B' := 2 ^ 137) (c := (max · 2)) (n₀ := Rest.Share.mine ρ N) (fun _ h => max_le h (by norm_num)) (by omega)
  obtain ⟨y₀, y⟩ := Num.many_end hκ L'.mild (by norm_num) hl hq few hG (hS _ L')
  have o : 1 ≤ 8 := by norm_num
  have b : Rest.Share.mine ρ N ≤ 2 ^ 138 := by omega
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le ht (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 141) by norm_num)
    hop_le L (by norm_num) o b 141 u.1 u.2
  have a₁ := square_le ho (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₂ := square_le ht (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have d : (Rest.Share.drawn ρ W : ℝ) ≤ 2 ^ 68 * 1000 * 10 := by exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul ht k) n10
  have e : exp (1280 * Rest.Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) ≤ 1 / (1 - 12 / 1000) :=
    exp_le ((show _ ≤ 1280 * (2 ^ 68 * 1000 * 10) * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116 by gcongr).trans (by norm_num)) (by norm_num) (by norm_num)
  have r := rpow_near (η := 1 / ((2 ^ 18 : ℕ) : ℝ)) y₀ y (by linarith only [hκ]) (by norm_num) (by norm_num)
  have c := L.collide 1 o _ b (1 / 2 ^ 512) (by norm_num)
  have t := root_at hκ (A := 841 / 100 / 2 ^ 38) (by norm_num) ((add_le_add (add_le_add (add_le_add
    (mul_le_mul e r (rpow_nonneg y₀ _) (by norm_num)) (L.factor 1 o _ b (2 ^ 512))) c) e₁).trans (by push_cast; linarith only [hκ])) x₁ y₁
  exact (add_le_add (add_le_add (add_le_add c a₁) a₂) t).trans (by linarith only [hκ])
theorem masked_small (hκ : 1 ≤ κ) (L : Low v (2 ^ 138) (2 ^ 141)) {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} (cap : Capped W)
    {C' : PieceSet (Masked.setting ρ W)} (few : #W.C < ρ.t) {weak B N} (hN : N ≤ 2 ^ 94)
    (box : HardBox (Rest.Core.Many.frame ρ W 512) weak ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run B)) (κ * (1 / 2 ^ 73))) :
    masked C' chosen weak B v N ≤ κ * (7075 / 100 / 2 ^ 76) :=
  (masked_end hκ L hl cap few hN box.1 fun _ _ => (min_le_left _ _).trans (box.2.trans (by norm_num))).trans (by linarith only [hκ])
theorem chosen_ok : chosen.Ok := ⟨by norm_num [chosen], by norm_num [chosen], by norm_num [chosen], by norm_num [chosen]⟩
end Rime.Estimates.Bound
