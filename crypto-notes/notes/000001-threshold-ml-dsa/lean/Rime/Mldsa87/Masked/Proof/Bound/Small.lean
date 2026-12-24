import Rime.Mldsa87.Masked.Proof.Bound.SmallCore
import Rime.Mldsa87.Masked.Proof.Bound.SmallKey
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Real Finset Shared.Games Common Rime.Mldsa87.Keygen
variable {v : Gains}
theorem workMasked {ρ : Row} (hl : ρ ∈ allowed) : Share.work ρ ≤ 10000 := by
  obtain ⟨k, n8, -⟩ := sizesMasked ρ hl
  exact (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 40 by omega) (show ρ.K + 1 ≤ 241 by omega)).trans (by norm_num)
theorem masked_small (pl : Num.Plain) (L : Low v (2 ^ 141)) {ρ : Row} (hl : ρ ∈ allowed) {W : World ρ.n} (cap : Capped W)
    {C' : PieceSet (Masked.setting ρ W)} (few : #W.C < ρ.t) (hP : 1 / 2 ≤ Core.passRate (Masked.setting ρ W)) {weak B N} (hN : N ≤ 2 ^ 94)
    (box : HardBox (Core.Many.frame ρ W 480) weak ((Core.Many.toIdeal C').run ((Share.toSums C').run B)) (1 / 2 ^ 75)) :
    masked C' (chosen ρ) weak B v N ≤ 156 / 2 ^ 76 := by
  obtain ⟨-, -, ho, ht, hq⟩ := cap
  obtain ⟨k, n8, -⟩ := sizesMasked ρ hl
  have n : Share.mine ρ N ≤ 2 ^ 109 := (Nat.mul_le_mul (workMasked hl) (show N + 2 ≤ 2 ^ 95 by omega)).trans (by norm_num)
  obtain ⟨y₀, y⟩ := many_le (B := 2 ^ 140) pl
    (L.under (c := (max · 2)) (n₀ := Share.mine ρ N) (fun _ h => max_le h (by norm_num)) (by omega)) (by norm_num) hl hq few hP box
  have o : 1 ≤ 16 := by norm_num
  have b : Share.mine ρ N ≤ 2 ^ 141 := by omega
  obtain ⟨x₁, y₁, e₁⟩ := let u := over_le ht (s := 2 ^ 384) (by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ (2 * 141) by norm_num); hop_le L o b 141 u.1 u.2
  have a₁ := square_le ho (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have a₂ := square_le ht (s := 2 ^ 385) (c := 1 / 2 ^ 200) (by norm_num) (by norm_num)
  have d : (Share.drawn ρ W : ℝ) ≤ 1920 * 2 ^ 68 := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul ht k) n8).trans (by norm_num)
  have e : exp (1792 * Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) ≤ 1 / (1 - 33 / 10000) :=
    exp_le ((show _ ≤ 1792 * (1920 * 2 ^ 68) * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116 by gcongr).trans (by norm_num)) (by norm_num) (by norm_num)
  have r := rpow_by (η := 1 / ((2 ^ 18 : ℕ) : ℝ)) 69 y₀ y (by norm_num) (by norm_num) (by norm_num)
    (exp_le (y := 2 / 10000) (by norm_num) (by norm_num) (by norm_num))
  have c := L.collide 1 o _ b (1 / 2 ^ 512) (by norm_num)
  have t := root_le (A := 1247 / 100 / 2 ^ 38) (by norm_num) ((add_le_add (add_le_add (add_le_add
    (mul_le_mul e r (rpow_nonneg y₀ _) (by norm_num)) (L.factor 1 o _ b (2 ^ 512))) c) e₁).trans (by norm_num)) x₁ y₁
  exact (add_le_add (add_le_add (add_le_add c a₁) a₂) t).trans (by norm_num)
theorem chosen_ok {ρ : Row} : (chosen ρ).Ok := by
  unfold chosen Choice.Ok; split_ifs <;> norm_num
theorem sized (Q : Quantum) (pl : Num.Plain) : Sized := by
  intro ρ hl W C' ld A q d h N f cap ⟨w, a, s⟩ hP c H
  obtain ⟨k, n8, t1, -⟩ := sizesMasked ρ hl
  have hN := w.2.2.2.2
  have few : #W.C < ρ.t := (card_le_card f.sub).trans_lt (by
    have e : #C'.1 = ρ.t - 1 := C'.2; change #C'.1 < ρ.t; omega)
  have u := Q ρ hl W C' ld (chosen ρ) f chosen_ok A q d h N a s
  have b : termsMasked solvers C' (chosen ρ) c ld A.shadow (looks q d h) N ≤ 203 / 2 ^ 76 :=
    whole_small (low_looks w) n8 cap (workMasked hl) hN H.1 fun r hr v' L => masked_small pl L hl cap few hP (by omega) (H.2 r hr)
  have z := search_le w (n := (16 * ρ.K + 12) * (N + 2))
    ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 12 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num))
  exact ⟨(u.1 c).trans (b.trans (by norm_num)), fun e => by
    subst e; exact u.2.trans ((add_le_add b (max_le (by norm_num) z)).trans (by norm_num))⟩
end Rime.Mldsa87.MaskedForm.Bound
