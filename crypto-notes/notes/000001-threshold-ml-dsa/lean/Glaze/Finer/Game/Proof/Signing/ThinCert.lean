import Glaze.Finer.Game.Proof.Signing.ThinWindow
import Glaze.Finer.Game.Proof.Signing.ThinPower
-- A copy of `Glaze.Game.Proof.Signing.ThinCert` for cells of 11 bits and more signers.
/-! # The numbers: a bound for each dimension of the ideal, and their sum -/
namespace Glaze.Game.Signing.Dropped
open Real Finset Common Common.Smoothing MoulinMajority.Live.Hints.Cert

/-- The bound by `m` whole windows among `M`, each of `w` places, at dimension `d`. -/
def win (P : ℚ) (M m w d : ℕ) : ℚ :=
  Wq * ((m : ℚ)⁻¹ * (M * (Wq * ((P * (1 + 1 / 1000) + 1 / 1000) ^ min d w * q ^ (d - w)))))
def bound1 (L : List Smoothing.Row) (d : ℕ) : ℚ :=
  if d ≤ 1 then win 1.822 256 255 1 d ^ 5 else 368876700 ^ 1 * ((1 + 1 / 1280) ^ 256 * bnd L d) ^ 5
def bound2 (L : List Smoothing.Row) (d : ℕ) : ℚ :=
  if d ≤ 1 then win 923 256 228 1 d ^ 6 else if d ≤ 2 then win 1394 128 100 2 d ^ 6 else if d ≤ 4 then win 2322 64 36 4 d ^ 6
  else if d ≤ 13 then win 6966 32 4 8 d ^ 6 else 8595 ^ 100 * ((1 + 7 / 100) ^ 256 * bnd L d) ^ 6
def part (L1 L2 : List Smoothing.Row) (j : ℕ) : ℚ :=
  if j = 256 then 0 else bound2 L2 (256 - j) * (bound1 L1 (256 - j) / (q ^ (256 - j)) ^ 5)
def whole (L1 L2 : List Smoothing.Row) : ℚ :=
  ((List.range 257).map fun j => ((Nat.descFactorial 256 j / j.factorial : ℕ) : ℚ) * part L1 L2 j).sum
def rowsAt (U P : ℚ) (k : List Smoothing.Row → Bool) : Bool :=
  build U (P * (1 + 1 / 1000000000)) 257 0 default [] fun L => blockOK' U P L && k L

theorem checked : rowsAt 134.6 29.082 (fun L1 => rowsAt 30885200 13930.46 fun L2 => decide (whole L1 L2 ≤ 3 / 2 ^ 43)) = true := by
  decide +kernel

theorem rowsAt_sound {U P : ℚ} {k} (h : rowsAt U P k = true) :
    ∃ L, (∀ J : Finset (Fin 256), SJ (th U) J ≤ (bnd L (256 - #J) : ℝ)) ∧ k L = true := by
  obtain ⟨L, hL⟩ := build_sound h
  rw [Bool.and_eq_true] at hL
  refine ⟨L, fun J => block_sound' hL.1 _ (by omega) J ?_, hL.2⟩
  have : #J ≤ 256 := by simpa using card_le_univ J
  omega

theorem held_win {u : ℝ} {P : ℚ} {M m w j : ℕ} (h8 : u ≤ 10 ^ 8) (hw : M * w = 256) (hm : 0 < m) (hj : m + j ≤ M) (hM : M ≤ 256)
    (hx : 1 / 2 ≤ u / m) (P0 : (0 : ℝ) ≤ P) (hP : 2 * 3.141593 * (u / m) ≤ P ^ 2) (n j0 : ℕ) (J : Finset (Fin 256)) :
    Held n j0 j (th u) J (win P M m w (256 - #J) ^ n : ℚ) := by
  have hu : 0 < u := (div_pos_iff_of_pos_right (Nat.cast_pos.2 hm)).1 (by linarith)
  have h := held_window (th_nonneg u) (th_le_th_zero hu) (one_le_th_zero hu) (th_pow_le' hu (by linarith) le_rfl)
    (sum_th_pow h8 hm (by omega) hx P0 hP) hw hm hj n j0 J
  unfold win
  push_cast
  exact h

theorem held1 {L} (h : ∀ J : Finset (Fin 256), SJ (th (134.6 : ℚ)) J ≤ (bnd L (256 - #J) : ℝ)) (J : Finset (Fin 256)) :
    Held 5 1 1 (th (134.6 : ℚ)) J (bound1 L (256 - #J)) := by
  unfold bound1
  split_ifs
  · exact held_win (by norm_num) rfl (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) _ _ J
  · have := held_shift (z := 368876700) (p := 29.08) (r := 1 / 1280) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (h J) 5 1 1
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using this

theorem held2 {L} (h : ∀ J : Finset (Fin 256), SJ (th (30885200 : ℚ)) J ≤ (bnd L (256 - #J) : ℝ)) (J : Finset (Fin 256)) :
    Held 6 100 28 (th (30885200 : ℚ)) J (bound2 L (256 - #J)) := by
  unfold bound2
  split_ifs
  iterate 4 exact held_win (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ J
  have := held_shift (z := 8595) (p := 13930.44) (r := 7 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (h J) 6 100 28
  simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using this

theorem whole_eq (L1 L2 : List Smoothing.Row) :
    ∑ J : Finset (Fin 256) with J ≠ univ, (bound2 L2 (256 - #J) : ℝ) * ((bound1 L1 (256 - #J) : ℝ) / (q ^ (256 - #J)) ^ 5) = whole L1 L2 := by
  have e (J : Finset (Fin 256)) : (if J ≠ univ then (bound2 L2 (256 - #J) : ℝ) * ((bound1 L1 (256 - #J) : ℝ) / (q ^ (256 - #J)) ^ 5) else 0) =
      (part L1 L2 #J : ℝ) := by
    have : J = univ ↔ #J = 256 := by rw [← card_eq_iff_eq_univ, Fintype.card_fin]
    simp only [part, ne_eq, this, ite_not]
    split_ifs <;> push_cast <;> rfl
  rw [sum_filter, sum_congr rfl fun J _ => e J, whole, sum_map_range, ← powerset_univ,
    sum_powerset_apply_card fun j => (part L1 L2 j : ℝ), card_univ, Fintype.card_fin, Rat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Nat.choose_eq_descFactorial_div_factorial, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]

/-- Bounds for both parts at each ideal, with a small sum. -/
theorem bounds : ∃ b1 b2 : Finset (Fin 256) → ℝ, (∀ J, Held 5 1 1 (th (134.6 : ℚ)) J (b1 J)) ∧ (∀ J, Held 6 100 28 (th (30885200 : ℚ)) J (b2 J)) ∧
    ∑ J with J ≠ univ, b2 J * (b1 J / (q ^ (256 - #J)) ^ 5) ≤ 3 / 2 ^ 43 := by
  obtain ⟨L1, h1, h⟩ := rowsAt_sound checked
  obtain ⟨L2, h2, h⟩ := rowsAt_sound h
  refine ⟨_, _, held1 h1, held2 h2, (whole_eq L1 L2).trans_le ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  rwa [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat] at this

end Glaze.Game.Signing.Dropped
