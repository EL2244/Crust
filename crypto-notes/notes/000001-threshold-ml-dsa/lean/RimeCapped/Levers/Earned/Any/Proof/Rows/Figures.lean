import RimeCapped.Levers.Earned.Any.Proof.Rows.Rest
/-! # The terms of the theorem at row 5 -/
set_option exponentiation.threshold 600
namespace RimeCapped.Levers.Earned.AnySet.Rows
open Real Common Levers.Row RimeCapped.Num
open Levers.Any
open RimeCapped.Rows (two_rpow half_pow_le)
open RimeCapped.Any.Rows (exp_small near_power gather)
open Levers.Rows (offers_nonneg topRate_nonneg widen)
open Earned.Rows (e1_near narrow expDown_lm)

/-- The exponent as a rational number. -/
def powerQ (_ : Ints) : ℚ := (1 - 1 / (picked.a * (1 - 1 / picked.R))) * (1 - 1 / 2 ^ 14)
theorem power_eq (r : Ints) : power = powerQ r := by unfold power powerQ; push_cast; rfl
theorem shown_ok : ∀ r ∈ rows, ((r.shape.N - r.T + 1) * (2 ^ 44 : ℕ) ≤ 2 ^ 47 ∧ r.T ≤ 7 ∧ r.m ≤ 40 ∧ 0 < r.lm ∧ side r ≤ 1 / 2 ^ 12 ∧ r.nl ≤ 2 ^ 12) ∧
    (1 / 10 ≤ shown.factor ∧ shown.factor ≤ 2 ∧ 0 ≤ shown.flip ∧ shown.flip ≤ 4 ∧ 0 < shown.pass) ∧
    (0 < Earned.Rows.gap r.toInts (expDown (r.lm / 2 ^ 16)) ∧ 1 + 1 / Earned.Rows.gap r.toInts (expDown (r.lm / 2 ^ 16)) ≤ expDown (shown.flip * lnTwoDown)) ∧
    (shown.factor + 204 * (1 - powerQ r) - shown.lost ≤ 0 ∧
      expUp ((shown.factor + 204 * (1 - powerQ r) - shown.lost) * lnTwoDown) ≤ shown.pass) ∧
    99 / 100 ≤ 1 - 1 / (picked.a * (1 - 1 / picked.R) : ℚ) ∧ 0 ≤ 1 / (picked.a * (1 - 1 / picked.R) : ℚ) := by decide +kernel

variable {r : Ints} (hr : r ∈ rows) (t : Programs r) (C : {U : Finset (Fin r.shape.N) // U.card = r.T - 1}) {n f : ℝ}
include hr
theorem attempts_le : (holders (r.sharing t C) : ℝ) * (2 ^ 44 : ℕ) ≤ 2 ^ 47 := by exact_mod_cast (shown_ok r hr).1.1
theorem good_le : Any.goodTerm (r.choice n f) (r.sharing t C) ≤ 42 / 2 ^ 130 := by
  have k := (Nat.cast_le (α := ℝ)).2 (card_small hr t C)
  push_cast at k
  have e := exp_small ((mul_le_mul_of_nonneg_right k (show (0 : ℝ) ≤ 2816 / 2 ^ 80 by norm_num)).trans (by norm_num))
  have p := near_power (x := (((40 : ℕ) : ℝ) + 1) / 2 ^ 130) (c := 41) (by norm_num) (by norm_num) (by norm_num)
  exact (mul_le_mul e p (rpow_nonneg (by norm_num) _) (by norm_num)).trans (by norm_num)
theorem over_le (ho : Offers) (ht : Last) : 0 ≤ Any.overTerm r.shape.ℓ (r.sharing t C) ∧ Any.overTerm r.shape.ℓ (r.sharing t C) ≤ 1 / 2 ^ 126 := by
  have a := ho r hr t; have c := offers_nonneg (r.row t); have d := topRate_nonneg (r.row t)
  have e : (0 : ℝ) ≤ r.ng * (2 ^ 44 : ℕ) := by positivity
  have k : 0 ≤ Levers.overTerm (r.row t) ∧ Levers.overTerm (r.row t) ≤ 8 * (r.ng * (2 ^ 44 : ℕ)) * topRate (r.row t) := by
    rw [Levers.overTerm, show ((r.row t).g : ℕ) = r.ng from PNat.toPNat'_coe (counts_pos r hr).1]
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left a (mul_nonneg e d)]⟩
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_pos two_pos _).le k.1),
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k.2 (pow_pos two_pos _).le) (Nat.cast_nonneg _)).trans (ht r hr t)⟩
omit hr in
theorem draw_le (h : n + f ≤ 1 / 2 ^ 59) : Any.drawLoss (r.choice n f) (r.sharing t C) ≤ side r - 1 / 2 ^ 98 := by
  have e : (0 : ℝ) ≤ ((r.shape.N - r.T + 1 : ℕ) : ℝ) * (2 ^ 44 : ℕ) := by positivity
  show (2 : ℝ) ^ (r.shape.N - r.T + 1) * (2816 / 2 ^ 80) + ((r.shape.N - r.T + 1 : ℕ) : ℝ) * (2 ^ 44 : ℕ) * (n + f + 1 / 2 ^ 500) ≤ _
  unfold side
  generalize r.shape.N - r.T + 1 = g at *
  push_cast
  linarith [mul_le_mul_of_nonneg_left (add_le_add h (half_pow_le (show 70 ≤ 500 by norm_num))) e]
theorem side_le : (side r : ℝ) ≤ 1 / 2 ^ 12 := by
  have := (Rat.cast_le (K := ℝ)).2 (shown_ok r hr).1.2.2.2.2.1; push_cast at this; exact this
theorem end_le : Any.endLoss (r.choice n f) (r.sharing t C) ≤ 1 / 2 ^ 98 := by
  have a := attempts_le hr t C; have b := e1_near r.toInts n f
  show (2 ^ 25 : ℝ) * holders (r.sharing t C) * (2 ^ 44 : ℕ) * ((r.toInts.choice n f).e1 - 1) + 2816 / 2 ^ 110 ≤ _
  nlinarith [mul_le_mul a b.2 (by linarith) (by norm_num)]
theorem flip_le : 1 ≤ flip (r.row t) .released ∧ flip (r.row t) .released ≤ 2 ^ (shown.flip : ℝ) := by
  obtain ⟨-, ⟨-, -, f0, f4, -⟩, ⟨k1, k2⟩, -⟩ := shown_ok r hr
  obtain ⟨g0, k0, -⟩ := counts_pos r hr
  have z : 0 ≤ shown.flip * lnTwoDown := mul_nonneg f0 (by norm_num [lnTwoDown])
  have d := expDown_le (x := shown.flip * lnTwoDown) (by linarith)
  have k1' := (Rat.cast_lt (K := ℝ)).2 k1; have k2' := (Rat.cast_le (K := ℝ)).2 k2
  have M := expDown_lm r.toInts
  have e : ((r.row t).k < (r.row t).g) = (r.nk < r.ng) := by
    rw [← PNat.coe_lt_coe, show ((r.row t).k : ℕ) = r.nk from PNat.toPNat'_coe k0, show ((r.row t).g : ℕ) = r.ng from PNat.toPNat'_coe g0]
  have le : (Earned.Rows.gap r.toInts (expDown (r.lm / 2 ^ 16)) : ℝ) ≤ if (r.row t).k < (r.row t).g then min ((r.row t).M - 1) ((r.row t).k * ((r.row t).M - 1) - 1)
      else (r.row t).M - 1 := by
    simp only [e, Earned.Rows.gap, show ((r.row t).k : ℕ) = r.nk from PNat.toPNat'_coe k0]
    split_ifs
    · rw [Rat.cast_min, Rat.cast_sub, Rat.cast_sub, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast]; gcongr
    · rw [Rat.cast_sub, Rat.cast_one]; gcongr
  rw [Rat.cast_add, Rat.cast_div, Rat.cast_one] at k2'
  rw [Rat.cast_zero] at k1'
  rw [Rat.cast_mul] at d
  refine ⟨le_add_of_nonneg_right (one_div_nonneg.2 (k1'.le.trans le)), (add_le_add le_rfl (one_div_le_one_div_of_le k1' le)).trans ?_⟩
  rw [two_rpow]
  exact k2'.trans (d.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left lnTwoDown_le (by exact_mod_cast f0))))
theorem lost_le : 2 ^ (shown.factor : ℝ) * (1 / 2 ^ 204) ^ power / shown.pass ≤ (2 : ℝ) ^ (shown.lost - 204 : ℝ) := by
  obtain ⟨-, ⟨-, -, -, -, p0⟩, -, ⟨k1, k2⟩, -⟩ := shown_ok r hr
  have u := exp_le_expUp (x := (shown.factor + 204 * (1 - powerQ r) - shown.lost) * lnTwoDown)
    ((mul_nonpos_of_nonpos_of_nonneg k1 (by norm_num [lnTwoDown])).trans_lt (by norm_num))
  have k1' := (Rat.cast_le (K := ℝ)).2 k1; have k2' := (Rat.cast_le (K := ℝ)).2 k2
  push_cast at u k1'
  have e : (1 / 2 ^ 204 : ℝ) = 2 ^ (-204 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  rw [div_le_iff₀ (by exact_mod_cast p0), e, ← rpow_mul zero_le_two, power_eq r, two_rpow, two_rpow, two_rpow, ← exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.trans k2') (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonpos_left lnTwoDown_le k1']
theorem old_le {Qh : ℕ} (h : Qh ≤ 2 ^ 128) :
    0 ≤ Any.oldTerm (r.choice n f) (r.sharing t C) Qh ∧ Any.oldTerm (r.choice n f) (r.sharing t C) Qh ≤ 1 / 2 ^ 130 := by
  have a := attempts_le hr t C; have b := e1_near r.toInts n f; have m := (shown_ok r hr).1.2.2.1
  have h' : (Qh : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  have a' : ((r.nl : ℕ) : ℝ) * (holders (r.sharing t C) * (2 ^ 44 : ℕ)) ≤ 2 ^ 60 :=
    (mul_le_mul (show (r.nl : ℝ) ≤ 2 ^ 12 by exact_mod_cast (shown_ok r hr).1.2.2.2.2.2) a (by positivity) (by norm_num)).trans (by norm_num)
  have e : (16 : ℝ) ^ (((5 * r.m : ℕ) : ℤ) - 1536) ≤ 1 / 2 ^ 400 :=
    (zpow_le_zpow_right₀ (by norm_num) (show _ ≤ (-100 : ℤ) by omega)).trans (by norm_num)
  have e4 : (r.toInts.choice n f).e1 ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith [b.1]) (by norm_num at b; linarith [b.2]) 4
  have e0 : 0 ≤ (r.toInts.choice n f).e1 ^ 4 := pow_nonneg (by linarith [b.1]) 4
  have y : (0 : ℝ) ≤ ((r.nl : ℕ) : ℝ) * (holders (r.sharing t C) * (2 ^ 44 : ℕ)) := by positivity
  have z : (0 : ℝ) ≤ Qh + ((r.nl : ℕ) : ℝ) * (holders (r.sharing t C) * (2 ^ 44 : ℕ)) := by positivity
  have z' : (0 : ℝ) ≤ (16 : ℝ) ^ (((5 * r.m : ℕ) : ℤ) - 1536) := by positivity
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg y z) e0) z', le_trans
    (mul_le_mul (mul_le_mul (mul_le_mul a' (add_le_add h' a') z (by norm_num)) e4 e0 (by norm_num)) e z' (by norm_num)) (by norm_num)⟩
theorem front_le {Qh k : ℕ} (h : Qh ≤ 2 ^ 128) (hk : k ≤ 2 ^ 64) : onceTerm Qh k + Any.guessTerm (r.sharing t C) Qh k ≤ 1 / 2 ^ 130 := by
  have a := attempts_le hr t C; have T : (r.T : ℝ) ≤ 7 := by exact_mod_cast (shown_ok r hr).1.2.1
  have h' : (Qh : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  have k' : (k : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hk
  show onceTerm Qh k + (k * Qh / 2 ^ 382 + 2 * r.T * holders (r.sharing t C) * (2 ^ 44 : ℕ) * Qh / 2 ^ 512 + holders (r.sharing t C) * (2 ^ 44 : ℕ) / 2 ^ 256 : ℝ) ≤ _
  rw [mul_assoc (2 * r.T : ℝ), onceTerm]
  have z : (0 : ℝ) ≤ holders (r.sharing t C) * (2 ^ 44 : ℕ) := by positivity
  generalize (holders (r.sharing t C) * (2 ^ 44 : ℕ) : ℝ) = y at a z
  calc _ ≤ ((2 ^ 64) ^ 2 / 2 ^ 385 + 3 * (2 ^ 128) ^ 2 / 2 ^ 513 +
        (2 ^ 64 * 2 ^ 128 / 2 ^ 382 + 2 * 7 * 2 ^ 47 * 2 ^ 128 / 2 ^ 512 + 2 ^ 47 / 2 ^ 256) : ℝ) := by gcongr
    _ ≤ _ := by norm_num
theorem core_le (ho : Offers) (ht : Last) (hk : Costs) (h : n + f ≤ 1 / 2 ^ 59) (w : Win) {Qh : ℕ} (hQ : Qh ≤ 2 ^ 128) {key target : ℝ}
    (k0 : 0 ≤ key) (t0 : 0 ≤ target) : Any.coreBound (r.choice n f) r.shape.ℓ (r.sharing t C) w Qh key target ≤
      63 / 2 ^ 130 + 2 ^ (shown.factor : ℝ) * (key ^ power + flip (r.row t) w * target ^ power) := by
  obtain ⟨-, ⟨f0, f2, -, f4, -⟩, -, -, a1, a2⟩ := shown_ok r hr
  have a1' := (Rat.cast_le (K := ℝ)).2 a1; have a2' := (Rat.cast_le (K := ℝ)).2 a2
  have f0' := (Rat.cast_le (K := ℝ)).2 f0; have f2' := (Rat.cast_le (K := ℝ)).2 f2; have f4' := (Rat.cast_le (K := ℝ)).2 f4
  push_cast at a1' a2' f0' f2' f4'
  have o := over_le hr t C ho ht; have d := old_le (n := n) (f := f) hr t C hQ
  have φ : 1 ≤ flip (r.row t) w ∧ flip (r.row t) w ≤ 16 := by
    cases w
    · exact ⟨le_rfl, by show (1 : ℝ) ≤ 16; norm_num⟩
    · exact ⟨(flip_le hr t).1, (flip_le hr t).2.trans ((rpow_le_rpow_of_exponent_le one_le_two f4').trans (by norm_num))⟩
  have s : 0 ≤ Any.stopTerm (r.sharing t C) ∧ Any.stopTerm (r.sharing t C) ≤ 1 / 2 ^ 250 :=
    ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num),
      (div_le_div_of_nonneg_right (attempts_le hr t C) (by norm_num)).trans (by norm_num)⟩
  have δ0 : (0 : ℝ) ≤ 1 / 2 ^ 300 := by positivity
  have δ1 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 250 := half_pow_le (by norm_num)
  have g := gather (δ := 1 / 2 ^ 300 + Any.stopTerm (r.sharing t C) + 1 / 2 ^ 250) (by linarith [s.1, show (0 : ℝ) ≤ 1 / 2 ^ 250 by positivity])
    (by linarith [s.2, show (1 : ℝ) / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ 1 / 2 ^ 200 by norm_num]) (good_le (n := n) (f := f) hr t C) (draw_le t C h) (side_le hr)
    (add_nonneg o.1 d.1) ((add_le_add o.2 d.2).trans (by norm_num)) (hk r hr t C n f) (end_le (n := n) (f := f) hr t C) k0 t0 s.1 s.2 φ.1 φ.2 a1'
    (sub_le_self _ a2') f0' f2'
  have v := widen (Λ := Any.drawLoss (r.choice n f) (r.sharing t C)) (L := Any.loss (r.sharing t C) (r.choice n f) / (r.choice n f).a)
    (E := Any.endLoss (r.choice n f) (r.sharing t C)) δ0 (add_nonneg o.1 d.1) k0 t0 s.1 (zero_le_one.trans φ.1) (le_trans (by norm_num) a1')
  refine le_trans ?_ g
  rw [add_right_comm _ (Any.goodTerm _ _)]
  exact le_of_eq_of_le (add_right_comm ..) (add_le_add_left v _)
omit hr

theorem rowsFit_of' (hf : Fits) (hp : ∀ r ∈ rows, 1 ≤ r.D) : RowsFit := fun r hr t ht =>
  ⟨hf r hr t ht, ⟨rfl, rfl, rfl, show 1 ≤ 4 by norm_num, .inl ⟨hp r hr, by simp [Earned.Ints.price]⟩⟩, (flip_le hr t).2, lost_le hr⟩
theorem figures_of (hu : AnySet.Unforgeable) (hf : RowsFit) (ho : Offers) (ht : Last) (hk : Costs) : AnySet.Figures := by
  intro r hr t hs C n f h D hD U w 𝒜 q k hc hQ hn B
  have k0 : 0 ≤ Any.keyTerm D w B := by unfold Any.keyTerm; split_ifs <;> exact abs_nonneg _
  refine (hu _ _ _ ((hf r hr t hs).1 C n f) _ _ (hf r hr t hs).2.1 D hD U w 𝒜 q k hc).1.trans
    ((add_le_add (front_le hr t C hQ (show 4 * k ≤ 2 ^ 64 by omega)) (core_le hr t C ho ht hk h w hQ k0 ENNReal.toReal_nonneg)).trans_eq ?_)
  rw [← add_assoc]; congr 1; norm_num
end RimeCapped.Levers.Earned.AnySet.Rows
