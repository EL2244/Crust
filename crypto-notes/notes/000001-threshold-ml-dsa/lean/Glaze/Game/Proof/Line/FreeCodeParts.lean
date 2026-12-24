import Glaze.Game.Proof.Line.Shift
/-! # Code for shifts, the cap and the height -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val MeasureTheory Real
open Cost.Leak (expNeg squared held_lt fits abs_div_le abs_lt_of weight_sized squared_le exp_made ex_map)
open Cost.Nilas (lib ex_bind')
open Data (code)
namespace Free

/-! ## Shifts -/
theorem short_made : Cost.Made 100 fun c => ∀ E (a : ℕ) (b : ℤ) w, int (P + a) b w → a ≤ 100 → Ev E w (short b) (int (a + 645)) c 300000 :=
  ⟨_, fun E a b w p ha => (((ev_id p).via (ev_num (P - 640) 18) (shift_made.spec (P + a) 18 E b (P - 640))).mono
      (fun _ => sized_le (by unfold P; omega)) (by unfold P; omega)),
    Sized.out.trans (by decide +kernel)⟩
/-- The lower end of a range, on the number of places. -/
theorem low_made : Cost.Made 80 fun c => ∀ E (k : ℕ), k < 2 ^ 20 → Ev E (num k) (-2 ^ k : ℤ) (int (k + 5)) c (k + 100) :=
  ⟨_, fun E k hk => ((((ev_num 1 2).shl (ev_id (held_lt hk)) le_rfl).once (f := fun n : ℕ => -(n : ℤ)) (r' := sized _) fun _ => inferInstance).as
      (r' := int (k + 5)) (e' := (-2 ^ k : ℤ)) fun _ u => ⟨by rw [u.1]; norm_num, u.2.trans (by omega)⟩).le (by omega),
    Sized.out.trans (by decide +kernel)⟩

/-! ## Constants -/
theorem fix_lt {x : ℝ} {k j : ℕ} (h : |x| ≤ 2 ^ j) : (fix k x).natAbs < 2 ^ (k + j + 1) := by
  have e : |fix k x| ≤ 2 ^ (k + j) := by
    rw [abs_le] at h ⊢
    have p : (0 : ℝ) < 2 ^ k := by positivity
    exact ⟨Int.le_floor.2 (by push_cast; rw [pow_add]; nlinarith), Int.floor_le_iff.2 (by push_cast; rw [pow_add]; nlinarith)⟩
  rw [Int.abs_eq_natAbs] at e
  have : (fix k x).natAbs ≤ 2 ^ (k + j) := by exact_mod_cast e
  exact this.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
theorem end_lt {s : ℕ} (h : endAt s ≤ endAt 63) : (fix 640 (endAt s)).natAbs < 2 ^ 646 := fix_lt (j := 5) (by
  rw [abs_of_nonneg (Prem.end_spec s).1]; linarith [Prem.ends_mem.2])
theorem peak_lt : (fix 640 (exp (1 / 2) / 16)).natAbs < 2 ^ 641 := fix_lt (j := 0) (by
  have := exp_one_lt_d9; have := exp_le_exp.2 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  rw [abs_of_pos (by positivity)]; linarith)
theorem chi_crude : ∫ r in Set.Ioi 0, chiDensity 257 r ≤ 2 ^ 31 * (16 * exp (-1 / 2)) ^ 256 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ 31 * (16 * exp (-1 / 2)) ^ 256 := ⟨_, rfl⟩
  have one (r : ℝ) : chiDensity 257 r ≤ M * exp (-r) := by
    have a := pow_le_pow_left₀ (by positivity) ((le_of_eq (sub_add_cancel _ 1).symm).trans (add_one_le_exp (7 / 2048 * r ^ 2 - 1))) 128
    rw [← exp_nat_mul, mul_pow, ← pow_mul] at a
    have b : exp ((128 : ℕ) * (7 / 2048 * r ^ 2 - 1)) * exp (-r ^ 2 / 2) ≤ exp (4 : ℕ) * (exp (-1 / 2) ^ 256 * exp (-r)) := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]; refine exp_le_exp.2 ?_; push_cast; nlinarith [sq_nonneg (r - 8)]
    have c := Prem.exp_nat_le 4
    have d : (2.72 : ℝ) ^ 4 ≤ (7 / 2048) ^ 128 * (2 ^ 31 * 16 ^ 256) := by norm_num
    have e : (0 : ℝ) < exp (-1 / 2) ^ 256 * exp (-r) := by positivity
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (7 / 2048) ^ 128 by positivity)
    calc _ = (7 / 2048) ^ 128 * r ^ (2 * 128) * exp (-r ^ 2 / 2) := by rw [chiDensity, mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans (b.trans (mul_le_mul_of_nonneg_right (c.trans d) e.le))
      _ = _ := by rw [hM, mul_pow]; simp only [mul_assoc]
  rw [← hM, ← mul_one M, ← integral_exp_neg_Ioi_zero, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun r => mul_nonneg (Even.pow_nonneg (by decide) r) (exp_pos _).le)
    ((integrableOn_exp_neg_Ioi 0).const_mul M) (.of_forall one)
/-- The bound of the coin for the radius. -/
def ceiling (far : Bool) : ℤ :=
  fix 640 (2 ^ 10 * (if far then 2⁻¹ ^ 77 else 1) * (∫ r in Set.Ioi 0, chiDensity 257 r) / (16 * exp (-1 / 2)) ^ 256)
theorem ceiling_lt (far : Bool) : (ceiling far).natAbs < 2 ^ 682 := fix_lt (j := 41) (by
  have a := chi_crude
  have b : 0 ≤ ∫ r in Set.Ioi 0, chiDensity 257 r := integral_nonneg fun r => mul_nonneg (Even.pow_nonneg (by decide) r) (exp_pos _).le
  have c : (0 : ℝ) < (16 * exp (-1 / 2)) ^ 256 := by positivity
  have d : (0 : ℝ) ≤ (if far then 2⁻¹ ^ 77 else 1) ∧ (if far then 2⁻¹ ^ 77 else 1 : ℝ) ≤ 1 := by split_ifs <;> norm_num
  generalize (∫ r in Set.Ioi 0, chiDensity 257 r) = Z at *
  generalize ((16 : ℝ) * exp (-1 / 2)) ^ 256 = M at *
  generalize (if far then 2⁻¹ ^ 77 else 1 : ℝ) = m at *
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) d.1) b) c.le), div_le_iff₀ c]
  nlinarith [mul_le_mul_of_nonneg_right d.2 b])

/-! ## The cap and the height -/
theorem ev_sub {E : Library} {v : Val} {x y a b m m' : ℕ} {c c' : Cost.Code} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x - y) (sized a) (ap .sub c c') (m + m' + 1 + (a + b) + 1) := inferInstance
theorem rest_made : Cost.Made 1200 fun c => ∀ E (s : ℤ) w, int 661 s w → Ev E w (power127 (2 ^ 640 - (s ^ 2 / 2 ^ 640).toNat)) (sized 642) c 7800000 :=
  ⟨_, fun E s w p => by
    have : Has _ s w := ⟨p⟩
    have A := (inferInstance : Ev E w (s ^ 2 / 2 ^ 640).toNat (sized _) _ _)
    have O := (inferInstance : Ev E w (2 ^ 640 : ℕ) (sized _) _ _)
    exact ((ev_sub O A).comp fun z q => power127_made.spec E _ z q (Nat.sub_le ..)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem cap_made : Cost.Made 1400 fun c => ∀ E (u : ℤ) w, int (P + 16) u w → Ev E w (cap u) (sized 642) c 8200000 :=
  ⟨_, fun E u w p => by
    unfold cap
    exact ((short_made.spec E 16 u w p (by decide)).comp (rest_made.spec E _)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem eighth_made : Cost.Made 60 fun k => ∀ E (e : ℕ) w, Leak.weight e w → Ev E w (squared 8 e) Leak.weight k 3400000 := by
  refine ⟨upTo 8 .id (ap .shr (ap .mul .snd .snd) (.num 640)), fun E e w p => ?_, Sized.out.trans (by decide +kernel)⟩
  refine (Ev.upTo (n := 8) (m := 414000) (fun i => Leak.weight (squared i e)) (ev_id p) (fun _ => id) (fun i hi s h => ?_) fun _ => id).le (by decide +kernel)
  have : Has _ (squared i e) s := ⟨weight_sized h⟩
  exact ((inferInstance : Ev E (.pair (.pair w (num i)) s) (squared i e * squared i e / 2 ^ 640) (sized _) _ _).as
    fun _ z => ⟨z.1, squared_le p.2 (i + 1)⟩).le (by decide +kernel)
theorem height_made : Cost.Made 2600 fun c => ∀ E (r : ℤ) w, int 651 r w → Ev E w (height r) (sized 642) c 41000000 :=
  ⟨_, fun E r w p => by
    have : Has _ r w := ⟨p⟩
    have X := ((inferInstance : Ev E w (r ^ 2 / 2 ^ 649).toNat (sized _) _ _).comp fun z q =>
      exp_made.spec E _ z (sized_le (by decide +kernel) q)).as fun _ => weight_sized
    have C := (const_made peak_lt).spec E w
    have Y := (inferInstance : Ev E w (r.toNat * expNeg (r ^ 2 / 2 ^ 649).toNat / 2 ^ 640 * (fix 640 (exp (1 / 2) / 16)).toNat / 2 ^ 640) (sized _) _ _)
    exact (((Y.once (f := fun y : ℕ => min y (2 ^ 640)) (r' := sized _) fun _ => inferInstance).comp
      fun z q => eighth_made.spec E _ z ⟨q.1, min_le_right ..⟩).as fun _ => weight_sized).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem beyond_made : Cost.Made 1700 fun c => ∀ E (r : ℤ) w, int 651 r w → Ev E w (Beyond r) (sized 2) c 13000 :=
  ⟨_, fun E r w p => by
    have : Has _ r w := ⟨p⟩
    have A := (const_made (end_lt (Prem.sum_piece le_rfl).1)).spec E w
    have B := (const_made (end_lt (s := 63) le_rfl)).spec E w
    exact (inferInstance : Ev E w (r < fix 640 (endAt 0) ∨ fix 640 (endAt 63) ≤ r) (sized _) _ _).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

end Free
end Glaze.Game.Line
