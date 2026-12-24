import RimeCapped.Witness.AlgebraCombine
/-! # The high bits of the sums -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row}

theorem high_of_int {a : ℤ} (h0 : 0 ≤ a) (h1 : a < 8380416) :
    useHint false (a : Fq) = (((a + 261888 - 1) / 523776 : ℤ) : ZMod 16) := by
  have v : (((a : Fq).val : ℕ) : ℤ) = a := val_of_int rfl h0 (by omega)
  have u : useHint false (a : Fq) = (((decompose (a : Fq)).1 : ℤ) : ZMod 16) := rfl
  rw [u]
  rcases decompose_cases (a : Fq) with c | c <;> rw [v] at c
  · rw [show (a + 261888 - 1) / 523776 = (decompose (a : Fq)).1 by omega]
  · rw [show (a + 261888 - 1) / 523776 = 16 by omega, c.2.1]; decide
/-- The centred refinement at the place p. -/
def fineAt (I : Places ρ.m) (r : ρ.Fine) (p : Place) : ℤ :=
  ∑ i with p ∈ I.1 ∧ number I p = i.val, (((r i + (ρ.L'' / 2 : ℕ)).val : ℤ) - (ρ.L'' / 2 : ℕ))
/-- The value a of step 5 before it is reduced modulo q - 1. -/
def lifted (A : Mat) (e : Fin ρ.J) (I : Places ρ.m) (k : ρ.Index) (r : ρ.Fine) (p : Place) : ℤ :=
  ρ.dA * (k p).val + ρ.dB * fineAt I r p + moved A e p
theorem highs_apply (A : Mat) (e : Fin ρ.J) (I : Places ρ.m) (k : ρ.Index) (r : ρ.Fine) (p : Place) :
    highs A e I k r p = (((lifted A e I k r p % 8380416 + 261888 - 1) / 523776 : ℤ) : ZMod 16) := rfl
theorem highs_eq (A : Mat) (e : Fin ρ.J) (I : Places ρ.m) (k : ρ.Index) (r : ρ.Fine) :
    highs A e I k r = highBits fun p => ((lifted A e I k r p % 8380416 : ℤ) : Fq) := funext fun p =>
  (highs_apply ..).trans (high_of_int (by omega) (by omega)).symm
/-- A sum of indices, times the step, is the sum of the points modulo q - 1. -/
theorem step_sum (h : (ρ.L : ℕ) ∣ 523776) {ι : Type} (s : Finset ι) (k : ι → ZMod (16 * ρ.L)) :
    ∃ n : ℤ, (ρ.dA * (∑ l ∈ s, k l).val : ℤ) = ∑ l ∈ s, (ρ.dA * (k l).val : ℤ) + 8380416 * n := by
  have e : ((∑ l ∈ s, ((k l).val : ℤ) : ℤ) : ZMod (16 * ρ.L)) = (((∑ l ∈ s, k l).val : ℤ) : ZMod (16 * ρ.L)) := by simp
  obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have d : (ρ.dA : ℤ) * ρ.L = 523776 := by exact_mod_cast dA_mul h
  refine ⟨n, ?_⟩
  rw [← mul_sum, sub_eq_iff_eq_add'.1 hn]
  push_cast
  linear_combination (16 * n) * d
theorem highs_add_pad (h : (ρ.L : ℕ) ∣ 523776) (A : Mat) (e : Fin ρ.J) (I : Places ρ.m) (k : ρ.Index) (r : ρ.Fine) (d : Top) :
    highs A e I (k + pad 0 d) r = highs A e I k r + d := funext fun p => by
  obtain ⟨n, hn⟩ := step_sum h univ ![k p, pad 0 d p]
  have d' : (ρ.dA : ℤ) * ρ.L = 523776 := by exact_mod_cast dA_mul h
  have l : lifted A e I (k + pad 0 d) r p = lifted A e I k r p + 523776 * (d p).val + 8380416 * n := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, val_pad, Pi.zero_apply, ZMod.val_zero, zero_add] at hn
    rw [lifted, lifted, Pi.add_apply, hn]
    push_cast
    linear_combination ((d p).val : ℤ) * d'
  have c : d p = (((d p).val : ℤ) : ZMod 16) := by simp
  rw [Pi.add_apply, highs_apply, highs_apply, l]
  generalize ((d p).val : ℤ) = y at c ⊢
  rw [c, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub]
  generalize lifted A e I k r p = x
  push_cast
  omega
/-- Whoever adds to the indices after seeing them sets w₁ at will. -/
theorem highs_pad : ∀ ρ : Row, (ρ.L : ℕ) ∣ 523776 → ∀ A e (I : Places ρ.m) k r w,
    highs A e I (k + pad 0 (w - highs A e I k r)) r = w := fun _ h A e I k r w => by rw [highs_add_pad h, add_sub_cancel]

/-! ## One party at one place -/
theorem one_step {d P F r : ℤ} (hd : 0 < d) (dQ : d ∣ 8380416) (dP : d ∣ P) (dF : d ∣ F) (P0 : 0 ≤ P) (P1 : P < 8380416) (F1 : F < 8380416)
    (hr : |r| < 8380417) (e : F = (P + r) % 8380417) : ∃ w x, P + d * ((r + d / 2) / d) = F + 8380416 * w + x ∧ -1 ≤ x ∧ x ≤ 2 := by
  obtain ⟨w, hw, w0, w1⟩ : ∃ w, r = F - P + 8380416 * w + w ∧ -1 ≤ w ∧ w ≤ 1 :=
    ⟨(P + r) / 8380417, by omega, by rw [abs_lt] at hr; omega, by rw [abs_lt] at hr; omega⟩
  obtain ⟨j, hj⟩ : d ∣ F - P + 8380416 * w := (dF.sub dP).add (dQ.mul_right w)
  refine ⟨w, d * ((w + d / 2) / d), ?_, ?_⟩
  · rw [hw, hj, show d * j + w + d / 2 = w + d / 2 + d * j by ring, Int.add_mul_ediv_left _ _ hd.ne']
    linear_combination -hj
  · rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | c
    · omega
    · omega
    · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
theorem abs_step {d r g : ℤ} (hd : 0 < d) (hr : |r| ≤ g) : |(r + d / 2) / d| ≤ g / d + 1 := by
  rw [abs_le] at hr ⊢
  constructor
  · refine Int.le_ediv_of_mul_le hd ?_
    have := Int.lt_ediv_add_one_mul_self g hd
    have : 0 ≤ d / 2 := by omega
    linarith
  · rw [← Int.add_ediv_of_dvd_right (dvd_refl d) |>.trans (congrArg _ (Int.ediv_self hd.ne'))]
    exact Int.ediv_le_ediv hd (by omega)
theorem centre_val {n : ℕ+} {S : ℤ} (h : 2 * |S| < n) : ((((S : ZMod n) + (n / 2 : ℕ)).val : ℕ) : ℤ) - (n / 2 : ℕ) = S := by
  have : ((S : ZMod n) + (n / 2 : ℕ)) = ((S + (n / 2 : ℕ) : ℤ) : ZMod n) := by rw [Int.cast_add, Int.cast_natCast]
  rw [this, ZMod.val_intCast, Int.emod_eq_of_lt (by cases abs_cases S <;> omega) (by cases abs_cases S <;> omega), add_sub_cancel_right]
theorem fineAt_sum {T : ℕ} (I : Places ρ.m) (r : Fin T → Vec 6 ℤ) (p : Place)
    (h : 2 * |∑ l, (r l p + ρ.dB / 2) / ρ.dB| < ρ.L'') :
    fineAt I (∑ l, steps I (r l)) p = if p ∈ I.1 then ∑ l, (r l p + ρ.dB / 2) / ρ.dB else 0 := by
  split_ifs with hp
  · rw [fineAt, sum_eq_single_of_mem ⟨number I p, number_lt I hp⟩ (by simp [hp]) fun i hi ne => absurd (Fin.ext (mem_filter.1 hi).2.2.symm) ne,
      Finset.sum_apply]
    simp only [steps_number I _ hp]
    rw [← Int.cast_sum, centre_val h]
  · simp [fineAt, hp]

theorem sums : Sums := by
  intro ρ h A e I y r γ p p' p'' hγ wrap lie k s
  have hL : (ρ.L : ℕ) ∣ 523776 := (Dvd.intro _ rfl).trans h
  have hk : k = ∑ l, index (image A (y l)) := by simp only [k, sum_add_distrib, add_sub_cancel_right]
  have hs : s = ∑ l, steps I (r l) := by simp only [s, sum_add_distrib, add_sub_cancel_right]
  refine ⟨_, highs_eq .., ?_⟩
  rcases le_or_gt (q / 2) ρ.T with big | few
  · exact (size_centred_le _).trans (by omega)
  refine size_le_iff.2 fun x => ?_
  have dB : (0 : ℤ) < ρ.dB := by exact_mod_cast dB_pos h
  have BA : ρ.dB ∣ ρ.dA := Dvd.intro _ (dB_mul h)
  have BQ : (ρ.dB : ℤ) ∣ 8380416 := by exact_mod_cast (BA.trans (Dvd.intro _ (dA_mul hL))).trans (by norm_num : 523776 ∣ 8380416)
  have short (l) : |r l x| ≤ γ := size_le_iff_abs.1 (lie l).1 x
  have fine := fineAt_sum I r x (by
    have : |∑ l, (r l x + ρ.dB / 2) / ρ.dB| ≤ ρ.T * (γ / ρ.dB + 1) :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => abs_step dB (short l)).trans_eq (by simp))
    have : (2 * ρ.T * (γ / ρ.dB + 1) : ℤ) < ρ.L'' := by exact_mod_cast wrap
    linarith)
  have point (l) : (ρ.dA * (index (image A (y l)) x : ZMod (16 * ρ.L)).val : ℤ) = (image A (y l) x).val := by
    have := val_point hL (index (image A (y l))) x
    rw [point_index hL fun x => ((lie l).2 x).1] at this
    exact_mod_cast this.symm
  have one (l) : ∃ w v : ℤ, ((image A (y l) x).val + ρ.dB * if x ∈ I.1 then (r l x + ρ.dB / 2) / ρ.dB else 0 : ℤ) =
      (image A (y l) x + r l x).val + 8380416 * w + v ∧ (-1 ≤ v ∧ v ≤ 2) ∧ ((image A (y l) x + r l x).val : ℤ) < 8380416 := by
    obtain ⟨⟨c0, c1⟩, f⟩ := (lie l).2 x
    split_ifs at f ⊢ with hx
    · have f1 : ((image A (y l) x + r l x).val : ℤ) < 8380416 := by exact_mod_cast f.2
      obtain ⟨w, v, e, b⟩ := one_step dB BQ (by exact_mod_cast BA.trans c0) (by exact_mod_cast f.1) (Int.natCast_nonneg _) (by exact_mod_cast c1) f1
        ((short l).trans_lt (by exact_mod_cast hγ)) (val_add_int _ _)
      exact ⟨w, v, e, b, f1⟩
    · rw [f, Int.cast_zero, add_zero (image A (y l) x)]
      exact ⟨0, 0, by ring, by omega, by exact_mod_cast c1⟩
  choose w v e1 b1 b2 using one
  obtain ⟨n, hn⟩ := step_sum hL univ fun l => index (image A (y l)) x
  set F : ℤ := ∑ l, ((image A (y l) x + r l x).val : ℤ) with hF
  have total : lifted A e I k s x = F + ∑ l, v l + moved A e x + 8380416 * (n + ∑ l, w l) := by
    have := sum_congr (s₁ := univ) rfl fun l _ => e1 l
    rw [lifted, hk, hs, fine, Finset.sum_apply, hn]
    simp only [point, sum_add_distrib, ← mul_sum, sum_ite_irrel, sum_const_zero] at this ⊢
    linear_combination this
  have F0 : 0 ≤ F := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have F1 : F ≤ ρ.T * 8380415 := (sum_le_sum (g := fun _ => 8380415) fun l _ => by have := b2 l; omega).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
  have v0 : -(ρ.T : ℤ) ≤ ∑ l, v l := le_trans (by simp) (sum_le_sum fun l _ => (b1 l).1)
  have v1 : ∑ l, v l ≤ ρ.T * 2 := (sum_le_sum fun l _ => (b1 l).2).trans_eq (by simp)
  have o1 : moved A e x < 8380417 := ZMod.val_lt _
  have few : ρ.T < 4190208 := few
  refine size_le_of_int (e := ∑ l, v l + (F + ∑ l, v l + moved A e x) / 8380416) ?_ (by omega)
  have img : (A.app (modq (ρ.offset e)) + ∑ l, image A ((y l).1, (y l).2 + r l)) x = ((moved A e x + F : ℤ) : Fq) := by
    simp only [hF, moved, Common.image, modq_add, Pi.add_apply, Finset.sum_apply, modq, Int.cast_add, Int.cast_sum, Int.cast_natCast,
      ZMod.natCast_zmod_val, add_assoc]
  rw [Pi.sub_apply, img, total, ← Int.cast_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
  show (8380417 : ℤ) ∣ _
  omega

/-! ## Short draws -/
theorem size_sum_short {n T g η : ℕ} (o : Out) {y s : Fin T → Vec n ℤ} (hy : ∀ l, size (y l) ≤ g) (hs : ∀ l, size (s l) ≤ η) :
    size (∑ l, (y l + scale (sampleInBall o) (s l))) ≤ T * (g + 49 * η) :=
  (size_sum_le _ _).trans ((sum_le_sum (g := fun _ => g + 49 * η) fun l _ =>
    (size_add_le _ _).trans (add_le_add (hy l) (size_scale_challenge_int o (hs l)))).trans_eq (by simp))
/-- If a lies within δ of the offset's image plus all refined points, it lies near the verifier's point. -/
theorem gap_short {T g η δ : ℕ} (b : Rho × Mat) (o : Out) (u : Vec 5 ℤ) {y s : Fin T → Pair} {a : Vec 6 Fq}
    (ha : size (centred (a - (b.2.app (modq u) + ∑ l, image b.2 (y l)))) ≤ δ) (hy : ∀ l, size (y l).2 ≤ g) (hs : ∀ l, size (s l).2 ≤ η) :
    size (centred (a - reached (.of b (∑ l, image b.2 (s l))) (sampleInBall o) (u + ∑ l, ((y l).1 + scale (sampleInBall o) (s l).1)))) ≤
      δ + T * (g + 49 * η) + 200704 := by
  rw [reached_sum, ← sub_sub, ← sub_add]
  exact (size_sub _ _).trans (add_le_add ((size_add _ _).trans (add_le_add ha
    ((size_centred_modq _).trans (size_sum_short o hy hs)))) (size_challenge_low o _))
end RimeCapped.Wit
