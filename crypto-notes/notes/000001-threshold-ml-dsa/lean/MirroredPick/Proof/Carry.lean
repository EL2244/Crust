import MirroredPick.Statement.Carry
/-! # The carry is the true one -/
noncomputable section
namespace MirroredPick
open Finset

theorem digit_range {T : ℕ} (hT : 0 < T) {f : ℚ} (h0 : 0 ≤ f) (h1 : f < 1) : 0 ≤ ⌊T * f⌋ ∧ ⌊(T : ℚ) * f⌋ < T := by
  have t : (0 : ℚ) < T := by exact_mod_cast hT
  exact ⟨Int.floor_nonneg.2 (by positivity), Int.floor_lt.2 (by push_cast; nlinarith)⟩

/-- If `T` times the sum of the fractions is `T k + y` with `y` in `[0, 1)`, the digits give `k`. -/
theorem carry_eq {T : ℕ} (hT : 0 < T) {f : Fin T → ℚ} (hf : ∀ i, 0 ≤ f i ∧ f i < 1) {k : ℤ} {y : ℚ} (y0 : 0 ≤ y) (y1 : y < 1)
    (h : T * ∑ i, f i = T * k + y) : carry T (∑ i, ⌊T * f i⌋) = k ∧ 0 ≤ k ∧ k < T := by
  have t : (0 : ℚ) < T := by exact_mod_cast hT
  have ne : (univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, mem_univ _⟩
  have a : ((∑ i, ⌊T * f i⌋ : ℤ) : ℚ) ≤ T * k + y := by
    rw [← h, mul_sum]; push_cast; exact sum_le_sum fun i _ => Int.floor_le _
  have b : T * k + y < ((∑ i, ⌊T * f i⌋ : ℤ) : ℚ) + T := by
    have := sum_lt_sum_of_nonempty ne fun i _ => Int.lt_floor_add_one (T * f i)
    rw [sum_add_distrib, ← mul_sum, h] at this
    simpa using this
  have c0 : 0 ≤ ∑ i, ⌊T * f i⌋ := sum_nonneg fun i _ => (digit_range hT (hf i).1 (hf i).2).1
  have c1 : ∑ i, ⌊T * f i⌋ ≤ ∑ _i : Fin T, ((T : ℤ) - 1) :=
    sum_le_sum fun i _ => by have := (digit_range hT (hf i).1 (hf i).2).2; omega
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at c1
  generalize ∑ i, ⌊T * f i⌋ = C at *
  have a' : C ≤ T * k := by
    have : (C : ℚ) < (T * k + 1 : ℤ) := by push_cast; linarith
    have := Int.cast_lt.1 this; omega
  have b' : T * k < C + T := by
    have : ((T * k : ℤ) : ℚ) < (C + T : ℤ) := by push_cast; linarith
    exact Int.cast_lt.1 this
  have t' : (0 : ℤ) < T := by exact_mod_cast hT
  refine ⟨Int.ceil_eq_iff.2 ⟨?_, ?_⟩, by nlinarith, by nlinarith⟩
  · rw [lt_div_iff₀ t]
    have : ((T * k : ℤ) : ℚ) < (C + T : ℤ) := Int.cast_lt.2 b'
    push_cast at this; linarith
  · rw [div_le_iff₀ t]
    have : (C : ℚ) ≤ (T * k : ℤ) := Int.cast_le.2 a'
    push_cast at this; linarith

theorem sum_offset {T : ℕ} (hT : 0 < T) (Q : ℕ) : ∑ i, offset T Q i = (Q / (2 * T) : ℕ) := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp [offset]

theorem half_bounds {T : ℕ} (hT : 0 < T) (Q : ℕ) :
    2 * (T : ℤ) * (Q / (2 * T) : ℕ) ≤ Q ∧ (Q : ℤ) < 2 * T * (Q / (2 * T) : ℕ) + 2 * T := by
  have a := Nat.mul_div_le Q (2 * T)
  have b := Nat.lt_mul_div_succ Q (show 0 < 2 * T by omega)
  generalize Q / (2 * T) = o at *
  constructor
  · exact_mod_cast a
  · have : (Q : ℤ) < 2 * T * (o + 1) := by exact_mod_cast b
    linarith

theorem carry_fractions : CarryInFractions := by
  intro T Q hT hQ ε sp X f room hf hs small
  have t : (0 : ℚ) < T := by exact_mod_cast hT
  have q : (0 : ℚ) < Q := by exact_mod_cast hQ
  obtain ⟨k, hk⟩ := hs.symm.dvd
  obtain ⟨o1, o2⟩ := half_bounds hT Q
  have so := sum_offset hT Q
  generalize ((Q / (2 * T) : ℕ) : ℤ) = o at *
  have dev : |∑ i, (f i - (X i + offset T Q i) / Q)| ≤ T * ε :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (hf i).2.2).trans (by simp))
  have e : ∑ i, ((X i + offset T Q i : ℚ) / Q) = k + (sp + o) / Q := by
    rw [← sum_div, sum_add_distrib, ← Int.cast_sum, ← Int.cast_sum, so, show ∑ i, X i = sp + Q * k by linarith]
    push_cast; field_simp; ring
  rw [sum_sub_distrib, e, abs_le] at dev
  have s1 : -(Q : ℚ) ≤ 4 * T * sp ∧ 4 * T * sp ≤ (Q : ℚ) := by
    have : |4 * (T : ℤ) * sp| ≤ Q := by rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * T)]
    have := abs_le.1 this
    exact_mod_cast this
  have o1' : 2 * (T : ℚ) * o ≤ Q := by exact_mod_cast o1
  have o2' : (Q : ℚ) < 2 * T * o + 2 * T := by exact_mod_cast o2
  have lo : 1 / 4 - T / Q ≤ (T : ℚ) * ((sp + o) / Q) := by
    rw [← mul_div_assoc, le_div_iff₀ q, sub_mul, div_mul_cancel₀ _ q.ne']; nlinarith
  have hi : (T : ℚ) * ((sp + o) / Q) ≤ 3 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ q]; nlinarith
  have pos : (0 : ℚ) < T / Q := by positivity
  have d1 := mul_le_mul_of_nonneg_left dev.1 t.le
  have d2 := mul_le_mul_of_nonneg_left dev.2 t.le
  obtain ⟨c, k0, k1⟩ := carry_eq hT (f := f) (fun i => ⟨(hf i).1, (hf i).2.1⟩) (k := k) (y := T * (∑ i, f i - k))
    (by nlinarith) (by nlinarith) (by ring)
  simp only [c]
  exact ⟨k0, k1, by linarith⟩

/-- One coefficient on exact representatives. -/
theorem carry_coeff {T Q : ℕ} (hT : 0 < T) (hQ : 0 < Q) {sp : ℤ} {x : Fin T → ℤ} (hs : ∑ i, x i ≡ sp [ZMOD Q])
    (small : 4 * T * |sp| ≤ Q) :
    let X i := rep Q (offset T Q i) (x i)
    let κ := carry T (∑ i, digit T Q (offset T Q i) (X i))
    (∀ i, 0 ≤ digit T Q (offset T Q i) (X i) ∧ digit T Q (offset T Q i) (X i) < T) ∧ 0 ≤ κ ∧ κ < T ∧
      ∑ i, X i = sp + κ * Q := by
  intro X κ
  have t : (0 : ℚ) < T := by exact_mod_cast hT
  have q : (0 : ℚ) < Q := by exact_mod_cast hQ
  have q' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have t' : (0 : ℤ) < T := by exact_mod_cast hT
  let f i : ℚ := (X i + offset T Q i) / Q
  have hf (i : Fin T) : 0 ≤ f i ∧ f i < 1 := by
    have e : X i + offset T Q i = (x i + offset T Q i) % Q := by simp [X, rep]
    have a := Int.emod_nonneg (x i + offset T Q i) q'.ne'
    have b := Int.emod_lt_of_pos (x i + offset T Q i) q'
    rw [← e] at a b
    exact ⟨div_nonneg (by exact_mod_cast a) q.le, (div_lt_one q).2 (by exact_mod_cast b)⟩
  have dg (i : Fin T) : digit T Q (offset T Q i) (X i) = ⌊T * f i⌋ := by simp only [digit, f, mul_div_assoc]
  have cong : ∑ i, X i ≡ sp [ZMOD Q] := by
    refine .trans (Int.ModEq.sum fun i _ => ?_) hs
    have := (Int.mod_modEq (x i + offset T Q i) Q).sub_right (offset T Q i)
    simpa [X, rep] using this
  obtain ⟨k, hk⟩ := cong.symm.dvd
  obtain ⟨o1, o2⟩ := half_bounds hT Q
  have so := sum_offset hT Q
  generalize ((Q / (2 * T) : ℕ) : ℤ) = o at *
  have e : ∑ i, f i = k + (sp + o) / Q := by
    rw [← sum_div, sum_add_distrib, ← Int.cast_sum, ← Int.cast_sum, so, show ∑ i, X i = sp + Q * k by linarith]
    push_cast; field_simp; ring
  have s0 : 0 ≤ sp + o := by
    have := neg_abs_le sp
    have := abs_nonneg sp
    by_contra c
    have : o + 1 ≤ |sp| := by omega
    nlinarith
  have s1 : T * (sp + o) < Q := by
    have := le_abs_self sp
    nlinarith
  obtain ⟨c, k0, k1⟩ := carry_eq hT hf (k := k) (y := T * (sp + o) / Q)
    (div_nonneg (by exact_mod_cast mul_nonneg t'.le s0) q.le) ((div_lt_one q).2 (by exact_mod_cast s1)) (by rw [e]; ring)
  have hκ : κ = k := by simp only [κ, dg, c]
  refine ⟨fun i => dg i ▸ digit_range hT (hf i).1 (hf i).2, hκ ▸ k0, hκ ▸ k1, by rw [hκ]; linarith⟩

theorem carry_exact : Carry := by
  intro T Q p hT hQ O ι _ coeff slot ph ph' ow pm pf sp hs small X cy κ ps
  have one (c : ι) := carry_coeff hT hQ (hs c) (small c)
  have eX (i : Fin T) (c : ι) : coeff (X i) c = rep Q (offset T Q i) (coeff (pf i) c) := by simp [X]
  have eκ (c : ι) : coeff κ c = carry T (∑ i, cy i c) := by simp [κ]
  have total : ∑ i, X i = sp + Q * κ := coeff.injective (funext fun c => by
    rw [map_sum, map_add, ← nsmul_eq_mul, map_nsmul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, eκ, nsmul_eq_mul]
    simp only [cy, eX]
    rw [(one c).2.2.2]; ring)
  have last : ∑ i, ps i - slot (Q * κ) = slot ph * slot ph' := by
    rw [← map_sum, ← map_sub, ← map_mul, sum_add_distrib, sum_sub_distrib, total]
    congr 1
    simp only [sp]; ring
  refine ⟨fun i c => ?_, fun c => ?_, fun holder => ?_, last⟩
  · simp only [cy, eX]; exact (one c).1 i
  · rw [eκ]; simp only [cy, eX]; exact ⟨(one c).2.1, (one c).2.2.1⟩
  · rw [sum_sub_distrib, sum_ite_eq' univ holder, if_pos (mem_univ _), last]

end MirroredPick
