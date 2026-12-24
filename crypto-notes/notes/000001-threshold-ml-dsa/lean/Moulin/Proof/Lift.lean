import Moulin.Statement.Correct
/-! # The arithmetic of the lift, the packing and the rounded commitment -/
noncomputable section
namespace Moulin.Correct
open Common Finset

/-- The rounding error times `P` lies in `(-P/2, P/2]`. -/
theorem roundDiv_spec (a : ℤ) : -(P : ℤ) < (P * roundDiv a - a) * 2 ∧ (P * roundDiv a - a) * 2 ≤ P := by
  unfold roundDiv P; push_cast; omega

theorem cast_val {n : ℕ} [NeZero n] (x : ZMod n) : ((x.val : ℤ) : ZMod n) = x := by simp

theorem lifts : Lifts := fun g Λ hP ι _ X e x hx => by
  have hg : (0 : ℝ) < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h] at hP; exact absurd hP (by unfold P; omega)
    · exact_mod_cast h
  obtain ⟨k, hk⟩ : (P : ℤ) ∣ ∑ i, (((Λ : Fp) * X i).val : ℤ) - Λ * x := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, ← mul_sum, hx]
  let a (i : ι) : ℤ := q * ((Λ : Fp) * X i).val + e i
  refine ⟨∑ i, roundDiv (a i) - q * k, ?_, ?_⟩
  · have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
    simp only [lift, a, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hq, zero_mul, sub_zero]
  · have hP0 : (0 : ℝ) < P := by unfold P; norm_num
    have hPR : (P : ℝ) = 2 * g * q * Λ + 1 := by exact_mod_cast hP
    let ε (i : ι) : ℤ := P * roundDiv (a i) - a i
    have hε : |∑ i, (ε i : ℝ)| ≤ Fintype.card ι * (P / 2) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← card_univ, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun i _ => ?_
      obtain ⟨h1, h2⟩ := roundDiv_spec (a i)
      have h1' : -(P : ℝ) < (ε i : ℝ) * 2 := by exact_mod_cast h1
      have h2' : (ε i : ℝ) * 2 ≤ P := by exact_mod_cast h2
      clear_value ε; clear h1 h2 hPR hP0; generalize (P : ℝ) = p at *
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hy : (P : ℤ) * (∑ i, roundDiv (a i) - q * k) = q * Λ * x + ∑ i, e i + ∑ i, ε i := by
      simp only [ε, a, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      linear_combination (q : ℤ) * hk
    have hyR : (P : ℝ) * ((∑ i, roundDiv (a i) - q * k : ℤ) : ℝ) = q * Λ * x + ∑ i, (e i : ℝ) + ∑ i, (ε i : ℝ) := by
      exact_mod_cast hy
    generalize ((∑ i, roundDiv (a i) - q * k : ℤ) : ℝ) = y at hyR ⊢
    have e1 : y - x / (2 * g) = (∑ i, (ε i : ℝ)) / P + (∑ i, (e i : ℝ)) / P - x / (2 * g * P) := by
      field_simp; linear_combination 2 * g * hyR - x * hPR
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]; linarith
    · rw [abs_div, abs_of_pos hP0]
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * g * P)]

theorem liftForm : LiftForm := fun Λ x e => by
  let a : ℤ := q * ((Λ : Fp) * x).val + e
  have hr : residue Λ x e = P * roundDiv a - a := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, roundDiv_spec a⟩
    have hP : ((P : ℕ) : Fp) = 0 := ZMod.natCast_self P
    simp only [a, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hP, ZMod.natCast_zmod_val]
    ring
  rw [lift, hr, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨1966080 * roundDiv a - ((Λ : Fp) * x).val, by simp only [a, P, q]; push_cast; ring⟩

/-- A sum of values that are each at most `b` is at most `b` times the number of places. -/
theorem sum_val_le {ι : Type} [Fintype ι] (f : ι → ℕ) (b : ℕ) (h : ∀ i, f i ≤ b) : ∑ i, f i ≤ Fintype.card ι * b := by
  rw [← card_univ, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i _ => h i

theorem unpacks : Unpacks := fun ι _ v hι => by
  funext k
  have hk := k.2
  let lo : Fin (6 * 256) := ⟨2 * (k / 2), by omega⟩
  let hi : Fin (6 * 256) := ⟨2 * (k / 2) + 1, by omega⟩
  have hb (j) : ∑ i, (v i j).val ≤ 128 * 16383 :=
    (sum_val_le _ 16383 fun i => Nat.le_of_lt_succ (ZMod.val_lt (v i j))).trans (Nat.mul_le_mul_right _ hι)
  have hc (j) : ((∑ i, (v i j).val : ℕ) : ZMod (2 ^ 14)) = (∑ i, v i) j := by
    simp only [Nat.cast_sum, ZMod.natCast_val, ZMod.cast_id', id_eq, Finset.sum_apply]
  have hW : ((∑ i, pack (v i)) ⟨k / 2, by omega⟩).val = ∑ i, (v i lo).val + 2 ^ 21 * ∑ i, (v i hi).val := by
    have : (∑ i, pack (v i)) ⟨k / 2, by omega⟩ = ((∑ i, (v i lo).val + 2 ^ 21 * ∑ i, (v i hi).val : ℕ) : Fp) := by
      simp only [Finset.sum_apply, pack, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, sum_add_distrib,
        mul_sum, lo, hi]
    rw [this, ZMod.val_natCast_of_lt (by have := hb lo; have := hb hi; unfold P; omega)]
  simp only [unpack, hW]
  split_ifs with h
  · have e : lo = k := Fin.ext (by simp only [lo]; omega)
    have z : ((2 ^ 21 : ℕ) : ZMod (2 ^ 14)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by norm_num)
    rw [Nat.cast_add, Nat.cast_mul, z, zero_mul, add_zero, hc, e]
  · have e : hi = k := Fin.ext (by simp only [hi]; omega)
    rw [show (∑ i, (v i lo).val + 2 ^ 21 * ∑ i, (v i hi).val) / 2 ^ 21 = ∑ i, (v i hi).val by have := hb lo; omega, hc, e]

theorem buckets : Buckets := fun ι _ w k => by
  let ph (i : ι) : ℕ := (2 ^ 15 * (w i k).val + q) / (2 * q)
  have h1 : 2 * q * ∑ i, ph i ≤ 2 ^ 15 * ∑ i, (w i k).val + Fintype.card ι * q := by
    rw [mul_sum, mul_sum, ← card_univ, ← smul_eq_mul #univ, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun i _ => Nat.mul_div_le _ _
  have h2 : 2 ^ 15 * ∑ i, (w i k).val ≤ 2 * q * ∑ i, ph i + Fintype.card ι * q := by
    rw [mul_sum, mul_sum, ← card_univ, ← smul_eq_mul #univ, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by simp only [ph, q]; omega
  have hp : (∑ i, phase (w i)) k + 512 = ((∑ i, ph i + 512 : ℕ) : ZMod (2 ^ 14)) := by
    simp only [Finset.sum_apply, phase, ph, Nat.cast_add, Nat.cast_sum, Nat.cast_ofNat]
  have hw : (∑ i, w i) k = ((∑ i, (w i k).val : ℕ) : Fq) := by
    simp only [Nat.cast_sum, ZMod.natCast_val, ZMod.cast_id', id_eq, Finset.sum_apply]
  have hb : (bucket (∑ i, phase (w i)) k).val = (∑ i, ph i + 512) % 16384 / 1024 := by
    rw [bucket, hp, ZMod.val_natCast (2 ^ 14), ZMod.val_natCast_of_lt (by omega)]; rfl
  rw [hb, hw]
  generalize ∑ i, ph i = S at *
  generalize ∑ i, (w i k).val = W at *
  generalize Fintype.card ι = n at *
  refine ⟨W - q * ((S + 512) / 16384 : ℕ) - 523776 * ((S + 512) % 16384 / 1024 : ℕ), ?_, ?_⟩
  · unfold q at *; rw [abs_le]; omega
  · have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hq, Int.cast_ofNat]; ring

theorem reduces : Reduces := fun ι _ z hι => by
  funext k
  have hb : ∑ i, (z i k).val ≤ 2 ^ 20 * 8380416 :=
    (sum_val_le _ 8380416 fun i => Nat.le_of_lt_succ (ZMod.val_lt (z i k))).trans (Nat.mul_le_mul_right _ hι)
  have : (∑ i, embed (z i)) k = ((∑ i, (z i k).val : ℕ) : Fp) := by simp only [Finset.sum_apply, embed, Nat.cast_sum]
  rw [reduce, this, ZMod.val_natCast_of_lt (by unfold P; omega)]
  simp only [Nat.cast_sum, ZMod.natCast_val, ZMod.cast_id', id_eq, Finset.sum_apply]
end Moulin.Correct
