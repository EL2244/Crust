import Channels.Proof.Scalar
import Consensus.Proof.Mean
/-! The law of a drawn scalar. -/
set_option exponentiation.threshold 1400
namespace Channels.Curve
open Standards Common Consensus Finset Classical

theorem chance_unif {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) :
    chance (P <$> sample (unif α)) = (∑ a, if P a then 1 else 0) / Fintype.card α := by
  rw [chance_map]
  simp only [sample_eq, ex_draw, ex_ret, tsum_fintype, PMF.uniformOfFintype_apply]
  rw [ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top (Consensus.ind_le_one _)),
    sum_div]
  refine sum_congr rfl fun a _ => ?_
  unfold Consensus.ind; split <;> simp

theorem sum_div_range (f : ℕ → ℝ) (M B : ℕ) (h : 0 < B) : ∑ w ∈ range (M * B), f (w / B) = B * ∑ u ∈ range M, f u := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add, sum_congr rfl fun x hx => (show f ((M * B + x) / B) = f M by
      rw [Nat.mul_comm, Nat.mul_add_div h, Nat.div_eq_of_lt (mem_range.1 hx), Nat.add_zero])]
    simp
theorem sum_mod_range (f : ℕ → ℝ) (A N : ℕ) : ∑ u ∈ range (A * N), f (u % N) = A * ∑ v ∈ range N, f v := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_congr rfl fun x hx => (show f ((A * N + x) % N) = f x by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hx)])]
    push_cast; ring
theorem sum_fold (f : ℕ → ℝ) (m r : ℕ) (h : r ≤ m) :
    ∑ v ∈ range (m + r), f (v % m) = ∑ v ∈ range m, f v + ∑ v ∈ range r, f v := by
  rw [sum_range_add]
  congr 1 <;> refine sum_congr rfl fun x hx => ?_
  · rw [Nat.mod_eq_of_lt (mem_range.1 hx)]
  · rw [Nat.add_mod_left, Nat.mod_eq_of_lt ((mem_range.1 hx).trans_le h)]

/-- The number that a string of the games writes. -/
def number {k : ℕ} (x : List.Vector (Fin 256) k) : ℕ := natOfBytesBE (x.1.map BitVec.ofFin)
theorem sum_number (k : ℕ) (f : ℕ → ℝ) : ∑ x : List.Vector (Fin 256) k, f (number x) = ∑ w ∈ range (256 ^ k), f w := by
  have inj : Function.Injective (number (k := k)) := fun x y e => by
    have a := be_bytes (first k (x.1.map BitVec.ofFin) (by simp))
    have b := be_bytes (first k (y.1.map BitVec.ofFin) (by simp))
    rw [toList_first, List.take_of_length_le (by simp)] at a b
    unfold number at e
    have := congrArg Vector.toList (a.symm.trans (e ▸ b))
    rw [toList_first, toList_first, List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at this
    exact Subtype.ext (List.map_injective_iff.2 (fun _ _ => BitVec.ofFin.inj) this)
  rw [← sum_image inj.injOn]
  refine sum_congr (eq_of_subset_of_card_le (fun w hw => ?_) ?_) fun _ _ => rfl
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hw
    simpa [number] using be_lt (x.1.map BitVec.ofFin)
  · rw [card_image_of_injective _ inj, card_range, card_univ, card_vector, Fintype.card_fin]

theorem value_eq (x : Scalar) : value x = number x / 256 ^ 32 % 2 ^ 521 % (n - 1) + 1 := by
  rw [value, (reduces _).1, toList_first, List.take_of_length_le (l := x.1.map _) (by simp), number]
  have hl : (x.1.map (BitVec.ofFin (w := 8))).length = 98 := by simp
  generalize x.1.map _ = X at *
  have := be_lt (X.drop 66)
  conv_rhs => rw [← List.take_append_drop 66 X, be_append]
  rw [List.length_drop, hl] at *
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt this, Nat.add_zero (natOfBytesBE _)]

theorem law (E : ℕ → Prop) : chance ((fun x => E (value x)) <$> sample (unif Scalar)) =
    ((∑ k ∈ range (n - 1), if E (k + 1) then 1 else 0) + ∑ k ∈ range (2 ^ 521 - (n - 1)), if E (k + 1) then 1 else 0) /
      (2 ^ 521 : ℕ) := by
  obtain ⟨s1, s2, s3, -⟩ := sizes
  rw [chance_unif, card_vector, Fintype.card_fin, ← sum_fold (fun k => if E (k + 1) then 1 else 0) _ _ (by omega),
    Nat.add_sub_cancel' s2]
  simp only [value_eq]
  rw [sum_number 98 fun w => if E (w / 256 ^ 32 % 2 ^ 521 % (n - 1) + 1) then 1 else 0,
    show 256 ^ 98 = 128 * 2 ^ 521 * 256 ^ 32 by decide +kernel,
    sum_div_range (fun u => if E (u % 2 ^ 521 % (n - 1) + 1) then 1 else 0) _ _ (Nat.pow_pos (by decide)),
    sum_mod_range (fun v => if E (v % (n - 1) + 1) then 1 else 0)]
  have : 0 < 256 ^ 32 := Nat.pow_pos (by decide)
  generalize 256 ^ 32 = B at *
  generalize n - 1 = m at *
  generalize 2 ^ 521 = N at *
  have : 0 < N := by omega
  push_cast; field_simp

theorem count_le (E : ℕ → Prop) (k : ℕ) :
    0 ≤ ∑ i ∈ range k, (if E i then 1 else 0 : ℝ) ∧ ∑ i ∈ range k, (if E i then 1 else 0 : ℝ) ≤ k := by
  refine ⟨sum_nonneg fun _ _ => by split <;> simp, (sum_le_card_nsmul _ _ 1 fun _ _ => by split <;> simp).trans (by simp)⟩

theorem excess_eq : excess = (2 ^ 521 - (n - 1) : ℕ) / (2 ^ 521 : ℕ) := by
  rw [excess, Nat.cast_sub sizes.2.1, Nat.cast_sub (by have := sizes.1; omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem near_uniform : NearUniform := by
  rw [NearUniform, excess_eq]
  refine ⟨lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_, fun E => ?_⟩
  · have : (2 ^ 521 - (n - 1)) ^ 5 * 2 ^ 1312 < (2 ^ 521) ^ 5 := by decide +kernel
    rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul zero_le_two, show (-262.4 : ℝ) * (5 : ℕ) = -(1312 : ℕ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, div_pow, inv_eq_one_div,
      div_lt_div_iff₀ (pow_pos (Nat.cast_pos.2 (Nat.two_pow_pos _)) _) (pow_pos two_pos _), one_mul]
    generalize 2 ^ 521 - (n - 1) = r at *
    generalize 2 ^ 521 = N at *
    generalize 1312 = k at *
    exact_mod_cast this
  · obtain ⟨s1, s2, s3, -⟩ := sizes
    rw [law, chance_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range fun k => if E (k + 1) then (1 : ℝ) else 0]
    obtain ⟨a0, a1⟩ := count_le (fun k => E (k + 1)) (n - 1)
    obtain ⟨b0, b1⟩ := count_le (fun k => E (k + 1)) (2 ^ 521 - (n - 1))
    generalize n - 1 = m at *
    generalize 2 ^ 521 = N at *
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le s2
    rw [Nat.add_sub_cancel_left] at *
    generalize (∑ k ∈ range m, if E (k + 1) then (1 : ℝ) else 0) = A at *
    generalize (∑ k ∈ range r, if E (k + 1) then (1 : ℝ) else 0) = B at *
    have hm : (0 : ℝ) < m := by positivity
    have hr : (0 : ℝ) ≤ r := by positivity
    push_cast
    rw [show (A + B) / (m + r) - A / m = (B - A / m * r) / (m + r) by field_simp; ring, abs_div, abs_of_pos (a := (m + r : ℝ)) (by positivity)]
    have q0 : 0 ≤ A / m := by positivity
    have q1 : A / m ≤ 1 := (div_le_one hm).2 a1
    gcongr
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem fresh_points : FreshPoints := fun X point inj base P => by
  obtain ⟨s1, s2, s3, -⟩ := sizes
  simp only [base]
  rw [law (point · = P)]
  have one (k : ℕ) (hk : k ≤ n - 1) : ∑ i ∈ range k, (if point (i + 1) = P then 1 else 0 : ℝ) ≤ 1 := by
    rw [sum_boole, Nat.cast_le_one, card_le_one]
    intro i hi j hj
    simp only [mem_filter, mem_range] at hi hj
    exact Nat.succ_injective (inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (hi.2.trans hj.2.symm))
  have a := one _ le_rfl
  have b := one (2 ^ 521 - (n - 1)) (by omega)
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ (2 : ℝ) 520, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  generalize 2 ^ 521 - (n - 1) = r at *
  generalize n - 1 = m at *
  refine le_of_le_of_eq ?_ one_add_one_eq_two
  convert add_le_add a b

end Channels.Curve
