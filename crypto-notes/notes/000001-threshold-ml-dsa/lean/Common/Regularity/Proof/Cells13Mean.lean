import Common.Regularity.Proof.Cells13
import Common.Regularity.Proof.Packing
/-! # The mean divergence for a planted target is at most 2^-378

Three slots carry the bound. Up to 52 slots the sums over an ideal follow from packing, and above from Parseval's
identity and the sum of fourth powers. -/
noncomputable section
set_option exponentiation.threshold 6000
namespace Common.Regularity.Windows
open Classical Finset _root_.Common.Regularity.Num _root_.Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal slots total power freqs

theorem shape_shift : Shape shiftSq := by
  have h := shape_dir (W := 8179) (by norm_num) (by norm_num [q])
  exact ⟨by simp [shiftSq, h.1], fun x => ⟨sq_nonneg _, pow_le_one₀ (h.2 x).1 (h.2 x).2⟩⟩

theorem cell_le {x : Fq} {a b : ℝ} (ha : dir 8192 x ^ 2 ≤ a) (h1 : dir 4097 x ^ 2 ≤ b) (h2 : dir 4096 x ^ 2 ≤ b) :
    cellSq x ≤ (8372224 * a + 8193 * b) / 8380417 := by
  rw [cellSq, show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
  gcongr ?_ / _
  linarith

theorem sq_le_one {W : ℕ} (h0 : 0 < W) (hW : W ≤ q) (x : Fq) : dir W x ^ 2 ≤ 1 :=
  pow_le_one₀ (dir_nonneg W x) ((shape_dir h0 hW).2 x).2

theorem cell_le_sq (x : Fq) : cellSq x ≤ (8372224 * dir 8192 x ^ 2 + 8193) / 8380417 := by
  simpa using cell_le le_rfl (sq_le_one (by norm_num) (by norm_num [q]) x) (sq_le_one (by norm_num) (by norm_num [q]) x)

theorem shape_cell : Shape cellSq := by
  refine ⟨?_, fun x => ⟨by unfold cellSq; positivity, (cell_le_sq x).trans ?_⟩⟩
  · rw [cellSq, (shape_dir (W := 8192) (by norm_num) (by norm_num [q])).1,
      (shape_dir (W := 4097) (by norm_num) (by norm_num [q])).1, (shape_dir (W := 4096) (by norm_num) (by norm_num [q])).1]
    norm_num [q]
  · linarith [sq_le_one (W := 8192) (by norm_num) (by norm_num [q]) x]

theorem sq_far {W : ℕ} (h0 : 0 < W) (hW : W ≤ q) {x : Fq} (hx : x ≠ 0) {κ : ℝ} (hκ : (8380417 / (2 * W : ℝ)) ^ 2 ≤ κ) :
    dir W x ^ 2 ≤ κ / (x.valMinAbs.natAbs : ℝ) ^ 2 := by
  have n0 : 0 < x.valMinAbs.natAbs := Int.natAbs_pos.2 fun e => hx ((ZMod.valMinAbs_eq_zero x).1 e)
  refine (pow_le_pow_left₀ (dir_nonneg W x) (dir_le_far h0 hW n0) 2).trans ?_
  rw [show ((q : ℕ) : ℝ) = 8380417 by norm_num [q], ← div_div, div_pow]
  gcongr

theorem shift_far (x : Fq) (hx : x ≠ 0) : shiftSq x ≤ 262500 / (x.valMinAbs.natAbs : ℝ) ^ 2 :=
  sq_far (by norm_num) (by norm_num [q]) hx (by norm_num)

theorem cell_far (x : Fq) (hx : x ≠ 0) : cellSq x ≤ 262500 / (x.valMinAbs.natAbs : ℝ) ^ 2 := by
  refine (cell_le (sq_far (κ := 261633) (by norm_num) (by norm_num [q]) hx (by norm_num))
    (sq_far (κ := 1046530) (by norm_num) (by norm_num [q]) hx (by norm_num))
    (sq_far (κ := 1046530) (by norm_num) (by norm_num [q]) hx (by norm_num))).trans ?_
  have : 0 ≤ ((x.valMinAbs.natAbs : ℝ) ^ 2)⁻¹ := by positivity
  simp only [div_eq_mul_inv]
  nlinarith

theorem cell_beyond {r : ℕ} (r0 : 0 < r) {d : ℝ} (hd : 262500 / (r : ℝ) ^ 2 ≤ d) (x : Fq) (h : r ≤ x.valMinAbs.natAbs) :
    cellSq x ≤ d := by
  have r1 : (0 : ℝ) < r := by exact_mod_cast r0
  have h' : (r : ℝ) ≤ x.valMinAbs.natAbs := by exact_mod_cast h
  exact (cell_far x (by rintro rfl; simp at h; omega)).trans (le_trans (by gcongr) hd)

theorem cell_mid (x : Fq) (h : 5641 ≤ x.valMinAbs.natAbs) : cellSq x ≤ 0.003843 * 0.87 := by
  have f {W : ℕ} (h0 : 0 < W) (hW : W ≤ q) :=
    pow_le_pow_left₀ (dir_nonneg W x) (dir_le_from h0 hW (by norm_num) (by norm_num) h) 2
  refine (cell_le (b := 0.01334) (f (by norm_num) (by norm_num [q])) ((f (by norm_num) (by norm_num [q])).trans ?_)
    ((f (by norm_num) (by norm_num [q])).trans ?_)).trans ?_
  all_goals norm_num [q]

theorem cell_high {m : ℕ} (hm : 21 ≤ m) : power cellSq m ≤ 224 := by
  refine (power_anti shape_cell hm).trans (le_trans ?_ (high_powers dirichlet).2.1)
  unfold power
  refine sum_le_sum fun x _ => ?_
  rw [show 42 = 2 * 21 from rfl, pow_mul]
  refine pow_le_pow_left₀ (shape_cell.2 x).1 ((cell_le_sq x).trans ?_) _
  obtain ⟨a, b⟩ := (shapeF dirichlet).2 x
  have c := chi_range.2
  have e : 0.96795 * dir 8192 x + 0.03204 + 0.00001 * dir 8192 x ≤ fr x := by unfold fr mix; nlinarith
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) e 2)
  nlinarith [mul_nonneg a (sub_nonneg.2 b)]

theorem plant_sums : (power shiftSq 1 ≤ 1024.7 ∧ power shiftSq 2 ≤ 683.1) ∧ power cellSq 1 ≤ 1024 ∧ power cellSq 2 ≤ 684.1 := by
  have two {W : ℕ} (h0 : 0 < W) (hW : 2 * W ≤ q) : ∑ x, dir W x ^ 2 = q / W := by
    simpa only [power] using (dirichlet W h0 hW).2.1
  have four {W : ℕ} (h0 : 0 < W) (hW : 2 * W ≤ q) : ∑ x, dir W x ^ 4 = q * (2 * W ^ 2 + 1) / (3 * W ^ 3) := by
    simpa only [power] using (dirichlet W h0 hW).2.2.1
  have c1 : ∑ x, cellSq x ≤ 1024 := by
    simp only [cellSq, ← sum_div, sum_add_distrib, ← mul_sum]
    rw [two (by norm_num) (by norm_num [q]), two (by norm_num) (by norm_num [q]), two (by norm_num) (by norm_num [q])]
    norm_num [q]
  refine ⟨⟨?_, ?_⟩, by simpa only [power, pow_one] using c1, ?_⟩
  · simp only [power, pow_one, shiftSq]
    rw [two (by norm_num) (by norm_num [q])]
    norm_num [q]
  · simp only [power, shiftSq, ← pow_mul]
    rw [four (by norm_num) (by norm_num [q])]
    norm_num [q]
  · have pt (x : Fq) : cellSq x ^ 2 ≤ dir 8192 x ^ 4 + 0.00098 * dir 8192 x ^ 2 + 0.00098 * cellSq x := by
      have le : cellSq x ≤ dir 8192 x ^ 2 + 0.00098 := by linarith [cell_le_sq x, sq_nonneg (dir 8192 x)]
      nlinarith [mul_le_mul_of_nonneg_left le (shape_cell.2 x).1, mul_le_mul_of_nonneg_left le (sq_nonneg (dir 8192 x))]
    unfold power
    refine (sum_le_sum fun x _ => pt x).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    rw [two (by norm_num) (by norm_num [q]), four (by norm_num) (by norm_num [q])]
    norm_num [q]
    linarith

/-- The bound on the vectors that live in one set of s slots. -/
def plantLevel (s : ℕ) : ℝ := s.factorial / 256 ^ s / (if s = 3 then 2 ^ 380 else 2 ^ 388)

theorem pow_le_plant {K X : ℝ} {s s₀ : ℕ} (hs : s₀ ≤ s) (h3 : 3 < s) (K0 : 0 ≤ K) (X0 : 0 ≤ X) (X1 : 256 * X ≤ 1)
    (h : K * (256 * X) ^ s₀ ≤ s₀.factorial / 2 ^ 388) : K * X ^ s ≤ plantLevel s := by
  have f : (s₀.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le hs
  rw [plantLevel, if_neg h3.ne', div_right_comm, le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm X]
  exact ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) X1 hs) K0).trans h).trans (by gcongr)

theorem packed_le {t B : ℕ} (ht : t ≤ 255) (B1 : 1 ≤ B) (hB : (256 : ℕ).factorial * B ^ 256 < q ^ (256 - t)) {T : ℝ}
    (hT : (1 + 16 * 262500 / ((B + 1 : ℕ) : ℝ) ^ 2) ^ 256 ≤ T) {J : Finset (Fin 256)} (hJ : #J ≤ t) :
    total shiftSq J ≤ T ∧ total cellSq J ≤ T :=
  ⟨(packing shape_shift (large_one hJ ht hB) (by omega) (by norm_num) shift_far rfl).trans hT,
    (packing shape_cell (large_one hJ ht hB) (by omega) (by norm_num) cell_far rfl).trans hT⟩

theorem plant_level_le (J : Finset (Fin 256)) (h1 : 1 ≤ #J) (h128 : #J ≤ 128) :
    (total shiftSq J / q ^ #J) ^ 5 * (total cellSq J ^ 6 - 1) ≤ plantLevel #J := by
  have one {a : ℝ} (ha : 0 ≤ a) : 1 ≤ 1 + a := le_add_of_nonneg_right ha
  have split {T : ℝ} (s : ℕ) : (T / q ^ s) ^ 5 * T ^ 6 = T ^ 11 * (1 / q ^ 5) ^ s := by
    generalize (q : ℝ) = Q
    simp only [div_pow, one_pow, ← pow_mul, mul_comm s]
    ring
  by_cases c3 : #J ≤ 3
  · have hy := (packed_le (t := 3) (B := 72765) (T := 1.23) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) c3).1
    obtain c | c | c : #J = 1 ∨ #J = 2 ∨ #J = 3 := by omega
    · obtain ⟨i, rfl⟩ := card_eq_one.1 c
      refine (few_le shape_shift shape_cell hy (one (by positivity)) (oneSlot cellSq 0.0627 i shape_cell
        (cell_beyond (by norm_num) (by norm_num)))).trans ?_
      rw [card_singleton]
      norm_num [q, plantLevel]
    · have large : Large 2 41378 16 := Few.large (d := 8) (n := 32) (B := 41377) rfl (by decide) (by decide)
        (by norm_num) (by norm_num [q, Nat.factorial]) fun _ _ => by omega
      have hT := Fine.total_le_large shape_cell large (c := 0.91) (δ := 0.000169) (m := 128) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (cell_beyond (by norm_num) (by norm_num)) (by norm_num) (by norm_num) c
      have p0 := power_nonneg shape_cell 128
      have p1 := cell_high (show 21 ≤ 128 by norm_num)
      refine (few_le shape_shift shape_cell hy (T := 1 + 0.000169 ^ 16 * (224 + q * 0.91 ^ 128) ^ 2)
        (one (by positivity)) (hT.trans (by gcongr))).trans ?_
      rw [c]
      norm_num [q, plantLevel]
    · have hT := Fine.total_le_large shape_cell fewSlots.2.1 (c := 0.87) (δ := 0.003843) (m := 85) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) cell_mid (by norm_num) (by norm_num) c
      have p0 := power_nonneg shape_cell 85
      have p1 := cell_high (show 21 ≤ 85 by norm_num)
      refine (few_le shape_shift shape_cell hy (T := 1 + 0.003843 ^ 11 * (224 + q * 0.87 ^ 85) ^ 3)
        (one (by positivity)) (hT.trans (by gcongr))).trans ?_
      rw [c]
      norm_num [q, plantLevel, Nat.factorial]
  by_cases c22 : #J ≤ 22
  · obtain ⟨a, b⟩ := packed_le (t := 22) (B := 22288) (T := 9) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) c22
    exact ((both_le shape_shift shape_cell a b).trans_eq (split _)).trans (pow_le_plant (s₀ := 4) (by omega) (by omega)
      (by norm_num) (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  by_cases c52 : #J ≤ 52
  · obtain ⟨a, b⟩ := packed_le (t := 52) (B := 3441) (T := 2 ^ 113) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) c52
    exact ((both_le shape_shift shape_cell a b).trans_eq (split _)).trans (pow_le_plant (s₀ := 23) (by omega) (by omega)
      (by norm_num) (by positivity) (by norm_num [q]) (by norm_num [q, Nat.factorial]))
  · exact ((many_le shape_shift shape_cell (m := 2) (by norm_num) (by omega) plant_sums.1.2 plant_sums.2.2).trans_eq
      (one_mul _).symm).trans (pow_le_plant (s₀ := 53) (by omega) (by omega) zero_le_one (by positivity)
      (by norm_num [q]) (by norm_num [q, Nat.factorial]))

theorem choose_plant (s : ℕ) :
    Nat.choose 256 s * plantLevel s ≤ (1 / 2 ^ 388 : ℝ) + if s = 3 then 1 / 2 ^ 380 else 0 := by
  have c : (Nat.choose 256 s : ℝ) ≤ (256 : ℕ) ^ s / s.factorial := Nat.choose_le_pow_div s 256
  have f : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  have e (D : ℝ) (D0 : 0 < D) : Nat.choose 256 s * (s.factorial / 256 ^ s / D) ≤ 1 / D := by
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    push_cast
    field_simp
  unfold plantLevel
  split_ifs
  · exact (e _ (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  · exact (e _ (by positivity)).trans_eq (add_zero _).symm

theorem bound_eq_parts (psiY psiW : Fq → ℝ) (A : Mat) :
    bound psiY psiW A = part 1 128 psiY psiW A + part 129 256 psiY psiW A := by
  have dis : Disjoint (freqs 1 128) (freqs 129 256) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [mem_freqs] at h1 h2
    omega
  rw [bound, part, part, ← sum_union dis]
  refine sum_congr (Finset.ext fun v => ?_) fun _ _ => Eq.refl _
  have c : #(slots v) ≤ 256 := (card_le_univ _).trans_eq (Fintype.card_fin 256)
  simp only [mem_union, mem_freqs, mem_erase, mem_univ, and_true]
  refine ⟨fun h => ?_, fun h => h.elim (·.1) (·.1)⟩
  have := (slots_nonempty h).card_pos
  by_cases k : #(slots v) ≤ 128
  exacts [.inl ⟨h, this, k⟩, .inr ⟨h, by omega, c⟩]

theorem meanPlant : MeanPlant := by
  refine ⟨fun A => ?_, ?_⟩
  · rw [bound_eq_parts]
    exact add_nonneg (zero_le_part shape_shift shape_cell A) (zero_le_part shape_shift shape_cell A)
  have a := (partMean 1 128 shiftSq cellSq plantLevel shape_shift shape_cell one_pos plant_level_le).trans
    (sum_le_sum fun s _ => choose_plant s)
  rw [sum_add_distrib, sum_const, Nat.card_Icc, sum_ite_eq', if_pos (by simp), nsmul_eq_mul] at a
  have b := mean_many runs partMean shape_shift shape_cell (m := 1) (a := 129) (b := 256) (u := 16396) (v := 10930)
    (u' := 16384) (v' := 10946) (E := 700) (by norm_num) (by norm_num) (by norm_num) (plant_sums.1.1.trans (by norm_num))
    (plant_sums.1.2.trans (by norm_num)) (plant_sums.2.1.trans (by norm_num)) (plant_sums.2.2.trans (by norm_num))
    (by decide +kernel)
  simp only [bound_eq_parts, expect_add_distrib]
  exact (add_le_add a b).trans (by norm_num)

end Common.Regularity.Windows
