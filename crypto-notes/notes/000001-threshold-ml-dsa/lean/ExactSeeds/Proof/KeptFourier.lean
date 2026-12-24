import ExactSeeds.Proof.KeptPlan
import ExactSeeds.Proof.KeptCore
/-! # The Fourier bound for one matrix

Sixteen intervals of far values and 16,385 single near values cut the integers modulo `q`. Their character sums give the two
envelopes on the side of `w`, and the range of the nonce gives the envelope on the fresh columns. -/
noncomputable section
set_option exponentiation.threshold 2000
namespace ExactSeeds.Proof.Kept
open Classical Finset Common Common.Regularity Common.Regularity.Ring Common.Regularity.Windows Common.Regularity.Chars
open _root_.ExactSeeds.Proof.Kept.Core
open scoped BigOperators
attribute [local irreducible] piece slots freqs

theorem q_eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]

theorem sum_look (h : Look → ℝ) : ∑ c, h c = ∑ a, h (a, none) + ∑ a, ∑ w, h (a, some w) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_option, sum_add_distrib]

theorem mem_piece {w : Fq} {c : Look} : w ∈ piece c ↔ look w = c := by
  simp only [piece, mem_filter, mem_univ, true_and]

theorem sum_piece : ∑ c, (#(piece c) : ℝ) = 8380417 := by
  have h : #(univ : Finset Fq) = ∑ c, #(piece c) := by
    rw [card_eq_sum_card_fiberwise (f := look) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun c _ => congrArg card ?_
    ext w
    rw [mem_piece, mem_filter]
    exact and_iff_right (mem_univ w)
  rw [← Nat.cast_sum, ← h, card_univ, ZMod.card, q_eq]

theorem norm_span (s : ℤ) {W : ℕ} (W0 : 0 < W) (hW : W ≤ q) (x : Fq) : ‖hat (span s W) x‖ = W * dir W x := by
  have : (W : ℝ) ≠ 0 := by exact_mod_cast W0.ne'
  rw [dir, mul_div_cancel₀ _ this, Num.hat_span s hW, Num.hat_span 0 hW, norm_mul, norm_mul, Num.norm_char, Num.norm_char]

section Pieces
variable (h : Cells)
include h

theorem card_far (a : ZMod 16) : (#(piece (a, none)) : ℝ) = 522752 := by
  obtain ⟨s, hs⟩ := h.1 a
  rw [hs, card_span s (by norm_num [q]), Nat.cast_ofNat]

theorem hat_far (a : ZMod 16) (x : Fq) : ‖hat (piece (a, none)) x‖ = 522752 * dir 522752 x := by
  obtain ⟨s, hs⟩ := h.1 a
  rw [hs, norm_span s (by norm_num) (by norm_num [q]), Nat.cast_ofNat]

theorem card_near (a : ZMod 16) (w : Fq) : (#(piece (a, some w)) : ℝ) ≤ 1 := by
  exact_mod_cast (card_le_card (h.2 a w)).trans_eq (card_singleton w)

theorem sum_near : ∑ a, ∑ w, (#(piece (a, some w)) : ℝ) = 16385 := by
  have := sum_piece
  rw [sum_look] at this
  simp only [card_far h, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat] at this
  linarith

/-- The envelope of the moduli. -/
theorem env_moduli (x : Fq) : ∑ c, ‖hat (piece c) x‖ / q ≤ mix chi (dir 522752) x := by
  have near : ∑ a, ∑ w, ‖hat (piece (a, some w)) x‖ ≤ 16385 :=
    (sum_le_sum fun a _ => sum_le_sum fun w _ => Num.norm_hat_le_card _ x).trans_eq (sum_near h)
  rw [← sum_div, sum_look]
  simp only [hat_far h, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
  rw [mix, chi, q_eq, div_le_iff₀ (by norm_num)]
  linarith

/-- The weight of a piece: its share, and 8,201 times its share if it is near. -/
theorem env_squares (x : Fq) : ∑ c, (‖hat (piece c) x‖ / q) ^ 2 / (#(piece c) / q * if c.2 ≠ none then 8201 else 1) ≤
    mix (1 / 2 ^ 22) (fun x => dir 522752 x ^ 2) x := by
  have one (a : ZMod 16) (w : Fq) : (‖hat (piece (a, some w)) x‖ / q) ^ 2 / (#(piece (a, some w)) / q * 8201) ≤
      (#(piece (a, some w)) : ℝ) / (8380417 * 8201) := by
    have h1 := Num.norm_hat_le_card (piece (a, some w)) x
    have h0 := norm_nonneg (hat (piece (a, some w)) x)
    rw [q_eq]
    generalize ‖hat (piece (a, some w)) x‖ = y at *
    have n0 : (0 : ℝ) ≤ #(piece (a, some w)) := Nat.cast_nonneg _
    generalize (#(piece (a, some w)) : ℝ) = n at *
    rcases n0.eq_or_lt with rfl | n0
    · simp
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ h0 h1 2]
  have near := (sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun w (_ : w ∈ univ) => one a w).trans_eq
    (by simp only [← sum_div]; rw [sum_near h])
  rw [sum_look]
  simp only [hat_far h, card_far h, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat, ne_eq,
    not_true_eq_false, if_false, reduceCtorEq, not_false_eq_true, if_true]
  refine (add_le_add le_rfl near).trans ?_
  rw [mix, show ((522752 * dir 522752 x / 8380417) ^ 2 / (522752 / 8380417 * 1) : ℝ) =
    522752 / 8380417 * dir 522752 x ^ 2 by field_simp]
  nlinarith [sq_nonneg (dir 522752 x)]

theorem sum_weight (u : ℝ) : ∑ c, (#(piece c) / q * if c.2 ≠ none then u else 1 : ℝ) = 1 - chi + chi * u := by
  rw [sum_look]
  simp only [card_far h, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat, ne_eq,
    not_true_eq_false, if_false, reduceCtorEq, not_false_eq_true, if_true, ← sum_mul, ← sum_div, sum_near h]
  rw [chi, q_eq]
  ring

end Pieces

theorem sum_pieces_div : ∑ c, (#(piece c) / q : ℝ) = 1 := by
  rw [← sum_div, sum_piece, q_eq, div_self (by norm_num)]

theorem sum_flat : ∑ v, flat v = 1 := by
  simp only [flat]
  rw [sum_views fun _ c => (#(piece c) / q : ℝ), sum_pieces_div, prod_const_one]

theorem mass_nonneg (A : Mat) (b : Vec 6 Fq) (v : Vec 6 Look) : 0 ≤ mass A b v :=
  expect_nonneg fun _ _ => by split_ifs <;> norm_num

theorem gap_le_one (A : Mat) (b : Vec 6 Fq) : gap A b ≤ 1 := by
  refine (sum_le_sum fun v _ => max_le (sub_le_self _ (mass_nonneg A b v)) ?_).trans_eq sum_flat
  exact prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sum_glue (x : Vec 5 Fq) (z : Vec 2 Fq) : ∑ i, x i * glue 0 z i = ∑ i, freshOf x i * z i := by
  refine (Fintype.sum_of_injective (fun i : Fin (2 * 256) => (⟨768 + i, by have := i.2; omega⟩ : Fin (5 * 256)))
    (fun i j e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))) _ _ (fun i hi => ?_) fun i => ?_).symm
  · have h : i.val < 768 := not_le.1 fun h =>
      hi ⟨⟨i - 768, by have := i.2; omega⟩, Fin.ext (Nat.add_sub_cancel' h)⟩
    rw [glue, dif_pos h]
    exact mul_zero _
  · rw [glue, dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _))]
    exact congrArg (fun j => freshOf x i * z j) (Fin.ext (Nat.add_sub_cancel_left ..).symm)

/-- The mean character of the image of the fresh polynomials. -/
def gamma (A : Mat) (ν : Vec 6 Fq) : ℂ := 𝔼 u : Vec 2 Digit, wave ZMod.stdAddChar ν (A.app (glue 0 (coeff u)))

theorem sum_digit (x : Fq) : ‖∑ t : Digit, (ZMod.stdAddChar (-(x * ((-524287 + t.val : ℤ) : Fq))) : ℂ)‖ =
    1048576 * dir 1048576 x := by
  have := norm_span (-524287) (W := 1048576) (by norm_num) (by norm_num [q]) x
  rw [hat_eq, ← norm_sumAt_neg, sumAt, span, sum_image (span_injOn _ (by norm_num [q])), sum_range] at this
  simp only [neg_mul, Nat.cast_ofNat] at this
  exact this

theorem norm_gamma (A : Mat) (ν : Vec 6 Fq) : ‖gamma A ν‖ = ∏ i, dir 1048576 (freshOf (adj A ν) i) := by
  have e (u : Vec 2 Digit) : wave ZMod.stdAddChar ν (A.app (glue 0 (coeff u))) =
      wave ZMod.stdAddChar (freshOf (adj A ν)) fun i => (fun t : Digit => ((-524287 + t.val : ℤ) : Fq)) (u i) := by
    rw [wave, adj_dot, sum_glue]
    rfl
  rw [gamma, (expect_congr rfl fun u _ => e u).trans
    (expect_wave (fun t : Digit => ((-524287 + t.val : ℤ) : Fq)) (freshOf (adj A ν))), norm_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [norm_div, sum_digit, Fintype.card_fin, Complex.norm_natCast]
  norm_num

theorem gamma_zero (A : Mat) : gamma A 0 = 1 := by
  simp only [gamma, wave, Pi.zero_apply, zero_mul, sum_const_zero, neg_zero, AddChar.map_zero_eq_one,
    Fintype.expect_const]

theorem split (f : Vec 6 Fq → ℂ) : ∑ ν, f ν = f 0 + ∑ ν ∈ freqs 1 128, f ν + ∑ ν ∈ freqs 129 256, f ν := by
  refine split_of (fun v => ?_) (fun v h1 h2 => ?_) f
  · rw [mem_freqs, mem_freqs]
    refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
    have h1 := (Slots.slots_nonempty h).card_pos
    have h2 : #(slots v) ≤ 256 := (card_le_univ _).trans_eq (Fintype.card_fin 256)
    by_cases c : #(slots v) ≤ 128
    exacts [.inl ⟨h, h1, c⟩, .inr ⟨h, by omega, h2⟩]
  · have := (mem_freqs.1 h1).2.2
    have := (mem_freqs.1 h2).2.1
    omega

theorem tail_number : ((1 - chi + chi * 23) ^ 1536 / 23 ^ (65 + 1) : ℝ) ≤ 1 / 2 ^ 205 := by
  have : 1 - chi + chi * 23 ≤ 1.04302 := by rw [chi, q_eq]; norm_num
  have c : 0 ≤ 1 - chi + chi * 23 := by rw [chi, q_eq]; norm_num
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ c this 1536) (by positivity)).trans (by norm_num)

theorem fourier_of (h : Cells) : Fourier := by
  intro A
  have hψ := ZMod.isPrimitive_stdAddChar q
  have n0 (c : Look) : (0 : ℝ) ≤ #(piece c) / q := by positivity
  refine ⟨gap_le_one A, fun b => ∑ v : Vec 6 Look with #{k | (v k).2 ≠ none} ≤ 65,
    ‖share piece (gamma A) ZMod.stdAddChar (freqs 129 256) b v‖, fun b => ?_, ?_⟩
  · have e := excess_le piece (gamma A) split (gamma_zero A) b (mass_nonneg A b)
      (fun v => mass_eq piece hψ _ b v _ fun u => by
        simp only [mem_piece]; exact funext_iff) fun v => #{k | (v k).2 ≠ none} ≤ 65
    have m := moduli piece (gamma A) (ψ := ZMod.stdAddChar) (f := mix chi (dir 522752))
      (fun x => by rw [ZMod.card]; exact env_moduli h x) (freqs 1 128) b
    have t := tail_le (K := Fin (6 * 256)) (fun c : Look => c.2 ≠ none) n0 (u := 23) (by norm_num) 65
    rw [sum_weight h, Fintype.card_fin] at t
    rw [ZMod.card] at e
    simp only [norm_gamma] at m
    exact e.trans (add_le_add (add_le_add (t.trans tail_number) m) le_rfl)
  · have s := squares piece (gamma A) hψ (ω := fun c => #(piece c) / q * if c.2 ≠ none then 8201 else 1)
      (fun c => mul_nonneg (n0 c) (by split_ifs <;> norm_num)) (fun c hc => ?_)
      (g := mix (1 / 2 ^ 22) fun x => dir 522752 x ^ 2) (fun x => by rw [ZMod.card]; exact env_squares h x)
      (freqs 129 256) {v : Vec 6 Look | #{k | (v k).2 ≠ none} ≤ 65}
    · have w := weight_le (K := Fin (6 * 256)) (fun c : Look => c.2 ≠ none) n0 sum_pieces_div (u := 8201) (by norm_num) 65
      have sq (ν : Vec 6 Fq) : ‖gamma A ν‖ ^ 2 = ∏ i, dir 1048576 (freshOf (adj A ν) i) ^ 2 := by
        rw [norm_gamma, prod_pow]
      simp only [sq] at s
      refine s.trans (mul_le_mul_of_nonneg_right w (sum_nonneg fun ν _ => mul_nonneg (prod_nonneg fun k _ => ?_)
        (prod_nonneg fun _ _ => sq_nonneg _)))
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
    · rcases mul_eq_zero.1 hc with e | e
      · rw [q_eq, div_eq_zero_iff, Nat.cast_eq_zero, card_eq_zero] at e
        exact e.resolve_right (by norm_num)
      · split_ifs at e <;> norm_num at e

end ExactSeeds.Proof.Kept
