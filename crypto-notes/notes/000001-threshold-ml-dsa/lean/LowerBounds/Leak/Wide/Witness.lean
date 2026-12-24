import LowerBounds.Leak.Wide.Main
import LowerBounds.Leak.Open.Witness
/-! # Wide keys meet the premises, and the size of the key is needed -/
noncomputable section
namespace LowerBounds.Leak.Wide.Witness
open Classical Finset Common Open Open.Witness Leak.Witness
open scoped ENNReal
attribute [local irreducible] LowerBounds.Leak.Ball

/-- **Witness.** With the stock nonce and uniform challenges, `2^41` responses give each `s₁` of size at most 3,500, but for the
chance 1/64. No event of the run is left out. -/
theorem stock_nonce (s : Vec 5 ℤ) (hs : size s ≤ 3500) :
    (stockNonce.run uniform (2 ^ 41) ()).toOuterMeasure
      {L | clipped (2 ^ 19 + 98 * 3500 + 1) 3500 (shown id s L) ≠ s} ≤ 1 / 64 := by
  have h := anyNonce65 (2 ^ 41) 3500 1 Unit _ stockNonce () uniform id s one_pos (by norm_num) uniform_fair hs
  rw [← PMF.toOuterMeasure_apply_inter_support]
  refine (MeasureTheory.measure_mono ?_).trans h
  rintro L ⟨hne, hL⟩
  refine ⟨by simpa using hne, fun p hp => uniform_ball _ (mem_of_mem_run _ _ _ _ L hL p hp).1, ?_⟩
  rw [one_mul, List.countP_eq_length.2 fun p hp => ?_, length_of_mem_run _ _ _ _ L hL]
  obtain ⟨-, st, st', h2⟩ := mem_of_mem_run _ _ _ _ L hL p hp
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h2
  exact decide_eq_true ((congrArg Prod.fst e) ▸ size_boxInt (by norm_num) (by norm_num) hy)

/-- **Witness.** Under the matrix `tall`, an observer finds each key of size at most 2,048 after `2^31` sessions at the second
width 24,500, and each key of size at most 1,800 after `2^30` sessions at 12,500. -/
theorem observer (s : Pair) (h1 : size s.1 ≤ 3500) :
    (size s.2 ≤ 2048 → ((gaussian 124000 24500 (pure 0)).run ballLaw (2 ^ 31) ()).toOuterMeasure
      {L | recoverWith tall (image tall (s + 0)) 0 (view tall (s + 0) Prod.fst Prod.snd L) ≠ s + 0} ≤ 1 / 15) ∧
    (size s.2 ≤ 1800 → ((gaussian 124000 12500 (pure 0)).run ballLaw (2 ^ 30) ()).toOuterMeasure
      {L | recoverWith tall (image tall (s + 0)) 0 (view tall (s + 0) Prod.fst Prod.snd L) ≠ s + 0} ≤ 1 / 15) :=
  ⟨key65 _ 2048 24500 _ _ _ _ s 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tall_injective
      (h1.trans (by norm_num)),
    key65 _ 1800 12500 _ _ _ _ s 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tall_injective
      (h1.trans (by norm_num))⟩

/-- **Witness.** Insiders hold any part `o` of the key and any parts of the nonces, and miss a part of size at most 500. They find the
key after `2^27` sessions if the piece of the second nonce that they miss has width 5,943, and after `2^26` at 2,600. -/
theorem insiders (μ : PMF Pair) (s o : Pair) (h1 : size s.1 ≤ 3500) (h2 : size s.2 ≤ 500) :
    ((gaussian 30075 5943 μ).run ballLaw (2 ^ 27) ()).toOuterMeasure
      {L | recoverWith tall (image tall (s + o)) o (view tall (s + o) Prod.fst Prod.snd L) ≠ s + o} ≤ 1 / 15 ∧
    ((gaussian 9233 2600 μ).run ballLaw (2 ^ 26) ()).toOuterMeasure
      {L | recoverWith tall (image tall (s + o)) o (view tall (s + o) Prod.fst Prod.snd L) ≠ s + o} ≤ 1 / 15 :=
  ⟨key65 _ 500 5943 _ _ _ _ s o (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tall_injective
      (h1.trans (by norm_num)) h2,
    key65 _ 500 2600 _ _ _ _ s o (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tall_injective
      (h1.trans (by norm_num)) h2⟩

/-- **Witness.** If the part that they miss has size at most 980, `2^28` sessions give the key at width 5,943. -/
theorem insiders_wide (μ : PMF Pair) (s o : Pair) (h1 : size s.1 ≤ 3500) (h2 : size s.2 ≤ 980) :
    ((gaussian 30075 5943 μ).run ballLaw (2 ^ 28) ()).toOuterMeasure
      {L | recoverWith tall (image tall (s + o)) o (view tall (s + o) Prod.fst Prod.snd L) ≠ s + o} ≤ 1 / 15 :=
  key65 _ 980 5943 _ _ _ _ s o (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tall_injective
    (h1.trans (by norm_num)) h2

/-- **Control.** The clipped estimate for size `S` has size at most `S`. So it misses each wider key on each view, and the count
`2^39 / g²` of `Leak.AnyNonce65`, whose estimate has `S = 4`, is for keys of size at most 4. -/
theorem size_needed {ℓ : ℕ} (K : ℝ) (S : ℕ) (V : List (Poly × Vec ℓ ℤ)) (s : Vec ℓ ℤ) (hs : S < size s) : clipped K S V ≠ s := by
  rintro h
  refine absurd (size_le_iff.2 fun i => ?_) (not_le.2 hs)
  have h1 : #{a ∈ (Ico (-S) S : Finset ℤ) | 0 < score K V i ((a : ℤ) + 1 / 2)} ≤ #(Ico (-(S : ℤ)) S) := card_filter_le _ _
  rw [Int.card_Ico] at h1
  rw [← h, clipped]
  omega

/-- **Control.** At an `s₂` of size 763 the averaging bound after `2^26` attempts at width 5,943 is above 1, for each bound on
the size of the nonce, so this bound proves nothing at that count for a key this wide. -/
theorem bound_void (B : ℕ) : 1 < bound 6 49 (2 ^ 26) (5943 ^ 2) 763 B := by
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have h : Real.exp (-5) ≤ Real.exp (-((49 : ℕ) * (2 ^ 26 : ℕ) : ℝ) /
      (8 * 5943 ^ 2 + 16 * (49 : ℕ) * ((763 : ℕ) : ℝ) ^ 2 + 2 * (49 : ℕ) * (B + (49 : ℕ) * (763 : ℕ)))) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; push_cast; linarith
  have h5 : Real.exp 5 < 3 ^ 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, ← Real.exp_one_pow]
    exact pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le (by norm_num)
  have h6 : 1 / 3 ^ 5 < Real.exp (-5) := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 5) h5
  rw [bound]; push_cast at h ⊢; linarith

end LowerBounds.Leak.Wide.Witness
