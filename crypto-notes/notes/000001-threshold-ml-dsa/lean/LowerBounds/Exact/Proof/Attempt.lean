import LowerBounds.Exact.Proof.Law
import Common.Regularity.Proof.CellsPieces
/-! # A passing attempt is a pass of the stock signer's loop

The tests that a pattern records are those of FIPS 204's loop, and the test on `c t₀` never fails, so the signature or
refusal of an attempt is the stock attempt's. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Finset Common Common.Regularity
open scoped BigOperators

theorem abs_lt_iff_natAbs {x : ℤ} {n : ℕ} : |x| < (n : ℤ) ↔ x.natAbs < n := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast Iff.rfl

/-- The test on `c t₀` never fails, since `c` has at most 49 signs and `t₀` lies in `(-4096, 4096]`. -/
theorem ct0_passes (o : Out) (t : Vec 6 Fq) : size (centred (scale (sampleInBall o) (modq (low t)))) < 261888 := by
  rw [size_lt_iff (by norm_num)]
  intro k
  have hb := abs_scale_low o t k
  rw [scale_modq]
  show ((((scale (sampleInBall o) (low t) k : ℤ) : Fq)).valMinAbs).natAbs < 261888
  rw [centred_of rfl (by rw [abs_le] at hb; omega) (by rw [abs_le] at hb; omega)]
  rw [abs_le] at hb; omega

theorem hintsOf_pattern {z : Vec 5 Fq} {r e : Vec 6 Fq} (h : ∀ k, |lowBits r k| < 261888 - 196) :
    hintsOf (pattern z r e) = makeHint (-e) (r + e) := by
  funext k
  simp only [hintsOf, pattern, if_pos (h k), Option.some.injEq, Bool.decide_eq_true]

theorem passes_pattern {z : Vec 5 Fq} {r e : Vec 6 Fq} :
    Passes (pattern z r e) ↔ size (centred z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧
      weight (makeHint (-e) (r + e)) ≤ 55 := by
  have h1 : (∀ i, (pattern z r e).1 i = true) ↔ size (centred z) < 524288 - 196 := by
    rw [size_lt_iff (by norm_num)]; simp [pattern, centred]
  have h2 : (∀ k, (pattern z r e).2 k ≠ none) ↔ ∀ k, |lowBits r k| < 261888 - 196 := by
    refine forall_congr' fun k => ?_
    simp only [pattern]
    split_ifs with h
    · exact iff_of_true (Option.some_ne_none _) h
    · exact iff_of_false (fun x => x rfl) h
  have h3 : (∀ k, |lowBits r k| < 261888 - 196) ↔ size (lowBits r) < 261888 - 196 := by
    rw [size_lt_iff (by norm_num)]
    refine forall_congr' fun k => ?_
    rw [Int.abs_eq_natAbs]; omega
  rw [Passes, h1, h2]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, h3.1 b, hintsOf_pattern b ▸ c⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, h3.2 b, (hintsOf_pattern (z := z) (h3.2 b)).symm ▸ c⟩

theorem signature_eq (ct : Bytes) (z : Vec 5 Fq) (r : Vec 6 Fq) (o : Out) (t : Vec 6 Fq) :
    let e := scale (sampleInBall o) (modq (low t))
    (if Passes (pattern z r e) then some (⟨ct, z, hintsOf (pattern z r e)⟩ : Sig) else none) =
      if size (centred z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧ size (centred e) < 261888 ∧
        weight (makeHint (-e) (r + e)) ≤ 55 then some ⟨ct, z, makeHint (-e) (r + e)⟩ else none := by
  intro e
  have he := ct0_passes o t
  by_cases h : Passes (pattern z r e)
  · have h' := passes_pattern.1 h
    have hl : ∀ k, |lowBits r k| < 261888 - 196 := by
      have := h'.2.1; rw [size_lt_iff (by norm_num)] at this
      intro k; rw [Int.abs_eq_natAbs]; have := this k; omega
    rw [if_pos h, if_pos ⟨h'.1, h'.2.1, he, h'.2.2⟩, hintsOf_pattern hl]
  · rw [if_neg h, if_neg fun h' => h (passes_pattern.2 ⟨h'.1, h'.2.1, h'.2.2.2⟩)]

theorem stockAttempt : StockAttempt := by
  intro Q R hash A s mu
  simp only [attempt, Stock.attempt, challengeOf, prog_map_eq, prog_bind_assoc, prog_pure_bind]
  refine congrArg _ (funext fun y => congrArg _ (funext fun o1 => congrArg _ (funext fun o2 => ?_)))
  exact congrArg pure (signature_eq _ _ _ o2 _)

end LowerBounds.Exact
