import RimeCapped.Keygen.Witness.Claims
import RimeCapped.Witness.Samplers
import Common.Tools.GaussPair
import Common.Tools.ChallengeLaw
import RimeCapped.Proof.Early.Known
/-! # Samplers on strings that meet both premises -/
set_option exponentiation.threshold 600
noncomputable section
namespace RimeCapped.Keygen.Wit
open Classical Finset Function Common Real
open scoped ENNReal
theorem approx {α β : Type} [Fintype β] [Nonempty β] (p : PMF α) (X : Finset α) : ∃ f : β → Option α,
    (∀ x, (f <$> unif β) (some x) ≤ p x) ∧ ∑ x ∈ X, p x ≤ (Option.isSome <$> (f <$> unif β)) true + #X / (Fintype.card β : ℝ≥0∞) := by
  set N := Fintype.card β with hN
  have N0 : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  let m (x : α) : ℕ := ⌊N * (p x).toReal⌋₊
  have lo (x) : (m x : ℝ) ≤ N * (p x).toReal := Nat.floor_le (by positivity)
  have hi (x) : N * (p x).toReal < m x + 1 := Nat.lt_floor_add_one _
  have one : ∑ x ∈ X, (p x).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum fun x _ => p.apply_ne_top x]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (ENNReal.sum_le_tsum X).trans_eq p.tsum_coe)
  have c : Fintype.card (Σ x : X, Fin (m x)) = ∑ x ∈ X, m x := by simp [sum_attach X m]
  have le : Fintype.card (Σ x : X, Fin (m x)) ≤ N := by
    rw [c]; have : ((∑ x ∈ X, m x : ℕ) : ℝ) ≤ N := by
      push_cast; refine (sum_le_sum fun x _ => lo x).trans ?_; rw [← mul_sum]; nlinarith
    exact_mod_cast this
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let f : β → Option α := extend e (fun s => some s.1.1) fun _ => none
  have fe (s) : f (e s) = some s.1.1 := e.injective.extend_apply ..
  have fn (b) (h : ¬ ∃ s, e s = b) : f b = none := extend_apply' _ _ _ h
  have mass (E : Option α → Prop) : ((f <$> unif β).toOuterMeasure {o | E o}) = #{b | E (f b)} / (N : ℝ≥0∞) := by
    rw [show f <$> unif β = (unif β).map f from rfl, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
    congr 2; rw [Fintype.card_subtype]; rfl
  refine ⟨f, fun x => ?_, ?_⟩
  · rw [← PMF.toOuterMeasure_apply_singleton, show ({some x} : Set (Option α)) = {o | o = some x} from rfl, mass]
    have k : #{b | f b = some x} ≤ m x := by
      by_cases hx : x ∈ X
      · refine le_trans (card_le_card (t := univ.image fun j : Fin (m x) => e ⟨⟨x, hx⟩, j⟩) fun b hb => ?_) (card_image_le.trans (by simp))
        have hb := (mem_filter.1 hb).2
        by_cases h : ∃ s, e s = b
        · obtain ⟨⟨⟨y, hy⟩, j⟩, rfl⟩ := h
          rw [fe] at hb; cases hb; exact mem_image.2 ⟨j, mem_univ _, rfl⟩
        · rw [fn b h] at hb; cases hb
      · refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun b _ hb => ?_))) (Nat.zero_le _)
        by_cases h : ∃ s, e s = b
        · obtain ⟨⟨⟨y, hy⟩, j⟩, rfl⟩ := h
          rw [fe] at hb; cases hb; exact hx hy
        · rw [fn b h] at hb; cases hb
    refine ENNReal.div_le_of_le_mul' ?_
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul N0.le, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (le_trans (Nat.cast_le.2 (by convert k)) (lo x))
  · have s : (Option.isSome <$> (f <$> unif β)) true = (f <$> unif β).toOuterMeasure {o | o.isSome = true} := by
      rw [← PMF.toOuterMeasure_apply_singleton]; exact PMF.toOuterMeasure_map_apply ..
    rw [s, mass, ← ENNReal.add_div]
    have k : ∑ x ∈ X, m x ≤ #{b | (f b).isSome = true} := by
      rw [← c, ← card_univ, ← card_map e]
      exact card_le_card fun b hb => by obtain ⟨s, -, rfl⟩ := mem_map.1 hb; simp [fe]
    refine (ENNReal.le_div_iff_mul_le (by simp [hN]) (by simp)).2 ?_
    rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 fun x _ => p.apply_ne_top x), ENNReal.toReal_sum fun x _ => p.apply_ne_top x,
      ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (by positivity), ← Nat.cast_add, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((∑ x ∈ X, m x : ℕ) : ℝ) ≤ #{b | (f b).isSome = true} := by exact_mod_cast k
    have t : ∑ x ∈ X, N * (p x).toReal ≤ ∑ x ∈ X, ((m x : ℝ) + 1) := sum_le_sum fun x _ => (hi x).le
    rw [← mul_sum, sum_add_distrib] at t
    push_cast at this ⊢; simp at t; rw [mul_comm]; refine t.trans (add_le_add (this.trans_eq (by congr)) le_rfl)

def cube (n R : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Icc (-(R : ℤ)) R
theorem mem_cube {n R : ℕ} {v : Fin n → ℤ} (h : size v ≤ R) : v ∈ cube n R := Fintype.mem_piFinset.2 fun i => by
  have : (v i).natAbs ≤ R := (le_sup (f := fun i => (v i).natAbs) (mem_univ i)).trans h
  rw [mem_Icc]; omega
theorem card_cube (n R : ℕ) : #(cube n R) = (2 * R + 1) ^ n := by
  rw [cube, Fintype.card_piFinset_const, Int.card_Icc]; congr 1; omega
attribute [irreducible] cube
def boxes (R : ℕ) : Finset Pair := cube _ R ×ˢ cube _ R
theorem mem_boxes {R : ℕ} {x : Pair} (h : ¬ (R < size x.1 ∨ R < size x.2)) : x ∈ boxes R :=
  mem_product.2 ⟨mem_cube (not_lt.1 (not_or.1 h).1), mem_cube (not_lt.1 (not_or.1 h).2)⟩
theorem pow_step {a k n m c d e : ℕ} (h : a ≤ 2 ^ k) (l : k * (n + m) + c ≤ 8 * d * e) : a ^ n * a ^ m * 2 ^ c ≤ ((2 ^ 8) ^ d) ^ e := by
  rw [← pow_add, ← pow_mul, ← pow_mul]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by rwa [← mul_assoc])
theorem card_fun3 (a b c : ℕ) : Fintype.card (Fin a → Fin b → Fin c) = (c ^ b) ^ a := by simp only [Fintype.card_fun, Fintype.card_fin]
theorem card_strings : Fintype.card Strings = ((2 ^ 8) ^ 136) ^ 320 := by
  simp only [Fintype.card_fun, Fintype.card_fin]; congr 2
theorem card_boxes (R : ℕ) (h : 2 * R + 1 ≤ 2 ^ 22) : ∃ X : Finset Pair, #X * 2 ^ 100 ≤ Fintype.card Strings ∧ ∀ x, ¬ (R < size x.1 ∨ R < size x.2) → x ∈ X := by
  refine ⟨boxes R, ?_, fun x => mem_boxes⟩
  rw [boxes, card_product, card_cube, card_cube, card_strings]
  exact pow_step (k := 22) h (by norm_num)
theorem tail_small {s c : ℝ} (hs : s ≠ 0) (h : s ^ 2 ≤ 2 ^ 31) (hc : c ≤ 2 ^ 12) (c0 : 0 ≤ c) :
    c * exp (-(((2 ^ 20 : ℕ) : ℝ) + 1) ^ 2 / (2 * s ^ 2)) ≤ 1 / 2 ^ 100 := by
  have s0 : 0 < s ^ 2 := by positivity
  have e : -(((2 ^ 20 : ℕ) : ℝ) + 1) ^ 2 / (2 * s ^ 2) ≤ -(256 : ℕ) := by
    rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
  have two : (2 : ℝ) ^ 256 ≤ exp (256 : ℕ) := by
    rw [← mul_one ((256 : ℕ) : ℝ), exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (by have := add_one_le_exp (1 : ℝ); linarith) _
  have : exp (-(((2 ^ 20 : ℕ) : ℝ) + 1) ^ 2 / (2 * s ^ 2)) ≤ 1 / 2 ^ 256 := (exp_le_exp.2 e).trans (by
    rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) two)
  exact (mul_le_mul hc this (exp_pos _).le (by positivity)).trans (by norm_num)
/-- A sampler on the 320 blocks that fails with chance at most 2^-98 and is close to the Gaussian on the grid. -/
theorem piece_ok {s1 s2 : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (b1 : s1 ^ 2 ≤ 2 ^ 31) (b2 : s2 ^ 2 ≤ 2 ^ 31) : ∃ f : Strings → Option Pair,
    .ofReal (1 - 1 / 2 ^ 98) ≤ (Option.isSome <$> (f <$> unif Strings)) true ∧ Close (2816 / 2 ^ 80) (sure (f <$> unif Strings)) (gauss₂ s1 s2) := by
  obtain ⟨X, cX, mX⟩ := card_boxes (2 ^ 20) (by norm_num)
  obtain ⟨f, up, low⟩ := approx (β := Strings) (gauss₂ s1 s2) X
  generalize Fintype.card Strings = N at cX low
  set M := (Option.isSome <$> (f <$> unif Strings)) true with hM
  have t := (Gauss.size_tail₂ h1 h2 (2 ^ 20) (2 ^ 20)).trans (add_le_add (ENNReal.ofReal_le_ofReal (tail_small h1 b1 (by norm_num) (by norm_num)))
    (ENNReal.ofReal_le_ofReal (tail_small h2 b2 (by norm_num) (by norm_num))))
  have c : #X / (N : ℝ≥0∞) ≤ .ofReal (1 / 2 ^ 100) := by
    refine ENNReal.div_le_of_le_mul' ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((#X * 2 ^ 100 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 cX
    rw [mul_one_div, le_div_iff₀ (by positivity)]; exact_mod_cast this
  have one : 1 ≤ ∑ x ∈ X, gauss₂ s1 s2 x + (.ofReal (1 / 2 ^ 100) + .ofReal (1 / 2 ^ 100)) := by
    rw [← event_compl (gauss₂ s1 s2) X, PMF.toOuterMeasure_apply_finset]
    refine add_le_add le_rfl (le_trans ?_ t)
    rw [← mean_ind_set]
    exact mean_mono _ fun x _ => ind_mono fun h => by by_contra k; exact h (mem_coe.2 (mX x k))
  have m : .ofReal (1 - 1 / 2 ^ 98) ≤ M := by
    have := one.trans (add_le_add (low.trans (add_le_add le_rfl c)) le_rfl)
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at this
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, tsub_le_iff_right]
    exact this.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by norm_num)))
  have m0 : M ≠ 0 := ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le m).ne'
  refine ⟨f, m, by positivity, ?_⟩
  have r : RatioLe (.ofReal (exp (2816 / 2 ^ 80))) (sure (f <$> unif Strings)) (gauss₂ s1 s2) := fun x => by
    rw [sure_apply m0, ← hM, div_eq_mul_inv, mul_comm]
    refine mul_le_mul' ((ENNReal.inv_le_inv.2 m).trans ?_) (up x)
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _))
    norm_num
  refine (r.renyi_le (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, mul_comm]

end RimeCapped.Keygen.Wit
