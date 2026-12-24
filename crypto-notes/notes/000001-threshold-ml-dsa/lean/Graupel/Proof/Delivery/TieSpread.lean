import Graupel.Proof.Delivery.TiePlan
open Graupel.Proof.Signer
/-! # Graupel: the 16 best offsets of w give 16 different high parts, for almost every matrix

Two offsets with one high part make a fixed combination of shifts of A's first two columns short in every coefficient.
That combination is uniform, and a uniform vector is short in all 1,536 coefficients with chance at most 4 ^ -1536. -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

/-! ## One coefficient -/
/-- The rounding of one coefficient to 14 bits. -/
def enc1 (x : Fq) : ZMod (2 ^ 14) := ((2 ^ (14 + 1) * x.val + q) / (2 * q) : ℕ)
set_option maxRecDepth 100000 in
/-- Two numbers in one bucket differ by less than a bucket. -/
theorem bucket_near {p p' : Rounded} (h : roundedHigh p = roundedHigh p') (i : Fin (6 * 256)) :
    ((p i - p' i) + 1023).val ≤ 2046 := by
  have e := congrFun h i
  simp only [roundedHigh] at e
  have lt (x : ZMod (2 ^ 14)) : (x + (512 : ZMod (2 ^ 14))).val / 1024 < 16 := by
    have := ZMod.val_lt (x + (512 : ZMod (2 ^ 14))); norm_num at this; omega
  have e' : (p i + 512).val / 1024 = (p' i + 512).val / 1024 := by
    have := congrArg ZMod.val e
    rwa [ZMod.val_cast_of_lt (lt _), ZMod.val_cast_of_lt (lt _)] at this
  have a := ZMod.val_lt (p i + 512)
  have b := ZMod.val_lt (p' i + 512)
  have d : (((p i - p' i + 1023).val : ℕ) : ℤ) = (((p i + 512).val : ℤ) - (p' i + 512).val + 1023) % ((2 ^ 14 : ℕ) : ℤ) := by
    rw [← ZMod.val_intCast]
    congr 1
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_ofNat]
    ring_nf
  rw [show ((2 ^ 14 : ℕ) : ℤ) = 16384 by norm_num] at d
  have a' : (p i + 512).val < 16384 := a
  have b' : (p' i + 512).val < 16384 := b
  generalize (p i + 512).val = av at e' a' d
  generalize (p' i + 512).val = bv at e' b' d
  omega
/-- The rounding to 14 bits as a number. -/
def encNat (x : Fq) : ℕ := (2 ^ (14 + 1) * x.val + q) / (2 * q)
set_option maxRecDepth 100000 in
/-- Rounded differences that stay in one bucket come from a difference that is short modulo q. -/
theorem coord (x0 x0' x1 x1' : Fq) (h : ((enc1 x0 - enc1 x0' + (enc1 x1 - enc1 x1')) + 1023).val ≤ 2046) :
    (x0 - x0' + (x1 - x1')).val ≤ 525100 ∨ 7855300 ≤ (x0 - x0' + (x1 - x1')).val := by
  have hz : (((x0 - x0' + (x1 - x1')).val : ℕ) : ℤ) = ((x0.val : ℤ) - x0'.val + ((x1.val : ℤ) - x1'.val)) % ((q : ℕ) : ℤ) := by
    rw [← ZMod.val_intCast]
    congr 1
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hd : (((enc1 x0 - enc1 x0' + (enc1 x1 - enc1 x1') + 1023).val : ℕ) : ℤ) =
      (((encNat x0 : ℕ) : ℤ) - (encNat x0' : ℕ) + (((encNat x1 : ℕ) : ℤ) - (encNat x1' : ℕ)) + 1023) % ((2 ^ 14 : ℕ) : ℤ) := by
    rw [← ZMod.val_intCast]
    congr 1
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, enc1, encNat]
    rfl
  have h' : (((enc1 x0 - enc1 x0' + (enc1 x1 - enc1 x1') + 1023).val : ℕ) : ℤ) ≤ 2046 := by exact_mod_cast h
  rw [hd] at h'
  -- the rounding of each value is within half a step
  have en (x : Fq) : |16384 * (x.val : ℤ) - 8380417 * (encNat x : ℤ)| ≤ 4190208 := by
    have := ZMod.val_lt x
    simp only [encNat, q] at this ⊢
    rw [abs_le]
    constructor <;> omega
  have v (x : Fq) : (x.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt x
  have hS := en x0; have hS' := en x0'; have hT := en x1; have hT' := en x1'
  have va := v x0; have vb := v x0'; have vc := v x1; have vd := v x1'
  rw [abs_le] at hS hS' hT hT'
  generalize (encNat x0 : ℤ) = E0 at hS h'
  generalize (encNat x0' : ℤ) = E0' at hS' h'
  generalize (encNat x1 : ℤ) = E1 at hT h'
  generalize (encNat x1' : ℤ) = E1' at hT' h'
  have goal : ((x0 - x0' + (x1 - x1')).val : ℤ) ≤ 525100 ∨ 7855300 ≤ ((x0 - x0' + (x1 - x1')).val : ℤ) := by
    rw [hz]
    generalize (x0.val : ℤ) = X0 at *
    generalize (x0'.val : ℤ) = X0' at *
    generalize (x1.val : ℤ) = X1 at *
    generalize (x1'.val : ℤ) = X1' at *
    simp only [q] at *
    norm_num at h' ⊢
    -- Z = X0 - X0' + X1 - X1' - q e, and S + 1023 = 16384 p + s
    obtain ⟨e, he⟩ : ∃ e, X0 - X0' + (X1 - X1') = 8380417 * e + (X0 - X0' + (X1 - X1')) % 8380417 :=
      ⟨(X0 - X0' + (X1 - X1')) / 8380417, by omega⟩
    obtain ⟨p, hp⟩ : ∃ p, E0 - E0' + (E1 - E1') + 1023 = 16384 * p + (E0 - E0' + (E1 - E1') + 1023) % 16384 :=
      ⟨(E0 - E0' + (E1 - E1') + 1023) / 16384, by omega⟩
    have z0 := Int.emod_nonneg (X0 - X0' + (X1 - X1')) (by norm_num : (8380417 : ℤ) ≠ 0)
    have z1 := Int.emod_lt_of_pos (X0 - X0' + (X1 - X1')) (by norm_num : (0 : ℤ) < 8380417)
    have s0 := Int.emod_nonneg (E0 - E0' + (E1 - E1') + 1023) (by norm_num : (16384 : ℤ) ≠ 0)
    generalize (X0 - X0' + (X1 - X1')) % 8380417 = Z at *
    generalize (E0 - E0' + (E1 - E1') + 1023) % 16384 = s at *
    -- 16384 Z = 8380417 (16384 (p - e) + s - 1023) + A, with |A| ≤ 4 * 4190208
    have key : 16384 * Z = 8380417 * (16384 * (p - e) + (s - 1023)) +
        ((16384 * X0 - 8380417 * E0) - (16384 * X0' - 8380417 * E0') + (16384 * X1 - 8380417 * E1) - (16384 * X1' - 8380417 * E1')) := by
      linear_combination (-16384) * he + 8380417 * hp
    have k0 : 0 ≤ p - e := by
      by_contra c
      have : p - e ≤ -1 := by omega
      nlinarith
    have k1 : p - e ≤ 1 := by
      by_contra c
      have : 2 ≤ p - e := by omega
      nlinarith
    rcases (show p - e = 0 ∨ p - e = 1 by omega) with k | k
    · left; rw [k] at key; nlinarith
    · right; rw [k] at key; nlinarith
  exact_mod_cast goal

/-! ## The offsets -/
/-- The two shifts of an offset. -/
def shifts (k : Fin 8192) : ZMod 512 × ZMod 512 := ((k.val : ZMod 512), ((k.val / 512 : ℕ) : ZMod 512))
theorem shifts_ne {k k' : Fin 8192} (h : k ≠ k') : (shifts k).1 ≠ (shifts k').1 ∨ (shifts k).2 ≠ (shifts k').2 := by
  by_contra c
  push_neg at c
  obtain ⟨c1, c2⟩ := c
  simp only [shifts, ZMod.natCast_eq_natCast_iff'] at c1 c2
  have := k.isLt
  have := k'.isLt
  exact h (Fin.ext (by omega))
/-- The values within about 525,100 of 0 modulo q. -/
def shortSet : Finset Fq := univ.filter fun u => u.val ≤ 525100 ∨ 7855300 ≤ u.val
theorem card_shortSet : #shortSet ≤ 1050218 := by
  refine (card_le_card_of_injOn ZMod.val (t := range 525101 ∪ Ico 7855300 8380417) (fun u m => ?_)
    (fun a _ b _ e => ZMod.val_injective _ e)).trans ((card_union_le _ _).trans (by simp))
  simp only [shortSet, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m
  have : u.val < 8380417 := ZMod.val_lt u
  simp only [coe_union, coe_range, coe_Ico, Set.mem_union, Set.mem_Iio, Set.mem_Ico]
  omega
/-- The vectors whose coefficients are all short. -/
def shorts : Finset (Vec 6 Fq) := univ.filter fun Z => ∀ i, Z i ∈ shortSet
/-- Two offsets with one high part, for some w, put the gap of their shifts in the short vectors. -/
theorem gap_short (A : Mat) (w : Rounded) {k k' : Fin 8192} (h : highPart A w k = highPart A w k') :
    Gate.gap (shifts k).1 (shifts k').1 (shifts k).2 (shifts k').2 A ∈ shorts := by
  simp only [shorts, mem_filter, mem_univ, true_and]
  intro i
  have near := bucket_near h i
  have e : offsetPoint A w k i - offsetPoint A w k' i =
      enc1 (rot (shifts k).1 (column A 0) i) - enc1 (rot (shifts k').1 (column A 0) i) +
        (enc1 (rot (shifts k).2 (column A 1) i) - enc1 (rot (shifts k').2 (column A 1) i)) := by
    simp only [offsetPoint, Pi.add_apply, shifts]
    show _ = roundTo 14 _ i - roundTo 14 _ i + (roundTo 14 _ i - roundTo 14 _ i)
    ring
  rw [e] at near
  have := coord _ _ _ _ near
  simp only [shortSet, mem_filter, mem_univ, true_and]
  exact this
/-- The 16 best offsets are different. -/
theorem ranked_inj (A : Mat) (w : Rounded) : Injective (rankedOffset A w) := by
  intro j j' e
  simp only [bestOffset] at e
  generalize hl : (List.finRange 8192).mergeSort _ = l at e
  have nd : l.Nodup := hl ▸ (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_finRange 8192)
  have len : l.length = 8192 := by rw [← hl, List.length_mergeSort, List.length_finRange]
  have hj := j.isLt
  have hj' := j'.isLt
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
  exact Fin.ext (nd.getElem_inj_iff.1 e)

/-! ## The chance -/
theorem gap_chance {e e' f f' : ZMod 512} (h : e ≠ e' ∨ f ≠ f') :
    (unif Mat).toOuterMeasure {A | Gate.gap e e' f f' A ∈ shorts} ≤ (1 / 4) ^ 1536 := by
  have := Gate.chance_onto (Gate.gap e e' f f') (Gate.gap_onto h) shorts
  rw [chance] at this
  refine (le_of_eq this).trans ?_
  have count : #shorts = #shortSet ^ (6 * 256) := by
    rw [shorts, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ x => x ∈ shortSet)),
      Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Fintype.card_coe]
  have card : Fintype.card (Vec 6 Fq) = q ^ (6 * 256) := by
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ZMod.card]
  rewrite [count, card, Nat.cast_pow, Nat.cast_pow]
  have four : (#shortSet : ℝ≥0∞) ≤ 1 / 4 * q := by
    have n : 4 * #shortSet ≤ q := by have := card_shortSet; simp only [q]; omega
    have n' : (4 : ℝ≥0∞) * #shortSet ≤ q := by exact_mod_cast n
    calc (#shortSet : ℝ≥0∞) = 1 / 4 * (4 * #shortSet) := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 1 / 4 * q := by gcongr
  refine (ENNReal.div_le_iff (pow_ne_zero _ (Nat.cast_ne_zero.2 (by norm_num))) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))).2 ?_
  rewrite [← mul_pow]
  exact pow_le_pow_left₀ zero_le four _
/-- A union bound over the indices that meet R. -/
theorem union_le {α ι : Type} [Fintype ι] (p : PMF α) (R : ι → Prop) (S : ι → α → Prop) (B : α → Prop) (x : ℝ≥0∞)
    (sub : ∀ a, B a → ∃ i, R i ∧ S i a) (each : ∀ i, R i → p.toOuterMeasure {a | S i a} ≤ x) :
    p.toOuterMeasure {a | B a} ≤ Fintype.card ι * x := by
  have cover : {a | B a} ⊆ ⋃ i ∈ univ.filter R, {a | S i a} := fun a m => by
    obtain ⟨i, r, s⟩ := sub a m
    exact Set.mem_biUnion (mem_coe.2 (mem_filter.2 ⟨mem_univ i, r⟩)) s
  refine (MeasureTheory.measure_mono cover).trans ((MeasureTheory.measure_biUnion_finset_le _ _).trans
    ((sum_le_card_nsmul _ _ x fun i m => each i (mem_filter.1 m).2).trans ?_))
  rw [nsmul_eq_mul]
  gcongr
  exact card_le_univ _
set_option exponentiation.threshold 400 in
theorem pairs_small : ((8192 * 8192 : ℕ) : ℝ≥0∞) * (1 / 4) ^ 200 ≤ 1 / 2 ^ 370 := by
  have e2 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rewrite [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]; rfl
  have e3 : (1 / 2 ^ 370 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 ^ 370) := by
    rewrite [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]; rfl
  rewrite [← ENNReal.ofReal_natCast, e2, e3, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem spread : Spread := by
  have all := union_le (unif Mat) (fun p : Fin 8192 × Fin 8192 => p.1 ≠ p.2)
    (fun p A => Gate.gap (shifts p.1).1 (shifts p.2).1 (shifts p.1).2 (shifts p.2).2 A ∈ shorts) (fun A => ¬ Apart A)
    ((1 / 4) ^ 200) (fun A bad => ?_) fun p ne =>
      (gap_chance (shifts_ne ne)).trans (pow_le_pow_right_of_le_one' (by norm_num) (by norm_num))
  · simp only [Fintype.card_prod, Fintype.card_fin] at all
    exact all.trans pairs_small
  · obtain ⟨w, hw⟩ := not_forall.1 bad
    obtain ⟨j, j', e, ne⟩ := Function.not_injective_iff.1 hw
    have apart : rankedOffset A w j ≠ rankedOffset A w j' := fun h => ne (ranked_inj A w h)
    beta_reduce at e
    generalize rankedOffset A w j = k at e apart
    generalize rankedOffset A w j' = k' at e apart
    refine ⟨(k, k'), apart, ?_⟩
    dsimp only
    with_reducible exact gap_short A w e
end Graupel.Luck.Tie
