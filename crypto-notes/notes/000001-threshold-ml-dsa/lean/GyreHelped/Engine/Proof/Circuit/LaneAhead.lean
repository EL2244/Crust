import GyreHelped.Engine.Proof.Circuit.LaneStep
import GyreHelped.Proof.AheadShift
import GyreHelped.Proof.AheadRange
import Common.Tools.Ring
/-! # One lane of the circuit is a lane of Ahead

Let no fresh value of a lane be zero. Then its fresh values are a draw of the lane of `GyreHelped.Statement.Ahead`
(`drawOf`), with the design's rules: the root in `[0, (q - 1)/2]`, the cube root `o^1862315`, the first candidates that pass,
and the forms of the tables. The values that the circuit shows on the lane are that lane's openings (`opened_eq`), and its
outputs are the values that the hand-off gives the lane's hidden values (`lane_eq`). -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace value)
open Gyre.Circuit (root)

/-! ## The draw of a lane -/

/-- A value as a unit, with 1 in place of 0. -/
def toUnit (x : Fq) : Fqˣ := if h : x = 0 then 1 else Units.mk0 x h
/-- The draws of one lane, from its fresh values. -/
def drawOf (z : ℕ → Fq) : Ahead.Draw :=
  (fun p => toUnit (fresh z (.bit p)), fun p => toUnit (fresh z (.trit p)), fun i => toUnit (fresh z (.cand (.inl i))),
    fun k => toUnit (fresh z (.cand (.inr k))), fun k j => toUnit (fresh z (.test (k, j))))
/-- No fresh value of the lane is zero. -/
def NonZero (z : ℕ → Fq) : Prop := ∀ p, fresh z p ≠ 0
/-- The design's roots: the square root in `[0, (q - 1)/2]` and the cube root `o^1862315`, each of its own opened value. -/
def ρ0 : Ahead.Roots := ⟨fun pw p => Gyre.Circuit.root (pw.1 p), fun pw p => cubeRoot (pw.2 p)⟩
/-- The lane of Ahead on the draws of `z`, with the design's rules. -/
def bodyOf (A : Mat) (z : ℕ → Fq) :=
  Ahead.body ρ0 Gyre.Circuit.ω A (pickFirst 1292 (5 * 256)) (pickFirst 1550 (6 * 256)) formsOf (drawOf z)

theorem toUnit_val {x : Fq} (h : x ≠ 0) : (toUnit x : Fq) = x := by rw [toUnit, dif_neg h, Units.val_mk0]
theorem toUnit_coe (u : Fqˣ) : toUnit (u : Fq) = u := Units.ext (toUnit_val u.ne_zero)

/-- The design's roots are roots. -/
theorem rho0_good : ρ0.Good := by
  refine ⟨fun pw p _ hs => ?_, fun pw p h0 ⟨y, hy⟩ => ?_⟩
  · show root (pw.1 p) ^ 2 = pw.1 p
    rw [sq, Gyre.Circuit.root_sq hs]
  · show cubeRoot (pw.2 p) ^ 3 = pw.2 p
    have hy0 : y ≠ 0 := fun e => h0 (by rw [← hy, e]; ring)
    rw [← hy, show y ^ 3 = y * (y * y) by ring, cubeRoot_cube hy0]
    ring

/-- No form of a character test vanishes. -/
theorem forms_ne : ∀ b b' x j, formsOf b b' x j ≠ 0 := formsOf_ne

/-! ## Bits and trits -/

section Digits
variable {z : ℕ → Fq}

theorem bv_bb (p : BitPlace) : bv z p = if bb z p then 1 else 0 := by simp only [bv, bb, decide_eq_true_eq]

theorem bitOf_eq (hz : NonZero z) (p : BitPlace) : Ahead.bitOf ρ0 (drawOf z) p = bb z p := by
  show decide ((toUnit (fresh z (.bit p)) : Fq) = root ((toUnit (fresh z (.bit p)) : Fq) ^ 2)) = _
  rw [toUnit_val (hz _), sq, bb]

theorem tritOf_eq (hz : NonZero z) (p : TritPlace) :
    ((Ahead.tritOf ρ0 Gyre.Circuit.ω (drawOf z) p : ℤ) : Fq) = tv z p := by
  have e : Ahead.tritOf ρ0 Gyre.Circuit.ω (drawOf z) p =
      if (toUnit (fresh z (.trit p)) : Fq) = cubeRoot ((toUnit (fresh z (.trit p)) : Fq) ^ 3) then 0
      else if (toUnit (fresh z (.trit p)) : Fq) = Gyre.Circuit.ω * cubeRoot ((toUnit (fresh z (.trit p)) : Fq) ^ 3) then 1
      else -1 := rfl
  rw [e, toUnit_val (hz _), show fresh z (.trit p) ^ 3 = fresh z (.trit p) * (fresh z (.trit p) * fresh z (.trit p)) by ring, tv]
  split_ifs <;> simp

theorem bxOf_eq (hz : NonZero z) (i : Fin 1292) : Ahead.bxOf ρ0 (drawOf z) i = fun b => bb z (.xi i b) :=
  funext fun b => bitOf_eq hz (.xi i b)
theorem brOf_eq (hz : NonZero z) (k : Fin 1550) : Ahead.brOf ρ0 (drawOf z) k = fun b => bb z (.r k b) :=
  funext fun b => bitOf_eq hz (.r k b)
theorem ubOf_eq (hz : NonZero z) (k : NK) : Ahead.ubOf ρ0 (drawOf z) k = uBits z k :=
  funext fun b => bitOf_eq hz (.u k b)
end Digits

/-! ## Sums of bits -/

/-- The number of a list of bits, as a sum in `ℤ/q`. -/
theorem value_cast {n : ℕ} (b : Fin n → Bool) :
    (value b : Fq) = ((List.finRange n).map fun i => 2 ^ i.val * (if b i then 1 else 0 : Fq)).sum := by
  rw [value, Nat.cast_sum, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The ones among the ten high bits. -/
theorem high_cast (b : Fin 23 → Bool) : ((#{i : Fin 23 | 13 ≤ i.val ∧ b i} : ℕ) : Fq) =
    ((List.finRange 23).map fun i => if 13 ≤ i.val then (if b i then 1 else 0 : Fq) else 0).sum := by
  rw [Finset.card_filter, Nat.cast_sum, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 13 ≤ i.val <;> cases b i <;> simp [h]

/-- The ones among the ten high bits and the zeros among the thirteen low bits. -/
theorem low_cast (b : Fin 23 → Bool) :
    ((#{i : Fin 23 | 13 ≤ i.val ∧ b i} + #{i : Fin 23 | i.val < 13 ∧ b i = false} : ℕ) : Fq) =
      13 + ((List.finRange 23).map fun i => (if 13 ≤ i.val then 1 else -1 : Fq) * (if b i then 1 else 0)).sum := by
  have h13 : (13 : Fq) = ∑ i : Fin 23, (if i.val < 13 then 1 else 0 : Fq) := by
    simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Finset.univ_eq_empty, Finset.sum_empty]
    norm_num
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Nat.cast_sum, ← Fin.sum_univ_def, h13,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 13 ≤ i.val
  · have h' : ¬ i.val < 13 := by omega
    cases b i <;> simp [h, h']
  · have h' : i.val < 13 := by omega
    cases b i <;> simp [h, h']

/-! ## The range test -/

section Range
variable {z : ℕ → Fq}

/-- The product that round 4 opens is the range test's product. -/
theorem ideal4_eq (_hz : NonZero z) (c : Cand) :
    ideal4 z c = Ahead.rangeProduct (fun b => bb z (c.bit b)) (fresh z (.cand c)) := by
  rw [Ahead.rangeProduct, high_cast, low_cast, ideal4, tvTimes, tvTimes, tvSum, tvSum, if_pos rfl, if_neg (by decide)]
  simp only [bv_bb]
  ring

theorem not_square_iff (hz : NonZero z) (c : Cand) : ¬ IsSquare (ideal4 z c) ↔ value (fun b => bb z (c.bit b)) < q := by
  rw [ideal4_eq hz, Ahead.isSquare_rangeProduct _ _ (hz _), not_not]

theorem ideal4_ne (hz : NonZero z) (c : Cand) : ideal4 z c ≠ 0 := by
  rw [ideal4_eq hz, Ahead.RangeTest.rangeProduct_eq]
  exact mul_ne_zero (pow_ne_zero 2 (hz _)) (Ahead.RangeTest.factor_ne_zero _)

/-- The verdicts of the candidates for `ξ` are those that the opened products give. -/
theorem vx_eq (hz : NonZero z) : Ahead.vxOf ρ0 (drawOf z) = fun i => !decide (IsSquare (ideal4 z (.inl i))) := by
  funext i
  rw [Ahead.vxOf, bxOf_eq hz, Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  exact (not_square_iff hz (.inl i)).symm

/-- The verdicts of the candidates for `R` are those that the opened products give. -/
theorem vr_eq (hz : NonZero z) : Ahead.vrOf ρ0 (drawOf z) = fun k => !decide (IsSquare (ideal4 z (.inr k))) := by
  funext k
  rw [Ahead.vrOf, brOf_eq hz, Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  exact (not_square_iff hz (.inr k)).symm

/-- A lane's own picks for `ξ` are those of its draw, once round 4 showed its products. -/
theorem ownX_eq {κ : ℕ} {an : Ans κ} {s : Fin κ} (hz : NonZero z) (h4 : ∀ c, an.o4 c s = ideal4 z c) :
    ownX an s = pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) := by
  rw [vx_eq hz, ownX]
  refine congrArg (pickFirst 1292 (5 * 256)) (funext fun i => ?_)
  rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_false_iff_not, h4]

/-- A lane's own picks for `R` are those of its draw, once round 4 showed its products. -/
theorem ownR_eq {κ : ℕ} {an : Ans κ} {s : Fin κ} (hz : NonZero z) (h4 : ∀ c, an.o4 c s = ideal4 z c) :
    ownR an s = pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf z)) := by
  rw [vr_eq hz, ownR]
  refine congrArg (pickFirst 1550 (6 * 256)) (funext fun k => ?_)
  rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_false_iff_not, h4]

theorem picks_of {f : Fin (5 * 256) → Fin 1292} (hz : NonZero z)
    (hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f) :
    pickFirst 1292 (5 * 256) (fun i => !decide (IsSquare (ideal4 z (.inl i)))) = some f := by
  rw [← vx_eq hz, hf]
theorem picks_of' {g : Fin (6 * 256) → Fin 1550} (hz : NonZero z)
    (hg : pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf z)) = some g) :
    pickFirst 1550 (6 * 256) (fun k => !decide (IsSquare (ideal4 z (.inr k)))) = some g := by
  rw [← vr_eq hz, hg]
end Range

/-! ## The hidden values and `D` -/

/-- The number of bits 3 to 22 is the number of all 23 bits divided by 8. -/
theorem value_div8 (b : Fin 23 → Bool) :
    value b / 8 = ∑ i ∈ range 23, if 3 ≤ i then 2 ^ (i - 3) * bitNat b i else 0 := by
  have hy := bitNat_le b
  have y0 := hy 0; have y1 := hy 1; have y2 := hy 2
  rw [value_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reducePow, Nat.reduceLeDiff, Nat.reduceSub,
    if_true, if_false, le_refl]
  omega

theorem div8_cast (b : Fin 23 → Bool) : ((value b / 8 : ℕ) : Fq) =
    ((List.finRange 23).map fun i => if 3 ≤ i.val then 2 ^ (i.val - 3) * (if b i then 1 else 0 : Fq) else 0).sum := by
  rw [value_div8, Nat.cast_sum, Finset.sum_range, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bitNat, dif_pos i.2]
  split_ifs <;> simp

section Hidden
variable {z : ℕ → Fq} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}

theorem xiOf_eq (hz : NonZero z) (i : Fin (5 * 256)) : Ahead.xiOf ρ0 (drawOf z) f i = tvVal z f g (.inl i) := by
  rw [Ahead.xiOf, bxOf_eq hz, value_cast]
  simp only [tvVal, bv_bb]

theorem rOf_eq (hz : NonZero z) (k : NK) : Ahead.rOf ρ0 (drawOf z) g k = tvVal z f g (.inr (.inl k)) := by
  rw [Ahead.rOf, brOf_eq hz, value_cast]
  simp only [tvVal, bv_bb]

theorem value_rBits (k : NK) : (value (rBits z g k) : Fq) = tvVal z f g (.inr (.inl k)) := by
  rw [value_cast]
  simp only [tvVal, bv_bb]
  rfl

theorem value_uBits (k : NK) : (value (uBits z k) : Fq) = tvU z k := by
  rw [value_cast]
  simp only [tvU, bv_bb]
  rfl

theorem mOf_eq (hz : NonZero z) (i : Fin (5 * 256)) :
    ((Ahead.mOf ρ0 Gyre.Circuit.ω (drawOf z) i : ℤ) : Fq) = tvM z i := by
  have e : (fun b : Fin 6 => Ahead.bitOf ρ0 (drawOf z) (.m i b)) = fun b => bb z (.m i b) := funext fun b => bitOf_eq hz _
  have e9 : ((List.finRange 6).map fun b => 9 * 2 ^ b.val * bv z (.m i b)).sum =
      9 * ((value fun b : Fin 6 => bb z (.m i b) : ℕ) : Fq) := by
    rw [value_cast, ← List.sum_map_mul_left]
    simp only [bv_bb, mul_assoc]
  rw [Ahead.mOf, e, tvM, e9, ← tritOf_eq hz, ← tritOf_eq hz]
  push_cast
  ring

theorem m'Of_eq (hz : NonZero z) (k : NK) :
    ((Ahead.m'Of ρ0 Gyre.Circuit.ω (drawOf z) k : ℤ) : Fq) = tvM' z k := by
  rw [Ahead.m'Of, bitOf_eq hz, tvM', ← tritOf_eq hz, ← tritOf_eq hz, bv_bb]
  push_cast
  ring

theorem uOf_eq (hz : NonZero z) (k : NK) : Ahead.uOf ρ0 (drawOf z) k = ((value (uBits z k) : ℕ) : ZMod 16) := by
  rw [Ahead.uOf, ubOf_eq hz]

theorem uOf_val (hz : NonZero z) (k : NK) : (((Ahead.uOf ρ0 (drawOf z) k).val : ℕ) : Fq) = tvU z k := by
  rw [uOf_eq hz, ZMod.val_cast_of_lt (Ahead.value_lt (uBits z k)), value_uBits]

/-- The picked candidates for `ξ` passed the range test. -/
theorem xi_passes (hz : NonZero z) (hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f) (i : Fin (5 * 256)) :
    value (fun b => bb z (.xi (f i) b)) < q := by
  have h := (pickFirst_good 1292 (5 * 256) _ f hf).2 i
  rw [Ahead.vxOf, bxOf_eq hz] at h
  exact of_decide_eq_true h

/-- The picked candidates for `R` passed the range test. -/
theorem r_passes (hz : NonZero z) (hg : pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf z)) = some g) (k : NK) :
    value (rBits z g k) < q := by
  have h := (pickFirst_good 1550 (6 * 256) _ g hg).2 k
  rw [Ahead.vrOf, brOf_eq hz] at h
  exact of_decide_eq_true h

/-- The kept sum `y₀ - m`, with `y₀ = ⌊ξ/8⌋ - 523776`. -/
theorem short_eq (hz : NonZero z) (hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f) :
    (fun i => tvVal z f g (.inr (.inr i))) =
      (fun i => ((((Ahead.xiOf ρ0 (drawOf z) f i).val / 8 : ℕ) : Fq) - 523776)) -
        modq (Ahead.mOf ρ0 Gyre.Circuit.ω (drawOf z)) := by
  funext i
  rw [Pi.sub_apply, modq, mOf_eq hz, Ahead.xiOf, bxOf_eq hz, ZMod.val_cast_of_lt (xi_passes hz hf i), div8_cast]
  simp only [tvVal, bv_bb]

/-- The circuit's `D` is the lane's. -/
theorem tvD_eq (A : Mat) (hz : NonZero z) (hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f) :
    tvD z f g A = Ahead.dOf ρ0 Gyre.Circuit.ω A (drawOf z) f g := by
  funext k
  rw [tvD, short_eq hz hf, Gyre.Circuit.matAct_eq, app_sub, Ahead.dOf, Pi.sub_apply, Pi.sub_apply, scaled, rOf_eq (f := f) hz,
    uOf_val hz, ← m'Of_eq hz]
  simp only [Common.image, Pi.add_apply, modq, Pi.neg_apply]
  push_cast
  ring

/-- The circuit's opened character tests are the lane's. -/
theorem tvTest_eq (A : Mat) (hz : NonZero z) (hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f)
    (k : NK) (j : Fin 3) : tvTest z f g A j k = Ahead.testsOf ρ0 Gyre.Circuit.ω A formsOf (drawOf z) f g k j := by
  have eb : Ahead.bitOf ρ0 (drawOf z) (.test k j) =
      decide (fresh z (.bit (.test k j)) = root (fresh z (.bit (.test k j)) ^ 2)) := by
    rw [bitOf_eq hz, bb, sq]
  have er : ρ0.sq (Ahead.pwOf (drawOf z)) (.test k j) = root (fresh z (.bit (.test k j)) ^ 2) := by
    show root ((toUnit (fresh z (.bit (.test k j))) : Fq) ^ 2) = _
    rw [toUnit_val (hz _)]
  have et : ((drawOf z).2.2.2.2 k j : Fq) = fresh z (.test (k, j)) := toUnit_val (hz _)
  rw [Ahead.testsOf, eb, er, et, brOf_eq hz, ubOf_eq hz, ← tvD_eq A hz hf, tvTest, tvTestA, char_form (hz _), tvForm]
  simp only [decide_eq_true_eq]
  rfl
end Hidden

/-! ## The lane's openings and values -/

section Lane
variable {z : ℕ → Fq} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}

/-- The low four bits of `R` make `R mod 16`. -/
theorem low4_eq (k : NK) : ((List.finRange 4).map fun i => 2 ^ i.val * bv z (.r (g k) ⟨i.val, by omega⟩)).sum =
    ((value (rBits z g k) % 16 : ℕ) : Fq) := by
  obtain ⟨e1, e2⟩ := mod16_bits (rBits z g k)
  have e : value (rBits z g k) % 16 = bitNat (rBits z g k) 0 + 2 * bitNat (rBits z g k) 1 + 4 * bitNat (rBits z g k) 2 +
      8 * bitNat (rBits z g k) 3 := by omega
  rw [e, ← Fin.sum_univ_def, Fin.sum_univ_four]
  simp only [bv_r_nat, show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl,
    show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  push_cast
  ring

/-- No character test of the lane opens zero. -/
theorem tvTest_ne (A : Mat) (hz : NonZero z) (j : Fin 3) (k : NK) : tvTest z f g A j k ≠ 0 :=
  char_ne (hz (.bit (.test k j))) (hz (.test (k, j))) (formsOf_ne _ _ _ j)

theorem bodyOf_eq (A : Mat) (hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f)
    (hg : pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf z)) = some g) :
    bodyOf A z = Ahead.outSome ρ0 Gyre.Circuit.ω A formsOf (drawOf z) f g :=
  Ahead.body_of A formsOf _ _ hf hg

/-- The lane of Ahead opens what the circuit shows on the lane: the squares, the cubes, the range products, `D` and the
character tests. -/
theorem opened_eq (A : Mat) (hz : NonZero z) (hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f)
    (hg : pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf z)) = some g) :
    (bodyOf A z).1 = ⟨(fun p => fresh z (.bit p) ^ 2, fun p => fresh z (.trit p) ^ 3), fun i => ideal4 z (.inl i),
      fun k => ideal4 z (.inr k), tvD z f g A, fun k j => tvTest z f g A j k⟩ := by
  rw [bodyOf_eq A hf hg]
  refine Ahead.opened_congr (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) (funext fun i => ?_) (funext fun k => ?_)
    (tvD_eq A hz hf).symm (funext fun k => funext fun j => (tvTest_eq A hz hf k j).symm)
  · show (toUnit (fresh z (.bit p)) : Fq) ^ 2 = _
    rw [toUnit_val (hz _)]
  · show (toUnit (fresh z (.trit p)) : Fq) ^ 3 = _
    rw [toUnit_val (hz _)]
  · show Ahead.rangeProduct (Ahead.bxOf ρ0 (drawOf z) i) (toUnit (fresh z (.cand (.inl i))) : Fq) = _
    rw [toUnit_val (hz _), bxOf_eq hz, ideal4_eq hz]
    rfl
  · show Ahead.rangeProduct (Ahead.brOf ρ0 (drawOf z) k) (toUnit (fresh z (.cand (.inr k))) : Fq) = _
    rw [toUnit_val (hz _), brOf_eq hz, ideal4_eq hz]
    rfl

/-- The lane of Ahead is not void once its candidates suffice. -/
theorem live_eq (A : Mat) (_hz : NonZero z) (hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f)
    (hg : pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf z)) = some g) : (bodyOf A z).2.2 = true := by
  rw [bodyOf_eq A hf hg]
  rfl

/-- The hidden values of the lane's draw. -/
theorem hid_hIdx (f : Fin (5 * 256) → Fin 1292) (z : ℕ → Fq) :
    Draw.hid (Ahead.hIdx ρ0 Gyre.Circuit.ω (drawOf z) f) =
      (Ahead.xiOf ρ0 (drawOf z) f, (Ahead.mOf ρ0 Gyre.Circuit.ω (drawOf z), -Ahead.m'Of ρ0 Gyre.Circuit.ω (drawOf z)),
        Ahead.uOf ρ0 (drawOf z)) :=
  (Ahead.hidden_eq ρ0 Gyre.Circuit.ω 0 formsOf (drawOf z) f fun _ => 0).symm

/-- The circuit's outputs on the lane are the values that the hand-off gives the lane's hidden values under its `D`. -/
theorem lane_eq (A : Mat) (hz : NonZero z) (hf : pickFirst 1292 (5 * 256) (Ahead.vxOf ρ0 (drawOf z)) = some f)
    (hg : pickFirst 1550 (6 * 256) (Ahead.vrOf ρ0 (drawOf z)) = some g) :
    Draw.lane A (tvD z f g A) (Ahead.hIdx ρ0 Gyre.Circuit.ω (drawOf z) f) =
      ⟨fun i => tvVal z f g (.inl i), fun k => tvD z f g A k + tvVal z f g (.inr (.inl k)), tvE z f g A, tvM z⟩ := by
  have hx (k : NK) : scaled A (Ahead.xiOf ρ0 (drawOf z) f)
      (Common.image A (Ahead.mOf ρ0 Gyre.Circuit.ω (drawOf z), -Ahead.m'Of ρ0 Gyre.Circuit.ω (drawOf z)))
      (Ahead.uOf ρ0 (drawOf z)) k = tvD z f g A k + tvVal z f g (.inr (.inl k)) := by
    rw [tvD_eq A hz hf, Ahead.dOf, Pi.sub_apply, rOf_eq (f := f) hz, sub_add_cancel]
  rw [Draw.lane, hid_hIdx]
  refine Lane.mk.injEq .. ▸ ⟨funext fun i => xiOf_eq hz i, funext hx, funext fun k => ?_, funext fun i => mOf_eq hz i⟩
  rw [← digits_coeff (tvD z f g A) _ _ k (rBits z g k) (r_passes hz hg k) (uBits z k) (by rw [hx, value_rBits (f := f)])
    (uOf_eq hz k), tvE, low4_eq, value_uBits]
  rfl
end Lane
end GyreHelped.Engine.Circuit
