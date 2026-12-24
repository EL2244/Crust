import Block.Signer.Proof.Ties
import Moulin.Proof.Lines.Chain.SetCell
import MoulinMajority.Lines.Proof.Profiles.Any
import Moulin.Proof.Lines.Chain.DitherPoints
import Common.Tools.RingRot
/-! # The points of an opening, good matrices, the plain pick and the offsets -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Finset Function
open Moulin.Proof.Lines.Chain.Cell (even odd pairs pairs_injective pre pairAt window mem_pre card_pairs card_window mem_window pairs_unpack
  chance_share ofReal_half_pow)
open Shared.Gauss.Numbers (chance)
open scoped ENNReal
set_option linter.unusedSectionVars false
attribute [local irreducible] pre ranked Moulin.ranked
@[reducible] def noRule (D : KeySet) : Setting := ⟨D, ⟨fun _ _ _ => 0, fun _ => 0, fun _ => 0⟩, ⟨0, 0, fun _ => 0⟩⟩

theorem chance_sized {Ω ι β κ : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] (pr : Ω → ι → β)
    (inj : Injective pr) (E : Ω → Prop) (T : κ → ι → Finset β) (m : ι → ℕ) (k : ℕ) (hk : 0 < k) (hT : ∀ a i, #(T a i) ≤ m i)
    (hE : ∀ w, E w → ∃ a, ∀ i, pr w i ∈ T a i) (h : Fintype.card κ * (∏ i, m i) * k ≤ Fintype.card Ω) :
    chance (unif Ω) E ≤ (k : ℝ≥0∞)⁻¹ := by
  have sub : #{w | E w} ≤ #(univ.biUnion fun a => Fintype.piFinset (T a)) :=
    card_le_card_of_injOn pr (fun w hw => by
      obtain ⟨a, ha⟩ := hE w (mem_filter.1 (mem_coe.1 hw)).2
      exact mem_coe.2 (mem_biUnion.2 ⟨a, mem_univ _, Fintype.mem_piFinset.2 ha⟩)) inj.injOn
  have c : #{w | E w} ≤ Fintype.card κ * ∏ i, m i :=
    sub.trans ((card_biUnion_le_card_mul _ _ (∏ i, m i) fun a _ => by
      rw [Fintype.card_piFinset]; exact prod_le_prod' fun i _ => hT a i).trans (by rw [card_univ]))
  have := noRule .four
  rw [chance_share]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hk.ne')) (.inl (by simp))]
  exact_mod_cast (Nat.mul_le_mul_right _ c).trans h

def padded (r : Fin 256 → Fq) : Vec 6 Fq := fun i => if h : i.val < 256 then r ⟨i, h⟩ else 0
def head (w : Vec 6 Fq) (i : Fin 256) : Fq := w (i.castLE (by decide))
theorem padded_head (w : Vec 6 Fq) {i : Fin (6 * 256)} (h : i.val < 256) : padded (head w) i = w i := dif_pos h
theorem rowZero_head (w : Vec 6 Fq) (rest pub) : rowZero (rounded (padded (head w)) rest pub) = rowZero (rounded w rest pub) := by
  funext i
  have l := i.2
  simp only [rowZero, rounded, Pi.add_apply, unpack, pack, phase, Fin.val_castLE]
  rw [padded_head w (show 2 * (i.val / 2) < 256 by omega), padded_head w (show 2 * (i.val / 2) + 1 < 256 by omega)]
def sizes (i : Fin 768) : ℕ := if i.val < 128 then 1 else 1024 * 1024 * (2 * (512 * 512))
theorem prod_sizes : ∏ i, sizes i = (1024 * 1024 * (2 * (512 * 512))) ^ 640 := by
  have : #{i : Fin 768 | ¬ i.val < 128} = 640 := by decide +kernel
  simp only [sizes]; rw [prod_ite, prod_const_one, one_mul, prod_const, this]
theorem count : 8192 * 8380417 ^ 256 * (1024 * 1024 * (2 * (512 * 512))) ^ 640 * 2 ^ 4465 ≤ 8380417 ^ (6 * 256) := by decide +kernel
theorem card_vec (n : ℕ) : Fintype.card (Fin n → Fq) = 8380417 ^ n := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem count' : Fintype.card (Fin 8192 × (Fin 256 → Fq)) * (∏ i, sizes i) * 2 ^ 4465 ≤ Fintype.card (Vec 6 Fq) := by
  have a := card_vec 256; have b := card_vec (6 * 256); have c := count
  rw [Fintype.card_prod, Fintype.card_fin, prod_sizes]
  generalize 8380417 ^ 256 = x at *; generalize 8380417 ^ (6 * 256) = y at *
  rw [a, b]; exact c
/-- A move that reads row 0 alone. -/
theorem cells_of (sh : (Fin 256 → ZMod (2 ^ 14)) → Fin 8192 → Digits) (rest pub) (b : Vec 6 (ZMod 16)) :
    chance (unif (Vec 6 Fq)) (fun w => ∃ k, bucket (rounded w rest pub + sh (rowZero (rounded w rest pub)) k) = b) ≤
      ((2 ^ 4465 : ℕ) : ℝ≥0∞)⁻¹ := by
  have := noRule .four
  let c (a : Fin 8192 × (Fin 256 → Fq)) : Digits := pub + sh (rowZero (rounded (padded a.2) rest pub)) a.1
  let T (a : Fin 8192 × (Fin 256 → Fq)) (i : Fin 768) : Finset (Fq × Fq) := if i.val < 128 then {pairs (padded a.2) i} else
    pre (pairAt (rest i)) (window (c a (even i)) (b (even i)) ×ˢ window (c a (odd i)) (b (odd i)))
  refine chance_sized pairs pairs_injective _ T sizes _ (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)) (fun a i => ?_)
    (fun w ⟨k, hk⟩ => ⟨(k, head w), fun i => ?_⟩) count'
  · simp only [T, sizes]; split_ifs
    · exact (card_singleton _).le
    · exact (card_pairs ..).trans (Nat.mul_le_mul_right _ ((card_product ..).trans_le (Nat.mul_le_mul (card_window ..) (card_window ..))))
  · simp only [T]; split_ifs with h
    · rw [mem_singleton, pairs, pairs, padded_head w (by simp only [even]; omega), padded_head w (by simp only [odd]; omega)]
    · have one (j) : unpack (pack (phase w) + rest) j ∈ window (c (k, head w) j) (b j) :=
        mem_window (by rw [← hk]; simp only [c, rowZero_head]; simp only [bucket, rounded, Pi.add_apply, add_assoc])
      rw [mem_pre, ← pairs_unpack w rest i, mem_product]
      exact ⟨one (even i), one (odd i)⟩
theorem one_string (mu y : Bytes) : ∃ b, ∀ b', mu ++ w1Encode b' = y → b' = b := by
  by_cases h : ∃ b, mu ++ w1Encode b = y
  · obtain ⟨b, rfl⟩ := h
    exact ⟨b, fun b' e => w1Encode_injective (List.append_cancel_left e)⟩
  · exact ⟨0, fun b' e => (h ⟨b', e⟩).elim⟩
theorem ranked_plain (A w) : ranked (offsetBy A w) = Moulin.ranked A w := by unfold ranked Moulin.ranked; rfl
theorem point_plain (A w mu) : point (offsetBy A w) mu = hashPoint A mu w := by funext j; rw [point, ranked_plain]; rfl
theorem half_pow (n : ℕ) : (((2 ^ n : ℕ) : ℝ≥0∞))⁻¹ = 1 / 2 ^ n := by rw [one_div]; push_cast; rfl
theorem points : Points := fun D R file A mu rest pub y => by
  by_cases h : D = .four
  · obtain ⟨b, hb⟩ := one_string mu y
    rw [if_pos h, ← half_pow]
    refine le_trans (MeasureTheory.measure_mono (μ := (unif _).toOuterMeasure) fun w ⟨j, hj⟩ => ?_) (cells_of (fun z k =>
      phase (scale (R.centre file A z) (column A 0)) + phase (rot (k.val : ZMod 512) (scale (R.v₀ file) (column A 0))) +
        phase (rot (k.val / 512 : ℕ) (scale (R.v₁ file) (column A 0) + column A 1))) rest pub b)
    refine ⟨ranked (moved D R file A (rounded w rest pub)) j, Eq.trans ?_ (hb _ hj)⟩
    generalize ranked (moved D R file A (rounded w rest pub)) j = k
    simp only [moved, if_pos h, Rule.moved, add_assoc]
  · let := noRule D
    have := Moulin.Proof.Lines.Chain.Cell.cells Moulin.Proof.Lines.Class.c32.row A mu rest pub y
    rw [Moulin.Proof.Lines.Chain.eCell, ofReal_half_pow, half_pow] at this
    simp only [moved, if_neg h, point_plain, @MoulinTracked.Signer.point_eq MoulinTracked.Signer.lines18 (widths D)]
    exact this
theorem cells [S : Setting] : Chain.Cells := fun f A mu aw sh y => by
  refine (points S.D S.R (fileOf f) A mu aw sh y).trans ?_
  rw [Chain.ePoint, ofReal_half_pow, half_pow, one_div, one_div]
  exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by split_ifs <;> decide))

theorem ranked_injective (p : Fin 8192 → Digits) : Injective (ranked p) := by
  have := noRule .four
  unfold ranked
  exact Moulin.Proof.Lines.Chain.Dither.sorted_injective (List.nodup_finRange 8192)
    ((by decide : 16 ≤ 8192).trans_eq List.length_finRange.symm) _ 0
theorem good_of [S : Setting] {A : Mat} (h : Moulin.Proof.Lines.Chain.Good .c32 A) : Chain.Good A := by
  refine ⟨h.1, fun f wt n => ?_⟩
  by_cases e : S.D = .four
  · exact by_contra fun c => n ⟨e, c⟩
  · intro j j' x
    refine ranked_injective (moved S.D S.R (fileOf f) A wt) (by_contra fun c => h.2 wt _ _ c ?_)
    simp only [Chain.Steer.high] at x
    generalize ranked (moved S.D S.R (fileOf f) A wt) j = k at *
    generalize ranked (moved S.D S.R (fileOf f) A wt) j' = k' at *
    rw [moved, if_neg e] at x
    exact x
theorem matrices [S : Setting] : Chain.Matrices := by
  have := Moulin.Proof.Lines.Met.matrices_any (f := S.D.floors) (by unfold KeySet.floors; split_ifs <;> simp) fun _ => rfl
  exact (Moulin.Proof.Lines.Test.chance_mono _ fun A h => ⟨.c32, fun g => h (good_of g)⟩).trans this

theorem phase_zero : phase 0 = 0 := funext fun _ => by
  show (((2 ^ 15 * (0 : Fq).val + q) / (2 * q) : ℕ) : ZMod (2 ^ 14)) = 0
  rw [ZMod.val_zero]; norm_num [q]
theorem plain : Plain := by
  refine ⟨fun file A w => funext fun k => ?_, fun D R file A w mu h => ?_, fun _ => rfl⟩
  · have z : scale (0 : Poly) (column A 0) = 0 := zero_scale _
    have o : scale (Pi.single 0 1 : Poly) (column A 0) = column A 0 := one_scale _
    simp only [Rule.moved, offsetBy, z, o, phase_zero, add_zero, zero_add]
  · rw [pick, if_neg fun r : Repeats D _ => h r.1, moved, if_neg h, point_plain, ranked_plain]; rfl
theorem app_unit (A : Mat) (j : Fin 5) : A.app (Pi.single (finProdFinEquiv (j, 0)) 1) = column A j := by
  funext c
  simp only [Mat.app, ringMul, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one,
    mul_zero, ite_and, column]
  simp
theorem offsets : Offsets := fun R file A w k => by
  simp only [Rule.moved, Rule.parts, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, app_add, app_rot, app_scale, app_unit, add_assoc]
end BlockSigner
