import NistP.Field.Ifma
import NistP.Field.Tables521
import NistP.Field.Reduce384Limbs

/-!
# Sizes of operands and columns on 52-bit multiply-add instructions

Three tables: when the multiplier can join the high halves of a product of eleven limbs, the product
with two Toeplitz cuts on biased limbs, and the one-step fold of P-384 for the widest factors.
-/
namespace NistP.Limbs
open Finset

set_option exponentiation.threshold 1100

/-! ## Joining the high halves by a multiply-add -/

/-- STATUS: Eleven limbs of at most `2^w + 2^13` in both factors: every sum of high halves is below `2^w`,
so one low multiply-add by `2^(52 - w)` joins it to the next column. -/
theorem join_eleven {a b : ℕ → ℕ} (ha : ∀ i < 11, a i ≤ 2 ^ mixWidth 521 11 i + 2 ^ 13)
    (hb : ∀ i < 11, b i ≤ 2 ^ mixWidth 521 11 i + 2 ^ 13) {k : ℕ} (hk : k < 11) :
    ifmaHi 521 11 a b k < 2 ^ mixWidth 521 11 k ∧
    (lo52 (ifmaHi 521 11 a b k).toNat (2 ^ (52 - mixWidth 521 11 k)) : ℤ)
      = ifmaHi 521 11 a b k * 2 ^ (52 - mixWidth 521 11 k) := by
  let T : ℕ → ℤ := fun i => 2 ^ mixWidth 521 11 i + 2 ^ 13
  have hT : ∀ i < 11, 2 * T i < 2 ^ 52 ∧ mixMul 521 11 T T i < 2 ^ mixWidth 521 11 i * 2 ^ 52 ∧
      0 < mixWidth 521 11 i ∧ mixWidth 521 11 i ≤ 52 := by decide +kernel
  have mag : ∀ {x : ℕ → ℕ}, (∀ i < 11, x i ≤ 2 ^ mixWidth 521 11 i + 2 ^ 13) → Mag 11 T 1 (up x) :=
    fun hx i hi => ⟨by simp [up], by have := hx i hi; simp only [up, T]; zify at this; simpa using this⟩
  have small : ∀ {x : ℕ → ℕ}, Mag 11 T 1 (up x) → ∀ i < 11, 2 * x i < 2 ^ 52 := fun hx i hi => by
    have h1 := (hx i hi).2; have h2 := (hT i hi).1
    simp only [up] at h1; zify; simp at h1; linarith
  have h1 := ifmaLo_add_ifmaHi (N := 521) (b := b) (small (mag ha))
    (fun i hi => by have := small (mag hb) i hi; omega) k
  have h2 := (ifmaLo_range (N := 521) (L := 11) a b k).1
  have h3 := ((mag ha).mul (N := 521) (mag hb) k).2
  have h4 := hT k hk
  have h0 : 0 ≤ ifmaHi 521 11 a b k := sumTo_nonneg fun _ _ => by positivity
  have h5 : ifmaHi 521 11 a b k < 2 ^ mixWidth 521 11 k := by
    refine lt_of_mul_lt_mul_right (a := 2 ^ 52) ?_ (by positivity)
    simp at h3; linarith
  refine ⟨h5, ?_⟩
  rw [join_by_lo52 (by omega)]
  · push_cast; rw [Int.toNat_of_nonneg h0]
  · rw [Nat.sub_sub_self h4.2.2.2]; zify; rwa [Int.toNat_of_nonneg h0]

/-- A factor of two units is too large. -/
example : 2 ^ mixWidth 521 11 0
    ≤ ifmaHi 521 11 (fun i => 2 * 2 ^ mixWidth 521 11 i) (fun i => 2 ^ mixWidth 521 11 i) 0 := by
  decide +kernel

/-! ## Two Toeplitz cuts on biased limbs -/

/-- A word that is to be multiplied. -/
structure Factor where
  val : ℤ

/-- A pair of accumulators, for low and for high halves. -/
structure Halves where
  lo : ℤ
  hi : ℤ

instance : Add Factor := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Sub Factor := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : HMul ℤ Factor Factor := ⟨fun c x => ⟨c * x.val⟩⟩
instance : Add Halves := ⟨fun s t => ⟨s.lo + t.lo, s.hi + t.hi⟩⟩
instance : Sub Halves := ⟨fun s t => ⟨s.lo - t.lo, s.hi - t.hi⟩⟩
instance : OfNat Halves 0 := ⟨⟨0, 0⟩⟩
/-- The two instructions, which read the low 52 bits of each word. -/
instance : HMul Factor Factor Halves := ⟨fun x y =>
  ⟨lo52 (x.val % 2 ^ 52).toNat (y.val % 2 ^ 52).toNat, hi52 (x.val % 2 ^ 52).toNat (y.val % 2 ^ 52).toNat⟩⟩

/-- The bias of limb `i`: `raise11'` units, taken off in the limb above. -/
def bias11 (i : ℕ) : ℤ := raise11' i * 2 ^ mixWidth 521 11 i - raise11' (if i = 0 then 10 else i - 1)

/-- The limbs less their biases lie within the bounds of `raise11'_spec`. Limb `8 f mod 11` is the coefficient of `t^f`. -/
def Biased (y : ℕ → ℤ) : Prop :=
  ∀ f < 11, (if f < 9 then 2 ^ 13 else 2) ≤ y (8 * f % 11) - bias11 (8 * f % 11) ∧
    y (8 * f % 11) - bias11 (8 * f % 11) ≤ 2 ^ mixWidth 521 11 (8 * f % 11) + if f < 9 then 2 ^ 15 else 2 ^ 12

/-- What the start of column `i` adds to its carry: `2^11` for `t^2` and `t^3`, else `2^14`. -/
def lift11 (i : ℕ) : ℤ := if i = 5 ∨ i = 2 then 2 ^ 11 else 2 ^ 14

/-- Column `i`: a constant, the low halves, and the high halves of the limb below. -/
def cutsCol (a b : ℕ → ℤ) (i : ℕ) : ℤ :=
  let h : ℕ → Halves := fun i =>
    twoCuts ⟨0⟩ (fun f => (⟨a (8 * f % 11)⟩ : Factor)) (fun f => ⟨b (8 * f % 11)⟩) (7 * i % 11)
  let j := if i = 0 then 10 else i - 1
  (lift11 i - raise11' i) * 2 ^ mixWidth 521 11 i - lift11 j
    + ((h i).lo + (h j).hi * 2 ^ (52 - mixWidth 521 11 j))

/-- One parallel carry; the mask sets the bias. -/
def cutsMul (a b : ℕ → ℤ) (i : ℕ) : ℤ :=
  parCarry 1 11 (mixWidth 521 11) (cutsCol a b) i + raise11' i * 2 ^ mixWidth 521 11 i

namespace Halves
def val (s : Halves) : ℤ := s.lo + s.hi * 2 ^ 52
theorem val_add (s t : Halves) : (s + t).val = s.val + t.val := by
  show s.lo + t.lo + (s.hi + t.hi) * 2 ^ 52 = _; unfold val; ring
theorem val_sub (s t : Halves) : (s - t).val = s.val - t.val := by
  show s.lo - t.lo + (s.hi - t.hi) * 2 ^ 52 = _; unfold val; ring

def Fit (x y : Factor) : Prop := y.val = 0 ∨ (0 ≤ x.val ∧ x.val < 2 ^ 52) ∧ 0 ≤ y.val ∧ y.val < 2 ^ 52

theorem val_mul {x y : Factor} (h : Fit x y) : (x * y : Halves).val = x.val * y.val := by
  have hx := Int.emod_nonneg x.val (show (2 : ℤ) ^ 52 ≠ 0 by norm_num)
  have hx' := Int.emod_lt_of_pos x.val (show (0 : ℤ) < 2 ^ 52 by norm_num)
  have hy := Int.emod_nonneg y.val (show (2 : ℤ) ^ 52 ≠ 0 by norm_num)
  have hy' := Int.emod_lt_of_pos y.val (show (0 : ℤ) < 2 ^ 52 by norm_num)
  have := lo52_add_hi52 (a := (x.val % 2 ^ 52).toNat) (b := (y.val % 2 ^ 52).toNat) (by omega) (by omega)
  zify at this
  rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy] at this
  have e : (x * y : Halves).val = x.val % 2 ^ 52 * (y.val % 2 ^ 52) := by
    rw [← this]; show (_ : ℤ) + _ * 2 ^ 52 = _; rw [mul_comm]; rfl
  rw [e]
  rcases h with h | ⟨⟨h1, h2⟩, h3, h4⟩
  · simp [h]
  · rw [Int.emod_eq_of_lt h1 h2, Int.emod_eq_of_lt h3 h4]

theorem val_toep {T : ℤ → Factor} {x : ℕ → Factor} {r : ℤ} (h : ∀ j < 3, Fit (T (r - (j : ℕ))) (x j)) :
    (toep T 3 x r : Halves).val = toep (fun d => (T d).val) 3 (fun j => (x j).val) r := by
  simp only [toep, sumTo, val_add, val_mul (h 0 (by norm_num)), val_mul (h 1 (by norm_num)),
    val_mul (h 2 (by norm_num))]
  rfl

theorem lo_toep (T : ℤ → Factor) (x : ℕ → Factor) (r : ℤ) :
    0 ≤ (toep T 3 x r : Halves).lo ∧ (toep T 3 x r : Halves).lo ≤ 3 * 2 ^ 52 := by
  have h : ∀ x y : Factor, 0 ≤ (x * y : Halves).lo ∧ (x * y : Halves).lo < 2 ^ 52 := fun x y => by
    have := lo52_lt (x.val % 2 ^ 52).toNat (y.val % 2 ^ 52).toNat
    show (0 : ℤ) ≤ (lo52 _ _ : ℕ) ∧ ((lo52 _ _ : ℕ) : ℤ) < _
    omega
  have h0 := h (T (r - (0 : ℕ))) (x 0); have h1 := h (T (r - (1 : ℕ))) (x 1)
  have h2 := h (T (r - (2 : ℕ))) (x 2)
  have e : (toep T 3 x r : Halves).lo = 0 + (T (r - (0 : ℕ)) * x 0 : Halves).lo
      + (T (r - (1 : ℕ)) * x 1 : Halves).lo + (T (r - (2 : ℕ)) * x 2 : Halves).lo := rfl
  omega

theorem lo_toep2 (T : ℤ → Factor) (x : ℕ → Factor) (I : ℕ) (r : ℤ) :
    |(toep2' T 3 x I r : Halves).lo| ≤ 6 * 2 ^ 52 := by
  have h1 := lo_toep T (fun j => x j - x (3 + j)) r
  have h2 := lo_toep (fun d => T (d - (3 : ℕ)) + T d) (fun j => x (3 + j)) r
  have h3 := lo_toep (fun d => T d + T (d + (3 : ℕ))) x r
  rw [abs_le]
  cases I
  · show _ ≤ Halves.lo _ + Halves.lo _ ∧ Halves.lo _ + Halves.lo _ ≤ _; omega
  · show _ ≤ Halves.lo _ - Halves.lo _ ∧ Halves.lo _ - Halves.lo _ ≤ _; omega

theorem lo_twoCuts (z : Factor) (a b : ℕ → Factor) (k : ℕ) :
    |(twoCuts z a b k : Halves).lo| ≤ 12 * 2 ^ 52 := by
  unfold twoCuts toep2By'
  generalize wrapDiag 2 11 b = T
  generalize padTo 11 z a = x
  have h1 := abs_le.1 (lo_toep2 T (fun j => x j - x (6 + j)) (k % 6 / 3) (k % 3 : ℕ))
  have h2 := abs_le.1 (lo_toep2 (fun d => T (d - (6 : ℕ)) + T d) (fun j => x (6 + j)) (k % 6 / 3) (k % 3 : ℕ))
  have h3 := abs_le.1 (lo_toep2 (fun d => T d + T (d + (6 : ℕ))) x (k % 6 / 3) (k % 3 : ℕ))
  rw [abs_le]
  cases k / 6
  · show _ ≤ Halves.lo _ + Halves.lo _ ∧ Halves.lo _ + Halves.lo _ ≤ _; beta_reduce; omega
  · show _ ≤ Halves.lo _ - Halves.lo _ ∧ Halves.lo _ - Halves.lo _ ≤ _; beta_reduce; omega

theorem val_toep2 {T : ℤ → Factor} {x : ℕ → Factor} {I : ℕ} (hI : I < 2) {r : ℤ}
    (h : ∀ j < 3, Fit (T (r - (j : ℕ))) (x j - x (3 + j)) ∧
      if I = 0 then Fit (T (r - (j : ℕ) - (3 : ℕ)) + T (r - (j : ℕ))) (x (3 + j))
      else Fit (T (r - (j : ℕ)) + T (r - (j : ℕ) + (3 : ℕ))) (x j)) :
    (toep2' T 3 x I r : Halves).val = toep2' (fun d => (T d).val) 3 (fun j => (x j).val) I r := by
  interval_cases I
  · simp only [toep2', val_add]
    rw [val_toep fun j hj => (h j hj).1, val_toep fun j hj => by simpa using (h j hj).2]; rfl
  · simp only [toep2', val_sub]
    rw [val_toep fun j hj => (h j hj).1, val_toep fun j hj => by simpa using (h j hj).2]; rfl
end Halves

theorem Factor.val_add (x y : Factor) : (x + y).val = x.val + y.val := rfl
theorem Factor.val_sub (x y : Factor) : (x - y).val = x.val - y.val := rfl
theorem Factor.val_wrapDiag (b : ℕ → ℤ) (d : ℤ) :
    (wrapDiag 2 11 (fun f => (⟨b f⟩ : Factor)) d).val = wrapDiag 2 11 b d := by
  unfold wrapDiag; split_ifs <;> rfl
theorem Factor.val_padTo (a : ℕ → ℤ) (j : ℕ) :
    (padTo 11 ⟨0⟩ (fun f => (⟨a f⟩ : Factor)) j).val = padTo 11 0 a j := by
  unfold padTo; split_ifs <;> rfl

/-- In ring order: if the vector's limbs fall like stairs and the matrix's sums fit, the halves make up the columns. -/
theorem val_twoCuts {a b : ℕ → ℤ} (ha : ∀ f < 11, 0 ≤ a f ∧ a f < 2 ^ 52)
    (h6 : ∀ f < 5, a (f + 6) ≤ a f) (h3 : ∀ f < 3, a (f + 3) ≤ a f)
    (h9 : ∀ f < 2, a (f + 9) ≤ a (f + 6) ∧ a (f + 3) - a (f + 9) ≤ a f - a (f + 6)) (h5 : a 5 ≤ a 2 - a 8)
    (hb : ∀ f < 11, 0 ≤ b f)
    (hs : ∀ d : ℤ, -1 ≤ d → d ≤ 10 →
      wrapDiag 2 11 b d + wrapDiag 2 11 b (d - 3) + wrapDiag 2 11 b (d - 6) + wrapDiag 2 11 b (d - 9) < 2 ^ 52)
    {k : ℕ} (hk : k < 11) :
    (twoCuts ⟨0⟩ (fun f => (⟨a f⟩ : Factor)) (fun f => ⟨b f⟩) k : Halves).val = wrapMul 2 11 a b k := by
  rw [← (cuts_eleven a b hk).2]
  have a0 := ha 0 (by norm_num); have a1 := ha 1 (by norm_num); have a2 := ha 2 (by norm_num)
  have a3 := ha 3 (by norm_num); have a4 := ha 4 (by norm_num); have a5 := ha 5 (by norm_num)
  have a6 := ha 6 (by norm_num); have a7 := ha 7 (by norm_num); have a8 := ha 8 (by norm_num)
  have a9 := ha 9 (by norm_num); have a10 := ha 10 (by norm_num)
  have b0 := hb 0 (by norm_num); have b1 := hb 1 (by norm_num); have b2 := hb 2 (by norm_num)
  have b3 := hb 3 (by norm_num); have b4 := hb 4 (by norm_num); have b5 := hb 5 (by norm_num)
  have b6 := hb 6 (by norm_num); have b7 := hb 7 (by norm_num); have b8 := hb 8 (by norm_num)
  have b9 := hb 9 (by norm_num); have b10 := hb 10 (by norm_num)
  have c0 := h6 0 (by norm_num); have c1 := h6 1 (by norm_num); have c2 := h6 2 (by norm_num)
  have c3 := h6 3 (by norm_num); have c4 := h6 4 (by norm_num)
  have d0 := h3 0 (by norm_num); have d1 := h3 1 (by norm_num); have d2 := h3 2 (by norm_num)
  have e0 := h9 0 (by norm_num); have e1 := h9 1 (by norm_num)
  have s0 := hs (-1) (by norm_num) (by norm_num); have s1 := hs 0 (by norm_num) (by norm_num)
  have s2 := hs 1 (by norm_num) (by norm_num); have s3 := hs 2 (by norm_num) (by norm_num)
  have s4 := hs 3 (by norm_num) (by norm_num); have s5 := hs 4 (by norm_num) (by norm_num)
  have s6 := hs 5 (by norm_num) (by norm_num); have s7 := hs 6 (by norm_num) (by norm_num)
  have s8 := hs 7 (by norm_num) (by norm_num); have s9 := hs 8 (by norm_num) (by norm_num)
  have s10 := hs 9 (by norm_num) (by norm_num); have s11 := hs 10 (by norm_num) (by norm_num)
  clear ha hb h6 h3 h9 hs
  simp [wrapDiag] at *
  have hI : k % 6 / 3 < 2 := by omega
  rcases (show k / 6 = 0 ∨ k / 6 = 1 by omega) with h | h <;>
    simp only [twoCuts, toep2By', h, Halves.val_add, Halves.val_sub] <;>
    rw [Halves.val_toep2 hI, Halves.val_toep2 hI]
  any_goals simp only [Factor.val_add, Factor.val_sub, Factor.val_wrapDiag, Factor.val_padTo]
  all_goals
    intro j hj
    simp only [Halves.Fit, Factor.val_add, Factor.val_sub, Factor.val_wrapDiag, Factor.val_padTo]
    interval_cases k <;> interval_cases j <;> simp [wrapDiag, padTo] at h ⊢ <;> omega

/-- STATUS: The closed table for two Toeplitz cuts of eleven limbs (75 products) on 52-bit multipliers: if the
vector's limbs are biased, and those of the matrix are biased or at most `3 · 2^w + 2^17`, the columns lie in
`[0, 2^64)`, and one carry gives biased limbs with the value of the product modulo `2^521 - 1`. -/
theorem twoCuts_table {a b : ℕ → ℤ} (ha : Biased a)
    (hb : Biased b ∨ ∀ i < 11, 0 ≤ b i ∧ b i ≤ 3 * 2 ^ mixWidth 521 11 i + 2 ^ 17) :
    (∀ i < 11, 0 ≤ cutsCol a b i ∧ cutsCol a b i < 2 ^ 64) ∧ Biased (cutsMul a b) ∧
    mixVal 521 11 (cutsMul a b) ≡ mixVal 521 11 a * mixVal 521 11 b [ZMOD 2 ^ 521 - 1] := by
  have w : ∀ i < 11, mixWidth 521 11 i = if i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 8 then 48 else 47 := by decide
  let h : ℕ → Halves := fun i =>
    twoCuts ⟨0⟩ (fun f => (⟨a (8 * f % 11)⟩ : Factor)) (fun f => ⟨b (8 * f % 11)⟩) (7 * i % 11)
  let U : ℕ → ℤ := fun i => 6 * 2 ^ mixWidth 521 11 i
  have open' : ∀ {y : ℕ → ℤ}, Biased y → ∀ i < 11, bias11 i + (if i = 6 ∨ i = 3 then 2 else 2 ^ 13) ≤ y i ∧
      y i ≤ bias11 i + 2 ^ mixWidth 521 11 i + if i = 6 ∨ i = 3 then 2 ^ 12 else 2 ^ 15 := fun hy i hi => by
    have := hy (7 * i % 11) (by omega)
    interval_cases i <;> simp at this ⊢ <;> omega
  have K : ∀ i < 11, bias11 i = [2 ^ 50 - 1, 2 ^ 47 - 4, 2 ^ 48 - 1, -1, 2 ^ 47, 2 ^ 49 - 1, -2, 0,
      3 * 2 ^ 48, -3, 2 ^ 47].getD i 0 := by decide +kernel
  have ha' := open' ha
  have a0 := ha' 0 (by norm_num); have a1 := ha' 1 (by norm_num); have a2 := ha' 2 (by norm_num)
  have a3 := ha' 3 (by norm_num); have a4 := ha' 4 (by norm_num); have a5 := ha' 5 (by norm_num)
  have a6 := ha' 6 (by norm_num); have a7 := ha' 7 (by norm_num); have a8 := ha' 8 (by norm_num)
  have a9 := ha' 9 (by norm_num); have a10 := ha' 10 (by norm_num)
  simp [K, w] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  have hbU : (∀ i < 11, 0 ≤ b i ∧ b i ≤ U i) ∧ ∀ d : ℤ, -1 ≤ d → d ≤ 10 →
      let T := wrapDiag 2 11 fun f => b (8 * f % 11)
      T d + T (d - 3) + T (d - 6) + T (d - 9) < 2 ^ 52 := by
    rcases hb with hb | hb'
    on_goal 1 => have hb' := open' hb
    all_goals
      have b0 := hb' 0 (by norm_num); have b1 := hb' 1 (by norm_num); have b2 := hb' 2 (by norm_num)
      have b3 := hb' 3 (by norm_num); have b4 := hb' 4 (by norm_num); have b5 := hb' 5 (by norm_num)
      have b6 := hb' 6 (by norm_num); have b7 := hb' 7 (by norm_num); have b8 := hb' 8 (by norm_num)
      have b9 := hb' 9 (by norm_num); have b10 := hb' 10 (by norm_num)
      simp [K, w] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      refine ⟨fun i hi => ?_, fun d h1 h2 => ?_⟩
      · interval_cases i <;> simp [U, w] <;> omega
      · interval_cases d <;> simp [wrapDiag] <;> omega
  have haU : ∀ i < 11, 0 ≤ a i ∧ a i ≤ U i := fun i hi => by
    interval_cases i <;> simp [U, w] <;> omega
  have hv : ∀ i < 11, (h i).lo + (h i).hi * 2 ^ 52 = mixMul 521 11 a b i := fun i hi => by
    have idx := mix521_11_12.2.1
    rw [← wrapMul_eq_mixMul (by norm_num) (a' := fun f => a (8 * f % 11)) (b' := fun f => b (8 * f % 11))
      (fun i hi => by rw [idx i hi]; congr 1; omega) (fun i hi => by rw [idx i hi]; congr 1; omega) hi,
      idx i hi]
    refine val_twoCuts (fun f hf => ?_) (fun f hf => ?_) (fun f hf => ?_) (fun f hf => ?_) ?_
      (fun f hf => (hbU.1 _ (by omega)).1) hbU.2 (by omega)
    any_goals interval_cases f
    all_goals simp; omega
  have hU : ∀ i < 11, mixMul 521 11 U U i ≤ 2 ^ 105 := by decide +kernel
  have hh : ∀ i < 11, |(h i).lo| ≤ 12 * 2 ^ 52 ∧ -12 ≤ (h i).hi ∧ (h i).hi ≤ 2 ^ 53 + 12 := fun i hi => by
    have h1 := Halves.lo_twoCuts ⟨0⟩ (fun f => ⟨a (8 * f % 11)⟩) (fun f => ⟨b (8 * f % 11)⟩) (7 * i % 11)
    have h2 := mixMul_nonneg (N := 521) (fun i hi => (haU i hi).1) (fun i hi => (hbU.1 i hi).1) i
    have h3 := (le_abs_self _).trans (abs_mixMul_le (N := 521)
      (fun i hi => (abs_of_nonneg (haU i hi).1).trans_le (haU i hi).2)
      (fun i hi => (abs_of_nonneg (hbU.1 i hi).1).trans_le (hbU.1 i hi).2) i)
    have h4 := hv i hi
    have h5 := hU i hi
    refine ⟨h1, ?_⟩
    have h6 : |(h i).lo| ≤ 12 * 2 ^ 52 := h1
    rw [abs_le] at h6
    omega
  have hc : ∀ i < 11, (lift11 i - raise11' i) * 2 ^ mixWidth 521 11 i - 2 ^ 56 ≤ cutsCol a b i ∧
      cutsCol a b i ≤ (lift11 i - raise11' i) * 2 ^ mixWidth 521 11 i + 2 ^ 58 + 2 ^ 56 := fun i hi => by
    have h1 := abs_le.1 (hh i hi).1
    have h2 := (hh (if i = 0 then 10 else i - 1) (by split_ifs <;> omega)).2
    have e : cutsCol a b i = (lift11 i - raise11' i) * 2 ^ mixWidth 521 11 i
        - lift11 (if i = 0 then 10 else i - 1) + ((h i).lo + (h (if i = 0 then 10 else i - 1)).hi
          * 2 ^ (52 - mixWidth 521 11 (if i = 0 then 10 else i - 1))) := rfl
    rw [e]
    generalize (lift11 i - raise11' i) * 2 ^ mixWidth 521 11 i = s
    generalize (h i).lo = l at *
    interval_cases i <;> simp [lift11, w] at h2 ⊢ <;> omega
  refine ⟨fun i hi => ?_, fun f hf => ?_, ?_⟩
  · have := hc i hi
    interval_cases i <;> simp [lift11, raise11', w] at this <;> omega
  · have := parCarry_bound (w := mixWidth 521 11) (by norm_num) zero_le_one hc
      (show 8 * f % 11 < 11 by omega)
    unfold cutsMul
    generalize parCarry 1 11 (mixWidth 521 11) (cutsCol a b) (8 * f % 11) = x at *
    interval_cases f <;> simp [parCarryLo, parCarryHi, lift11, raise11', w, K] at this ⊢ <;> omega
  · let S : ℕ → ℤ := fun i => (lift11 i - raise11' i) * 2 ^ mixWidth 521 11 i
      - lift11 (if i = 0 then 10 else i - 1)
    have h0 : mixVal 521 11 S + mixVal 521 11 (fun i => raise11' i * 2 ^ mixWidth 521 11 i) ≡ 0
        [ZMOD 2 ^ 521 - 1] := by decide +kernel
    have h1 := (join_modEq (N := 521) (by norm_num) (by decide) hv).trans (mixVal_mixMul a b)
    have h2 := parCarry_modEq (mixLayout (N := 521) (L := 11) (by norm_num)) (by norm_num)
      (mix_wrap (by norm_num)) (cutsCol a b)
    have e1 : mixVal 521 11 (cutsMul a b)
        = mixVal 521 11 (parCarry 1 11 (mixWidth 521 11) (cutsCol a b))
          + mixVal 521 11 fun i => raise11' i * 2 ^ mixWidth 521 11 i := valAt_add ..
    have e2 : mixVal 521 11 (cutsCol a b) = mixVal 521 11 S + _ := valAt_add ..
    rw [e1]
    refine (h2.add_right _).trans ?_
    change mixVal 521 11 (cutsCol a b) + _ ≡ _ [ZMOD _]
    rw [e2, add_right_comm]
    have := h0.add h1
    rw [zero_add] at this
    exact this

example : Biased fun i => bias11 i + 2 ^ 47 := by unfold Biased; decide +kernel

/-- Limbs of four units in the matrix do not fit. -/
example :
    let a := fun i => bias11 i + 2 ^ 47
    let b := fun i => (4 * 2 ^ mixWidth 521 11 i : ℤ)
    mixVal 521 11 (cutsMul a b) % (2 ^ 521 - 1) ≠ mixVal 521 11 a * mixVal 521 11 b % (2 ^ 521 - 1) := by
  decide +kernel

/-! ## The one-step fold of P-384 for factors of 52 bits -/

/-- STATUS: P-384, the one-step fold and carry on the columns of any two factors with limbs below `2^52`:
`|c| < 2^61`, `|d| < 2^60`, and the carry to the next limb is below `2^44` in size. -/
theorem foldCarry48_wide (a b : ℕ → ℕ) {k : ℕ} (hk : k < 8) :
    let s := schoolCol 48 8 a b
    |foldC48 s k| < 2 ^ 61 ∧ |foldD48 s k| < 2 ^ 60 ∧ |shortCarry (foldC48 s k) (foldD48 s k)| < 2 ^ 44 := by
  intro s
  let n : ℕ → ℤ := fun k => sumTo 8 fun i => if i ≤ k ∧ k - i < 8 then 2 ^ 52 else 0
  have le : ∀ {f g : ℕ → ℤ}, (∀ i < 8, 0 ≤ f i ∧ f i ≤ g i) → 0 ≤ sumTo 8 f ∧ sumTo 8 f ≤ sumTo 8 g :=
    fun h => ⟨sumTo_nonneg fun i hi => (h i hi).1, (le_abs_self _).trans
      (abs_sumTo_le fun i hi => (abs_of_nonneg (h i hi).1).trans_le (h i hi).2)⟩
  have lo : ∀ k, 0 ≤ schoolLo 8 a b k ∧ schoolLo 8 a b k ≤ n k := fun k => le fun i _ => by
    have := lo52_lt (a i) (b (k - i)); split_ifs <;> omega
  have hi : ∀ k, 0 ≤ schoolHi 8 a b k ∧ schoolHi 8 a b k ≤ n k := fun k => le fun i _ => by
    have := hi52_lt (a i) (b (k - i)); split_ifs <;> omega
  have hn : ∀ k < 16, n k + (if k = 0 then 0 else n (k - 1) * 16)
      = [1, 18, 35, 52, 69, 86, 103, 120, 135, 118, 101, 84, 67, 50, 33, 16].getD k 0 * 2 ^ 52 := by
    decide +kernel
  have hs : ∀ k < 16, 0 ≤ s k ∧
      s k ≤ [1, 18, 35, 52, 69, 86, 103, 120, 135, 118, 101, 84, 67, 50, 33, 16].getD k 0 * 2 ^ 52 :=
    fun k hk => by
      have := lo k; have := hi (k - 1)
      rw [← hn k hk]; simp only [s, schoolCol]; split_ifs <;> omega
  have s0 := hs 0 (by norm_num); have s1 := hs 1 (by norm_num); have s2 := hs 2 (by norm_num)
  have s3 := hs 3 (by norm_num); have s4 := hs 4 (by norm_num); have s5 := hs 5 (by norm_num)
  have s6 := hs 6 (by norm_num); have s7 := hs 7 (by norm_num); have s8 := hs 8 (by norm_num)
  have s9 := hs 9 (by norm_num); have s10 := hs 10 (by norm_num); have s11 := hs 11 (by norm_num)
  have s12 := hs 12 (by norm_num); have s13 := hs 13 (by norm_num); have s14 := hs 14 (by norm_num)
  have s15 := hs 15 (by norm_num)
  clear_value s
  clear hs hn lo hi le
  simp only [abs_lt]
  interval_cases k <;> simp [foldC48, foldD48, upper48, shortCarry, splitLo, splitHi] at * <;> omega

end NistP.Limbs
