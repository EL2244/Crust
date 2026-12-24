import Refine.AllLive.Proof.Base
/-! # accept.rs: the local test

The score of a nonce is compared with each edge of the table in numbers of 256 bits. The comparisons are exact while each
gap fits a signed word, and the entries that the passed edges add up to are the entry at the model's cell, since the
passed edges are the lowest ones. -/
noncomputable section
namespace AllLive.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live Finset
open Common hiding fixed
open AllLive (Row wt rows)
open Refine.Gauss (flat coeff)

/-! ## The cell of the model, on the two products -/
/-- The gap at edge j, for the product P of nonce and shift. -/
def gapAt (r : Row) (P : ℤ) (j : ℕ) : ℤ := ((j : ℤ) - 10 * r.m) * r.bnd * (32 * r.V) - 10 ^ 4 * r.m * P
/-- The side of the pad, for the product S of the shift with itself. -/
def leftOf (r : Row) (S pad : ℤ) : ℤ := pad * |pad| * r.m ^ 2 * (32 * r.V) * (r.bnd ^ 2 * (32 * r.V) - 10 ^ 8 * S)
/-- The score reaches edge j. -/
def Reaches (r : Row) (P S pad : ℤ) (j : ℕ) : Prop :=
  (2 ^ 31 + 2 ^ 59 + 2 ^ 87) * (gapAt r P j * |gapAt r P j|) ≤ leftOf r S pad
instance (r : Row) (P S pad : ℤ) (j : ℕ) : Decidable (Reaches r P S pad j) := by unfold Reaches; infer_instance
/-- The number of edges that the score reaches. -/
def cellOf (r : Row) (P S pad : ℤ) : ℕ := #{j ∈ range (20 * r.m + 1) | Reaches r P S pad j}
theorem reached_eq (r : Row) (y v : Pair) (pad : ℤ) : r.reached y v pad = cellOf r (wt y v) (wt v v) pad := by
  unfold Row.reached cellOf Reaches gapAt leftOf
  dsimp only
  congr
theorem signed_mono {x y : ℤ} (h : x ≤ y) : x * |x| ≤ y * |y| := by
  rcases abs_cases x with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases y with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> nlinarith
theorem gapAt_succ (r : Row) (P : ℤ) (j : ℕ) : gapAt r P (j + 1) = gapAt r P j + r.bnd * (32 * r.V) := by
  unfold gapAt; push_cast; ring
theorem gapAt_mono (r : Row) (P : ℤ) {i j : ℕ} (h : i ≤ j) : gapAt r P i ≤ gapAt r P j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [gapAt_succ]; exact ih.trans (le_add_of_nonneg_right (by positivity))
/-- A score that reaches an edge reaches all lower edges, so the count below that edge is full. -/
theorem count_full {r : Row} {P S pad : ℤ} {k : ℕ} (h : Reaches r P S pad k) : #{j ∈ range k | Reaches r P S pad j} = k := by
  rw [filter_true_of_mem, card_range]
  intro j hj
  exact le_trans (mul_le_mul_of_nonneg_left (signed_mono (gapAt_mono r P (mem_range.1 hj).le)) (by norm_num)) h
theorem count_succ (r : Row) (P S pad : ℤ) (k : ℕ) : #{j ∈ range (k + 1) | Reaches r P S pad j} =
    if Reaches r P S pad k then k + 1 else #{j ∈ range k | Reaches r P S pad j} := by
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp), count_full h]
  · rfl

/-- What the test reads of a row's sizes. -/
structure Small (r : Row) : Prop where
  (V : r.V ≤ 10 ^ 8) (bnd : r.bnd ≤ 1000) (m : r.m ≤ 20) (V0 : 0 < r.V) (m0 : 0 < r.m)
  (len : r.tab.length = 20 * r.m + 2) (top : ∀ e ∈ r.tab, e ≤ 2 ^ 63)
theorem small_of_mem {r : Row} (h : r ∈ rows) : Small r := by
  have all : rows.all (fun r => decide (r.V ≤ 10 ^ 8 ∧ r.bnd ≤ 1000 ∧ r.m ≤ 20 ∧ 0 < r.V ∧ 0 < r.m ∧
      r.tab.length = 20 * r.m + 2) && r.tab.all fun e => decide (e ≤ 2 ^ 63)) = true := by decide +kernel
  have := List.all_eq_true.1 all r h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  obtain ⟨⟨a, b, c, d, e, f⟩, g⟩ := this
  exact ⟨a, b, c, d, e, f, g⟩
theorem Small.getD_le {r : Row} (h : Small r) (n : ℕ) : r.tab.getD n 0 ≤ 2 ^ 63 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : r.tab[n]? with
  | none => simp
  | some v => exact h.top v (List.mem_of_getElem? e)

/-! ## Numbers of 256 bits -/
/-- The number that a wide word holds. -/
def wide (w : accept.Wide) : ℕ := w.low.val + 2 ^ 128 * w.high.val
theorem low_eq : accept.LOW = ok 18446744073709551615#u128 := by
  have : accept.LOW ⦃ v => v = 18446744073709551615#u128 ⦄ := by
    unfold accept.LOW
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    scalar_tac
  obtain ⟨v, e, rfl⟩ := spec_imp_exists this; exact e
theorem low_half (x : U128) : (x &&& 18446744073709551615#u128).val = x.val % 2 ^ 64 := and_low (k := 64) rfl
theorem add128 (x y : U128) : (core.num.U128.wrapping_add x y).val = (x.val + y.val) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_add_val_eq, size_eq]; rfl
theorem sub128 (x y : U128) : (core.num.U128.wrapping_sub x y).val = (x.val + (2 ^ 128 - y.val)) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_sub_val_eq, size_eq]; rfl
theorem mul128 {x y : U128} (h : x.val * y.val < 2 ^ 128) : (core.num.U128.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.U128.wrapping_mul_val_eq, size_eq]; exact Nat.mod_eq_of_lt h
theorem half_mul {x y : ℕ} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)
@[step] theorem product_spec (a b : U128) : accept.product a b ⦃ w => wide w = a.val * b.val ⦄ := by
  unfold accept.product
  simp only [low_eq, bind_tc_ok, Std.lift]
  step as ⟨b1, hb1⟩
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  step as ⟨b2, hb2⟩
  step as ⟨l1, hl1⟩
  step as ⟨l2, hl2⟩
  step as ⟨l3, hl3⟩
  step as ⟨l4, hl4⟩
  step as ⟨l5, hl5⟩
  have ha : a.val < 2 ^ 128 := a.hBounds
  have hb : b.val < 2 ^ 128 := b.hBounds
  have a0 := low_half a
  have b0 := low_half b
  generalize a &&& 18446744073709551615#u128 = x at *
  generalize b &&& 18446744073709551615#u128 = y at *
  rw [Nat.shiftRight_eq_div_pow] at hb1 ha1 ha2 hb2 hl1 hl2 hl3 hl4
  have m1 := half_mul (x := x.val) (y := y.val) (by omega) (by omega)
  have m2 := half_mul (x := x.val) (y := b1.val) (by omega) (by omega)
  have m3 := half_mul (x := a1.val) (y := y.val) (by omega) (by omega)
  have m4 := half_mul (x := a2.val) (y := b2.val) (by omega) (by omega)
  have e1 := mul128 (x := x) (y := y) (by omega)
  have e2 := mul128 (x := x) (y := b1) (by omega)
  have e3 := mul128 (x := a1) (y := y) (by omega)
  have e4 := mul128 (x := a2) (y := b2) (by omega)
  have e : a.val * b.val = x.val * y.val + 2 ^ 64 * (x.val * b1.val + a1.val * y.val) + 2 ^ 128 * (a2.val * b2.val) := by
    have u : a.val = x.val + 2 ^ 64 * a1.val := by omega
    have v : b.val = y.val + 2 ^ 64 * b1.val := by omega
    rw [show a2.val = a1.val by omega, show b2.val = b1.val by omega]
    conv_lhs => rw [u, v]
    ring
  have top : a.val * b.val < 2 ^ 256 := by
    rw [show 2 ^ 256 = 2 ^ 128 * 2 ^ 128 by norm_num]; exact Nat.mul_lt_mul'' ha hb
  rw [add128, add128, low_half, low_half, e2, e3] at hl4 hl5
  rw [e1] at hl1; rw [e2] at hl2; rw [e3] at hl3
  rw [Nat.shiftLeft_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits]] at hl5
  have mid : ((l1.val + x.val * b1.val % 2 ^ 64) % 2 ^ 128 + a1.val * y.val % 2 ^ 64) % 2 ^ 128 =
      l1.val + x.val * b1.val % 2 ^ 64 + a1.val * y.val % 2 ^ 64 := by omega
  rw [mid] at hl4 hl5
  have e5 : l5.val = (l1.val + x.val * b1.val % 2 ^ 64 + a1.val * y.val % 2 ^ 64) % 2 ^ 64 * 2 ^ 64 := by omega
  unfold wide
  dsimp only
  rw [or_high (k := 64) (by rw [low_half]; omega) e5, low_half, add128, add128, add128, e1, e4, e]
  generalize x.val * y.val = p1 at *
  generalize x.val * b1.val = p2 at *
  generalize a1.val * y.val = p3 at *
  generalize a2.val * b2.val = p4 at *
  omega
@[step] theorem less_spec (a b : U128) : accept.less a b ⦃ d c =>
    d = core.num.U128.wrapping_sub a b ∧ c.val = if a.val < b.val then 1 else 0 ⦄ := by
  unfold accept.less
  simp only [bind_tc_ok, Std.lift]
  step as ⟨c, hc⟩
  have ha : a.val < 2 ^ 128 := a.hBounds
  have hb : b.val < 2 ^ 128 := b.hBounds
  have hd := sub128 a b
  generalize core.num.U128.wrapping_sub a b = d at *
  have top (x : U128) : x.bv.msb = decide (2 ^ 127 ≤ x.val) := BitVec.msb_eq_decide _
  have h := top (~~~a &&& b ||| ~~~(a ^^^ b) &&& d)
  have hl : (~~~a &&& b ||| ~~~(a ^^^ b) &&& d).val < 2 ^ 128 := UScalar.hBounds _
  have h' : (~~~a &&& b ||| ~~~(a ^^^ b) &&& d).bv.msb = (!a.bv.msb && b.bv.msb || !(a.bv.msb ^^ b.bv.msb) && d.bv.msb) := by
    show (~~~a.bv &&& b.bv ||| ~~~(a.bv ^^^ b.bv) &&& d.bv).msb = _
    simp [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not, BitVec.msb_xor]
  rw [h', top a, top b, top d] at h
  rw [hc, Nat.shiftRight_eq_div_pow]
  generalize (~~~a &&& b ||| ~~~(a ^^^ b) &&& d).val = v at *
  by_cases c1 : 2 ^ 127 ≤ a.val <;> by_cases c2 : 2 ^ 127 ≤ b.val <;> by_cases c3 : 2 ^ 127 ≤ d.val <;>
    by_cases c4 : 2 ^ 127 ≤ v <;> simp only [c1, c2, c3, c4, decide_true, decide_false] at h <;>
    first | (exfalso; revert h; decide) | (split <;> omega)
@[step] theorem reaches_spec (a b : accept.Wide) (ha : wide a < 2 ^ 255) (hb : wide b < 2 ^ 255) :
    accept.reaches a b ⦃ m => Mask m (wide b ≤ wide a) ⦄ := by
  unfold accept.reaches
  step as ⟨d, c, hd, hc⟩
  simp only [bind_tc_ok, Std.lift]
  step as ⟨s, hs⟩
  refine (mask_of_pred (c := wide a < wide b) ?_ rfl).congr not_lt
  rw [sub128, sub128, Nat.shiftRight_eq_div_pow] at hs
  have : a.low.val < 2 ^ 128 := a.low.hBounds
  have : b.low.val < 2 ^ 128 := b.low.hBounds
  unfold wide at *
  rw [UScalar.cast_val_eq]
  show s.val % 2 ^ 64 = _
  split_ifs at hc ⊢ <;> omega
@[step] theorem negative_spec (x : I64) : accept.negative x ⦃ m => Mask m (x.val < 0) ⦄ := by
  unfold accept.negative
  step as ⟨i, hi⟩
  simp only [bind_tc_ok, Std.lift]
  step as ⟨m, hm⟩
  rw [hm]
  exact mask_of_sign (hi.trans (shr_sign x (k := 63) rfl)) _
theorem i64_range (x : I64) : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := x.hBounds
theorem hcast64 (x : I64) : (IScalar.hcast .U64 x).val = (x.val % 2 ^ 64).toNat := IScalar.hcast_val_eq _ x
theorem up128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_trans x.hBounds (by norm_num))
@[step] theorem square_spec (x : I64) : accept.square x ⦃ y => y.val = x.val.natAbs ^ 2 ⦄ := by
  unfold accept.square
  step as ⟨m, hm⟩
  simp only [bind_tc_ok, Std.lift, spec_ok]
  have hx := i64_range x
  have e : (UScalar.cast .U128 (core.num.U64.wrapping_sub (IScalar.hcast .U64 x ^^^ m) m)).val = x.val.natAbs := by
    rw [up128, core.num.U64.wrapping_sub_val_eq, size_eq, hm.xor_val, hm.val, hcast64]
    show (ite _ (2 ^ 64 - 1 - _) _ + (2 ^ 64 - ite _ (2 ^ 64 - 1) _)) % 2 ^ 64 = _
    split_ifs <;> omega
  have : x.val.natAbs * x.val.natAbs ≤ 2 ^ 63 * 2 ^ 63 := Nat.mul_le_mul (by omega) (by omega)
  rw [mul128 (by rw [e]; omega), e, sq]

/-! ## Inner products, which wrap -/
theorem add64 (x y : I64) : (core.num.I64.wrapping_add x y).val ≡ x.val + y.val [ZMOD 2 ^ 64] := by
  rw [core.num.I64.wrapping_add_val_eq]; exact Int.bmod_emod
theorem sub64 (x y : I64) : (core.num.I64.wrapping_sub x y).val ≡ x.val - y.val [ZMOD 2 ^ 64] := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact Int.bmod_emod
theorem mul64 (x y : I64) : (core.num.I64.wrapping_mul x y).val ≡ x.val * y.val [ZMOD 2 ^ 64] := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact Int.bmod_emod
/-- A word that agrees with a number mod 2^64 is that number, if the number fits. -/
theorem exact64 {x : I64} {v : ℤ} (h : x.val ≡ v [ZMOD 2 ^ 64]) (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) : x.val = v := by
  have := i64_range x
  unfold Int.ModEq at h
  omega
theorem up64 (x : I32) : (IScalar.cast .I64 x).val = x.val := by
  have : -2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31 := x.hBounds
  rw [IScalar.cast_val_eq]
  exact Int.bmod_eq_of_le (by show -(((2 ^ 32 : ℕ) : ℤ) / 2) ≤ _; omega) (by show _ < (((2 ^ 32 : ℕ) : ℤ) + 1) / 2; omega)
@[step] theorem dot_spec (a b : Array I32 256#usize) :
    accept.dot a b ⦃ s => s.val ≡ ∑ i ∈ range 256, (a.val[i]!).val * (b.val[i]!).val [ZMOD 2 ^ 64] ⦄ := by
  unfold accept.dot accept.dot_loop
  refine index_loop _ (fun k (s : I64) => s.val ≡ ∑ i ∈ range k, (a.val[i]!).val * (b.val[i]!).val [ZMOD 2 ^ 64]) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e h
    have hi : i.val < 256 := hi
    simp only [accept.dot_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [sum_range_succ]
    refine (add64 _ _).trans (h.add ((mul64 _ _).trans ?_))
    rw [up64, up64, hu, hv]
    simp_lists
    rfl
  · intro it it' s e h
    simp only [accept.dot_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem dots_spec (a b : Slice (Array I32 256#usize)) (h : a.length ≤ b.length) :
    accept.dots a b ⦃ s => s.val ≡ ∑ l ∈ range a.length, ∑ i ∈ range 256, coeff a.val l i * coeff b.val l i [ZMOD 2 ^ 64] ⦄ := by
  unfold accept.dots accept.dots_loop
  refine index_loop _ (fun k (s : I64) => s.val ≡ ∑ l ∈ range k, ∑ i ∈ range 256, coeff a.val l i * coeff b.val l i [ZMOD 2 ^ 64])
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' s hl e hs
    have hl : l.val < a.length := by simpa using hl
    simp only [accept.dots_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨d, hd⟩
    refine ⟨_, rfl, ?_⟩
    rw [sum_range_succ]
    refine (add64 _ _).trans (hs.add (hd.trans ?_))
    have eu : u = a.val[l.val]! := by rw [hu]; simp_lists
    have ev : v = b.val[l.val]! := by rw [hv]; simp_lists
    rw [eu, ev]; rfl
  · intro it it' s e hs
    simp only [accept.dots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
theorem sum_flat (n : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ j : Fin (n * 256), f (j.val / 256) (j.val % 256) = ∑ l ∈ range n, ∑ i ∈ range 256, f l i := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j / 256) (j % 256))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ _ n]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    congr 1 <;> omega
/-- The weighed product is wt, where wt fits a signed word. -/
@[step] theorem weighed_spec (a b : piece.Pair) {y v : Pair} (ha : IsPair a y) (hb : IsPair b v) (h : |wt y v| < 2 ^ 63) :
    accept.weighed a b ⦃ s => s.val = wt y v ⦄ := by
  unfold accept.weighed
  simp only [Std.lift, bind_tc_ok]
  have e1 : (alloc.vec.Vec.deref a.one).length = 5 := by simpa using ha.one
  have e2 : (alloc.vec.Vec.deref a.two).length = 6 := by simpa using ha.two
  have e3 : (alloc.vec.Vec.deref b.one).length = 5 := by simpa using hb.one
  have e4 : (alloc.vec.Vec.deref b.two).length = 6 := by simpa using hb.two
  refine spec_bind (dots_spec _ _ (by omega)) fun i hi => spec_bind (dots_spec _ _ (by omega)) fun j hj => (spec_ok _).2 ?_
  rw [abs_lt] at h
  refine exact64 ((add64 _ _).trans ?_) ⟨h.1.le, h.2⟩
  rw [e1] at hi; rw [e2] at hj
  simp only [deref_val] at hi hj
  unfold wt
  rw [← ha.fst, ← ha.snd, ← hb.fst, ← hb.snd]
  unfold flat
  rw [sum_flat 5 fun l i => coeff a.one.val l i * coeff b.one.val l i,
    sum_flat 6 fun l i => coeff a.two.val l i * coeff b.two.val l i, mul_comm 32]
  exact hi.add ((mul64 _ _).trans (hj.mul_right _))
theorem sum_le {n : ℕ} {y v : Fin n → ℤ} {A B : ℤ} (hy : ∀ j, |y j| ≤ A) (hv : ∀ j, |v j| ≤ B) :
    |∑ j, y j * v j| ≤ n * (A * B) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (A * B) fun j _ => ?_).trans (by simp))
  rw [abs_mul]; exact mul_le_mul (hy j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hy j))
/-- A bound on wt from bounds on the coefficients. -/
theorem wt_le {y v : Pair} {A B : ℤ} (hy : (∀ j, |y.1 j| ≤ A) ∧ ∀ j, |y.2 j| ≤ A) (hv : (∀ j, |v.1 j| ≤ B) ∧ ∀ j, |v.2 j| ≤ B) :
    |wt y v| ≤ 50432 * (A * B) := by
  have h1 := abs_le.1 (sum_le hy.1 hv.1)
  have h2 := abs_le.1 (sum_le hy.2 hv.2)
  unfold wt
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
/-- A nonce below 2^21 and a shift of at most 49 times 8 in size meet the bound that entry_spec asks. -/
theorem wt_small {y v : Pair} (hy : (∀ j, |y.1 j| ≤ 2 ^ 21) ∧ ∀ j, |y.2 j| ≤ 2 ^ 21) (hv : (∀ j, |v.1 j| ≤ 392) ∧ ∀ j, |v.2 j| ≤ 392) :
    |wt y v| ≤ 46 * 10 ^ 12 := (wt_le hy hv).trans (by norm_num)
theorem wt_self_nonneg (v : Pair) : 0 ≤ wt v v :=
  add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_self_nonneg _))

/-! ## The pad and the coin -/
theorem bmod64 {x : ℤ} (h : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) : x.bmod (2 ^ 64) = x := Int.bmod_eq_of_le (by omega) (by omega)
@[step] theorem pad_draw_spec : accept.PAD_DRAW ⦃ v => v.val = 2 ^ 31 ⦄ := by
  unfold accept.PAD_DRAW
  step as ⟨i, hi⟩
  scalar_tac
@[step] theorem pad_spec (a b c : I32) : accept.pad a b c ⦃ v => v.val = a.val + 2 ^ 14 * b.val + 2 ^ 28 * c.val ⦄ := by
  unfold accept.pad
  simp only [bind_tc_ok, Std.lift]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have ha : -2 ^ 31 ≤ a.val ∧ a.val < 2 ^ 31 := a.hBounds
  have hb : -2 ^ 31 ≤ b.val ∧ b.val < 2 ^ 31 := b.hBounds
  have hc : -2 ^ 31 ≤ c.val ∧ c.val < 2 ^ 31 := c.hBounds
  have s : I64.size = 2 ^ 64 := by simp [I64.size, I64.numBits]
  rw [up64, Int.shiftLeft_eq, s, bmod64 (by omega)] at hi hj
  rw [core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_add_val_eq, up64, hi, hj,
    bmod64 (x := a.val + _) (by omega), bmod64 (by omega)]
  ring
@[step] theorem accept_spec (entry coin : U64) (h : entry.val ≤ 2 ^ 63) :
    accept.accept entry coin ⦃ b => b.val = if coin.val / 2 < entry.val then 1 else 0 ⦄ := by
  unfold accept.accept
  step as ⟨i, hi⟩
  simp only [bind_tc_ok, Std.lift]
  step as ⟨j, hj⟩
  have : coin.val < 2 ^ 64 := coin.hBounds
  rw [core.num.U64.wrapping_sub_val_eq, size_eq, Nat.shiftRight_eq_div_pow] at hj
  rw [Nat.shiftRight_eq_div_pow] at hi
  change j.val = (i.val + (2 ^ 64 - entry.val)) % 2 ^ 64 / 2 ^ 63 at hj
  rw [UScalar.cast_val_eq]
  show j.val % 2 ^ 8 = _
  split_ifs <;> omega

/-! ## The entry -/
theorem pad_variance_eq : accept.PAD_VARIANCE = ok 154742505487133288813297664#u128 := by
  have : accept.PAD_VARIANCE ⦃ v => v = 154742505487133288813297664#u128 ⦄ := by
    unfold accept.PAD_VARIANCE
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨l, hl⟩
    step as ⟨m, hm⟩
    scalar_tac
  obtain ⟨v, e, rfl⟩ := spec_imp_exists this; exact e
theorem Mask.or {ty : UScalarTy} {m m' : UScalar ty} {c c' : Prop} [Decidable c] [Decidable c'] (h : Mask m c) (h' : Mask m' c') :
    Mask (m ||| m') (c ∨ c') := by
  show m.bv ||| m'.bv = _
  rw [h, h']; by_cases hc : c <;> by_cases hc' : c' <;> simp [hc, hc']
/-- The comparison of signed squares, by the signs and one comparison of sizes. For a negative left side of size n, the
code holds n - 1. -/
theorem signed_le {c g left : ℤ} {down : Prop} [Decidable down] {n w : ℕ} (hw : (w : ℤ) = c * g ^ 2)
    (hl : if down then left = -(n + 1) else left = n) :
    (¬ down ∧ (g < 0 ∨ w ≤ n)) ∨ ((down ∧ g < 0) ∧ ¬ w ≤ n) ↔ c * (g * |g|) ≤ left := by
  have e : c * (g * |g|) = if g < 0 then -(w : ℤ) else w := by
    split_ifs with h
    · rw [abs_of_neg h, hw]; ring
    · rw [abs_of_nonneg (not_lt.1 h), hw]; ring
  rw [e]
  by_cases d : down <;> by_cases h : g < 0 <;> simp only [d, h, if_true, if_false] at hl ⊢ <;> simp <;> omega
theorem entry_loop_spec (r : Row) (P S pad : ℤ) (v : alloc.vec.Vec U64) (z b : I64) (down : U64) (low high : U128)
    (last : Usize) (gap : I64) (found : U64) (hv : v.val.map (·.val) = r.tab) (hlast : last.val = 20 * r.m + 1)
    (hlen : r.tab.length = 20 * r.m + 2) (hbz : b.val * z.val = r.bnd * (32 * r.V)) (hfit : b.val * z.val < 2 ^ 63)
    (hdown : Mask down (pad < 0)) (hsize : wide ⟨low, high⟩ < 2 ^ 255)
    (hleft : if pad < 0 then leftOf r S pad = -(wide ⟨low, high⟩ + 1) else leftOf r S pad = wide ⟨low, high⟩)
    (hgaps : ∀ j ≤ 20 * r.m, -2 ^ 63 ≤ gapAt r P j ∧ gapAt r P j < 2 ^ 63)
    (hgap : gap.val ≡ gapAt r P 0 [ZMOD 2 ^ 64]) (hfound : found.val = r.tab.getD 0 0) :
    accept.entry_loop ⟨0#usize, last⟩ v z b down low high gap found ⦃ e => e.val = r.tab.getD (cellOf r P S pad) 0 ⦄ := by
  unfold accept.entry_loop
  have hvl : v.val.length = 20 * r.m + 2 := by rw [← hlen, ← hv, List.length_map]
  have get (k : ℕ) (hk : k < v.val.length) : v.val[k].val = r.tab.getD k 0 := by
    rw [← hv, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  refine index_loop _ (fun k (s : I64 × U64) => s.1.val ≡ gapAt r P k [ZMOD 2 ^ 64] ∧
    s.2.val = r.tab.getD #{j ∈ range k | Reaches r P S pad j} 0) _ _ _ _ (by simp) ⟨hgap, by simpa using hfound⟩ ?_ ?_
  · rintro j it it' ⟨g, f⟩ hj e ⟨hg, hf⟩
    dsimp only at hg hf
    have hg' := exact64 hg (hgaps j.val (by omega))
    have hr := i64_range g
    simp only [accept.entry_loop.body, e, bind_tc_ok, Std.lift, pad_variance_eq]
    step as ⟨sq, hsq⟩
    step as ⟨w, hw⟩
    have hw' : (wide w : ℤ) = (2 ^ 31 + 2 ^ 59 + 2 ^ 87) * gapAt r P j.val ^ 2 := by
      rw [hw, hsq, ← hg']; push_cast; rw [sq_abs]
    have hwl : wide w < 2 ^ 255 := by
      have : g.val.natAbs ^ 2 ≤ (2 ^ 63) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [hw, hsq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ this) (by norm_num)
    step as ⟨ov, hover⟩
    step as ⟨under, hunder⟩
    step as ⟨passed, hpassed⟩
    have hm : Mask passed (Reaches r P S pad j.val) := by
      rw [hpassed]
      refine (Mask.or (hdown.not.and (Mask.or hunder hover)) ((hdown.and hunder).and hover.not)).congr ?_
      rw [hg']
      exact signed_le hw' hleft
    step as ⟨j1, hj1⟩
    step as ⟨t1, ht1⟩
    step as ⟨t0, ht0⟩
    have : 0 ≤ b.val * z.val := by rw [hbz]; positivity
    step as ⟨d, hd⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [gapAt_succ, ← hbz, ← hd]; exact (add64 _ _).trans (hg.add_right _)
    · have e1 : t1.val = r.tab.getD (j.val + 1) 0 := by rw [ht1, get, hj1]
      have e0 : t0.val = r.tab.getD j.val 0 := by rw [ht0, get]
      have : t1.val < 2 ^ 64 := t1.hBounds
      have : t0.val < 2 ^ 64 := t0.hBounds
      have : f.val < 2 ^ 64 := f.hBounds
      rw [count_succ, core.num.U64.wrapping_add_val_eq, hm.and_left, core.num.U64.wrapping_sub_val_eq, size_eq]
      show (f.val + ite _ ((t1.val + (2 ^ 64 - t0.val)) % 2 ^ 64) 0) % 2 ^ 64 = _
      split_ifs with c
      · rw [count_full c] at hf; omega
      · omega
  · rintro it it' ⟨g, f⟩ e ⟨-, hf⟩
    simp only [accept.entry_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hlast] at hf; exact hf⟩
theorem signed64 {x : U64} (h : x.val < 2 ^ 63) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact bmod64 (by omega)
/-- The entry at the model's cell, for any pad, while the room is positive and each gap fits a signed word. -/
theorem entry_small (x : params.Row) (r : Row) (hx : IsRow x r) (hr : Small r) (p s pad : I64)
    (hs : 0 ≤ s.val) (hroom : 10 ^ 8 * s.val < r.bnd ^ 2 * (32 * r.V))
    (hp : 10 * r.m * r.bnd * (32 * r.V) + 10 ^ 4 * r.m * |p.val| < 2 ^ 63) :
    accept.entry x p s pad ⦃ e => e.val = r.tab.getD (cellOf r p.val s.val pad.val) 0 ⦄ := by
  have hV := hx.variance; have hB := hx.bound; have hM := hx.cells; have hT := hx.table
  have hV' := hr.V; have hB' := hr.bnd; have hM' := hr.m; have hV0 := hr.V0; have hM0 := hr.m0
  unfold accept.entry
  simp only [bind_tc_ok, Std.lift]
  have eV : (UScalar.hcast .I64 x.variance).val = r.V := by rw [signed64 (by omega), hV]
  have eB : (UScalar.hcast .I64 x.bound).val = r.bnd := by rw [signed64 (by omega), hB]
  have eM : (UScalar.hcast .I64 x.cells).val = r.m := by rw [signed64 (by omega), hM]
  generalize UScalar.hcast IScalarTy.I64 x.variance = v at *
  generalize UScalar.hcast IScalarTy.I64 x.bound = b at *
  generalize UScalar.hcast IScalarTy.I64 x.cells = m at *
  have den : params.DENOMINATOR.val = 10000 := by simp [params.DENOMINATOR]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, Z = 32 * r.V := ⟨_, rfl⟩
  have hZ' : (32 * r.V : ℤ) = Z := by rw [hZ]; push_cast; rfl
  have z1 : Z ≤ 32 * 10 ^ 8 := by omega
  have b2 : r.bnd * r.bnd ≤ 1000 * 1000 := Nat.mul_le_mul hB' hB'
  have b3 : r.bnd * r.bnd * Z ≤ 1000 * 1000 * (32 * 10 ^ 8) := Nat.mul_le_mul b2 z1
  have m2 : Z * r.m ≤ 32 * 10 ^ 8 * 20 := Nat.mul_le_mul z1 hM'
  have m3 : Z * r.m * r.m ≤ 32 * 10 ^ 8 * 20 * 20 := Nat.mul_le_mul m2 hM'
  have m3' : 0 < Z * r.m * r.m := by have : 0 < Z := by omega
                                     positivity
  have c2 : r.m * r.bnd ≤ 20 * 1000 := Nat.mul_le_mul hM' hB'
  have c3 : r.m * r.bnd * Z ≤ 20 * 1000 * (32 * 10 ^ 8) := Nat.mul_le_mul c2 z1
  have c4 : r.bnd * Z ≤ 1000 * (32 * 10 ^ 8) := Nat.mul_le_mul hB' z1
  have mul (u w : I64) (k : ℤ) (h : u.val * w.val = k) (h' : -2 ^ 63 ≤ k ∧ k < 2 ^ 63) : u * w ⦃ y => y.val = k ⦄ := by
    step as ⟨y, hy⟩
    omega
  refine spec_bind (mul _ _ Z (by rw [eV, ← hZ']; rfl) (by omega)) fun z ez => ?_
  refine spec_bind (mul _ _ (r.bnd * r.bnd : ℕ) (by rw [eB]; push_cast; rfl) (by omega)) fun i1 e1 => ?_
  refine spec_bind (mul _ _ (r.bnd * r.bnd * Z : ℕ) (by rw [e1, ez]; push_cast; rfl) (by omega)) fun i2 e2 => ?_
  refine spec_bind (mul _ _ (10 ^ 8) (by rw [den]; rfl) (by omega)) fun i3 e3 => ?_
  rw [hZ', sq] at hroom
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (R : ℤ) = (r.bnd * r.bnd * Z : ℕ) - 10 ^ 8 * s.val :=
    ⟨_, Int.toNat_of_nonneg (by push_cast; omega)⟩
  have hR0 : 0 < R ∧ R ≤ r.bnd * r.bnd * Z := by push_cast at hR; zify; omega
  have eR : (core.num.I64.wrapping_sub i2 (core.num.I64.wrapping_mul i3 s)).val = R :=
    exact64 ((sub64 _ _).trans (by rw [hR, ← e2, ← e3]; exact (mul64 _ _).sub_left _)) (by omega)
  generalize core.num.I64.wrapping_sub i2 (core.num.I64.wrapping_mul i3 s) = room at *
  step as ⟨n, hn⟩
  step as ⟨sq, hsq⟩
  refine spec_bind (mul _ _ (Z * r.m : ℕ) (by rw [ez, eM]; push_cast; rfl) (by omega)) fun i10 e10 => ?_
  refine spec_bind (mul _ _ (Z * r.m * r.m : ℕ) (by rw [e10, eM]; push_cast; rfl) (by omega)) fun i11 e11 => ?_
  have eR' : (UScalar.cast .U128 (IScalar.hcast .U64 room &&& ~~~n)).val = R := by
    rw [up128, hn.not.and_right, if_pos (by omega), hcast64]; omega
  have e12 : (IScalar.hcast .U128 i11).val = Z * r.m * r.m := by
    rw [IScalar.hcast_val_eq, e11]
    show (_ % 2 ^ 128 : ℤ).toNat = _
    omega
  have f1 : R * (Z * r.m * r.m) ≤ 1000 * 1000 * (32 * 10 ^ 8) * (32 * 10 ^ 8 * 20 * 20) := Nat.mul_le_mul (by omega) m3
  have f0 : 0 < R * (Z * r.m * r.m) := Nat.mul_pos hR0.1 m3'
  step as ⟨size, hsize⟩
  rw [mul128 (by rw [eR', e12]; omega), eR', e12, hsq] at hsize
  have hpad := i64_range pad
  have top : wide size < 2 ^ 255 := by
    have : pad.val.natAbs ^ 2 ≤ (2 ^ 63) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [hsize]; exact lt_of_le_of_lt (Nat.mul_le_mul this f1) (by norm_num)
  have left : leftOf r s.val pad.val = if pad.val < 0 then -(wide size : ℤ) else wide size := by
    have : (wide size : ℤ) = pad.val ^ 2 * (R * (Z * r.m * r.m)) := by rw [hsize]; push_cast; rw [sq_abs]
    unfold leftOf
    rw [this, hR, hZ']; push_cast
    split_ifs with c
    · rw [abs_of_neg c]; ring
    · rw [abs_of_nonneg (not_lt.1 c)]; ring
  have pos : pad.val < 0 → 0 < wide size := fun c => by
    rw [hsize]; exact Nat.mul_pos (pow_pos (by omega) 2) f0
  step as ⟨down, hdown⟩
  step as ⟨low, borrow, hlow, hborrow⟩
  have e15 : (UScalar.cast .U128 (down &&& 1#u64)).val = if pad.val < 0 then 1 else 0 := by rw [up128, hdown.and_left]; rfl
  have less : wide ⟨low, core.num.U128.wrapping_sub size.high borrow⟩ + (if pad.val < 0 then 1 else 0) = wide size := by
    have : size.low.val < 2 ^ 128 := size.low.hBounds
    have : size.high.val < 2 ^ 128 := size.high.hBounds
    unfold wide at *
    dsimp only
    rw [hlow, sub128, sub128, hborrow, e15]
    by_cases c : pad.val < 0
    · have := pos c
      simp only [if_pos c]; split_ifs <;> omega
    · simp only [if_neg c]; split_ifs <;> omega
  refine spec_bind (mul _ _ (-10 * r.m) (by rw [eM]; rfl) (by omega)) fun i17 e17 => ?_
  refine spec_bind (mul _ _ (-10 * (r.m * r.bnd : ℕ)) (by rw [e17, eB]; push_cast; ring) (by omega)) fun i18 e18 => ?_
  refine spec_bind (mul _ _ (-10 * (r.m * r.bnd * Z : ℕ)) (by rw [e18, ez]; push_cast; ring) (by omega)) fun i19 e19 => ?_
  refine spec_bind (mul _ _ (10 ^ 4 * r.m) (by rw [eM, den]; ring) (by omega)) fun i20 e20 => ?_
  have hl : x.table.val.length = 20 * r.m + 2 := by rw [← hr.len, ← hT, List.length_map]
  step as ⟨found, hfound⟩
  step as ⟨last, hlast⟩
  refine entry_loop_spec r p.val s.val pad.val _ _ _ _ _ _ _ _ _ hT (by simp at hlast; omega) hr.len (by rw [eB, ez, hZ'])
    (by rw [eB, ez]; exact_mod_cast (by omega : r.bnd * Z < 2 ^ 63)) hdown (by omega) ?_ (fun j hj => ?_) ?_ ?_
  · rw [left]; split_ifs at less ⊢ <;> omega
  · have lo := gapAt_mono r p.val (Nat.zero_le j)
    have hi := gapAt_mono r p.val hj
    have g0 : gapAt r p.val 0 = -(10 * r.m * r.bnd * (32 * r.V)) - 10 ^ 4 * r.m * p.val := by unfold gapAt; push_cast; ring
    have g1 : gapAt r p.val (20 * r.m) = 10 * r.m * r.bnd * (32 * r.V) - 10 ^ 4 * r.m * p.val := by unfold gapAt; push_cast; ring
    have a1 : (10 ^ 4 * r.m : ℤ) * p.val ≤ 10 ^ 4 * r.m * |p.val| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have a2 : (10 ^ 4 * r.m : ℤ) * -p.val ≤ 10 ^ 4 * r.m * |p.val| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
    constructor <;> linarith
  · refine (sub64 _ _).trans ?_
    rw [show gapAt r p.val 0 = i19.val - i20.val * p.val by unfold gapAt; rw [e19, e20, hZ']; push_cast; ring]
    exact (mul64 _ _).sub_left _
  · rw [hfound, ← hT, List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map]
/-- The same at the nine rows. The bound on p holds for nonces below 2^21 and shifts up to 392 in size (wt_small). -/
@[step] theorem entry_spec (x : params.Row) (r : Row) (hx : IsRow x r) (hr : r ∈ rows) (p s pad : I64)
    (hs : 0 ≤ s.val) (hroom : 10 ^ 8 * s.val < r.bnd ^ 2 * (32 * r.V)) (hp : |p.val| ≤ 46 * 10 ^ 12) :
    accept.entry x p s pad ⦃ e => e.val = r.tab.getD (cellOf r p.val s.val pad.val) 0 ∧ e.val ≤ 2 ^ 63 ⦄ := by
  have h := small_of_mem hr
  refine spec_mono (entry_small x r hx h p s pad hs hroom ?_) fun e he => ⟨he, he ▸ h.getD_le _⟩
  have a1 : r.m * r.bnd * r.V ≤ 20 * 1000 * 10 ^ 8 := Nat.mul_le_mul (Nat.mul_le_mul h.m h.bnd) h.V
  have a2 : (r.m : ℤ) * |p.val| ≤ 20 * (46 * 10 ^ 12) :=
    mul_le_mul (by exact_mod_cast h.m) hp (abs_nonneg _) (by norm_num)
  zify at a1
  linarith
end AllLive.Tie
