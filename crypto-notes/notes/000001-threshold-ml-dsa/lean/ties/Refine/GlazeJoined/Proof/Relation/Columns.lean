import Refine.GlazeJoined.Proof.Relation.Algebra
import Refine.GlazeJoined.Proof.Relation.Places
import Refine.GlazeJoined.Proof.Sizes
/-! # Columns of a matrix of small integers, and ranges of bits -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument

theorem wrap_add (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq, abs_lt] at *
  show Int.bmod _ (2 ^ 64) = _
  rw [Int.bmod_eq_of_le] <;> omega
theorem small_product {a r : ℤ} (ha : 0 ≤ a ∧ a < 2 ^ 22) (hr : -2 ^ 15 ≤ r ∧ r < 2 ^ 15) : |a * r| ≤ 2 ^ 37 := by
  rw [abs_mul, show (2 : ℤ) ^ 37 = 2 ^ 22 * 2 ^ 15 by norm_num]
  exact mul_le_mul (by rw [abs_le]; omega) (by rw [abs_le]; omega) (abs_nonneg _) (by norm_num)
/-- One row, times the two halves of a weight. -/
theorem row_loop (low high : Std.Array I64 257#usize) (a b : I32) (ha : 0 ≤ a.val ∧ a.val < 2 ^ 22) (hb : 0 ≤ b.val ∧ b.val < 2 ^ 22)
    (row : Slice I16) (hr : row.length = 257) (B : ℤ) (hB : B ≤ 2 ^ 60) (h : ∀ i < 257, |low.val[i]!.val| ≤ B ∧ |high.val[i]!.val| ≤ B) :
    relation.add_columns_loop0_loop0 ⟨0#usize, short.DIM⟩ low high a b row ⦃ x y => ∀ i < 257,
      x.val[i]!.val = low.val[i]!.val + a.val * row.val[i]!.val ∧ y.val[i]!.val = high.val[i]!.val + b.val * row.val[i]!.val ⦄ := by
  unfold relation.add_columns_loop0_loop0
  have d := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr' : row.val.length = 257 := hr
  refine index_loop _ (fun k (s : Std.Array I64 257#usize × Std.Array I64 257#usize) => ∀ i < 257,
    s.1.val[i]!.val = low.val[i]!.val + (if i < k then a.val * row.val[i]!.val else 0) ∧
    s.2.val[i]!.val = high.val[i]!.val + (if i < k then b.val * row.val[i]!.val else 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e q
    rw [d] at hi
    obtain ⟨q1, q2⟩ := q i.val hi
    obtain ⟨b1, b2⟩ := h i.val hi
    simp only [lt_irrefl, if_false, add_zero] at q1 q2
    have rr : -2 ^ 15 ≤ row.val[i.val]!.val ∧ row.val[i.val]!.val < 2 ^ 15 := by constructor <;> scalar_tac
    have p1 := small_product ha rr
    have p2 := small_product hb rr
    have g (l : Std.Array I64 257#usize) : l.val[i.val]! = l.val[i.val]'(by simpa using hi) := getElem!_pos l.val _ _
    have gr : row.val[i.val]! = row.val[i.val]'(by omega) := getElem!_pos row.val _ _
    simp only [relation.add_columns_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨u1, e1⟩
    step as ⟨u2, e2⟩
    step as ⟨u3, e3⟩
    step as ⟨u4, e4⟩
    have m1 : u2.val * u4.val = a.val * row.val[i.val]!.val := by rw [e2, e4, e3, gr]; simp
    have := abs_le.1 p1
    step as ⟨u5, e5⟩
    step as ⟨u6, e6⟩
    step as ⟨x', ex⟩
    step as ⟨u7, e7⟩
    step as ⟨u8, e8⟩
    step as ⟨u9, e9⟩
    step as ⟨u10, e10⟩
    have m2 : u8.val * u10.val = b.val * row.val[i.val]!.val := by rw [e8, e10, e9, gr]; simp
    have := abs_le.1 p2
    step as ⟨u11, e11⟩
    step as ⟨u12, e12⟩
    step as ⟨y', ey⟩
    have v6 : u6.val = low.val[i.val]!.val + a.val * row.val[i.val]!.val := by
      rw [e6, wrap_add] <;> rw [e5, m1, e1, ← g, q1]
      rw [abs_le] at b1; rw [abs_lt]; omega
    have v12 : u12.val = high.val[i.val]!.val + b.val * row.val[i.val]!.val := by
      rw [e12, wrap_add] <;> rw [e11, m2, e7, ← g, q2]
      rw [abs_le] at b2; rw [abs_lt]; omega
    refine ⟨_, rfl, fun j hj => ?_⟩
    simp only [ex, ey, Array.set_val_eq]
    by_cases c : j = i.val
    · subst c
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by simpa using hi), List.getElem!_eq_getElem?_getD (l := List.set _ _ _),
        List.getElem?_set_self (by simpa using hi), Option.getD_some, Option.getD_some, if_pos (by omega), if_pos (by omega)]
      exact ⟨v6, v12⟩
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), List.getElem!_eq_getElem?_getD (l := List.set _ _ _),
        List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, ← List.getElem!_eq_getElem?_getD]
      have : (j < i.val + 1) = (j < i.val) := by rw [eq_iff_iff]; omega
      simp only [this]
      exact q j hj
  · rintro it it' ⟨x, y⟩ e q
    simp only [relation.add_columns_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
    simpa only [d, hi, if_true] using q i hi
theorem add_columns_spec (M : Slice I16) (w : Slice Fp) (n : ℕ) (W : ℕ → F) (hw : Has w.val n W) (hn : n ≤ 257 ∧ n * 257 ≤ M.length) (s : Fp) (hs : Canon s)
    (out : Slice Fp) (f : ℕ → F) (ho : Has out.val 257 f) : relation.add_columns M w s out ⦃ r => Has r.val 257
      (f + ∑ i ∈ range 257, (fp s * ∑ t ∈ range n, W t * ((ints M.val)[257 * t + i]! : ℤ)) • Pi.single i 1) ⦄ := by
  unfold relation.add_columns relation.add_columns_loop0 relation.add_columns_loop1
  have d := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lw := hw.length
  have lm : n * 257 ≤ M.val.length := hn.2
  have big := @usize_big
  let I (k : ℕ) (x : Std.Array I64 257#usize × Std.Array I64 257#usize) : Prop := ∀ i < 257, (|x.1.val[i]!.val| ≤ (k : ℤ) * 2 ^ 37 ∧ |x.2.val[i]!.val| ≤ (k : ℤ) * 2 ^ 37) ∧
    ((x.1.val[i]!.val : F) + (x.2.val[i]!.val : F) * 2 ^ 22 = ∑ t ∈ range k, W t * ((ints M.val)[257 * t + i]! : ℤ))
  refine spec_bind (index_loop _ I (I n) _ _ _ (by simp) (fun i hi => ?_) ?_ ?_) ?_
  · simp [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, hi, -List.reduceReplicate]
  · rintro t it it' ⟨x, y⟩ ht e q
    have ht : t.val < n := by simpa [lw] using ht
    simp only [relation.add_columns_loop0.body, e, bind_tc_ok]
    step with slice_get w t hw ht as ⟨u, cu, eu⟩
    step as ⟨v, ev⟩
    have vl : v.val < 2 ^ 44 := by rw [ev]; exact lt_trans (ZMod.val_lt _) (by decide)
    step as ⟨lo, elo⟩
    have l1 : lo.val = v.val % 2 ^ 22 := by rw [elo]; exact Scalar.and_low (k := 22) rfl
    step as ⟨a, ea⟩
    step as ⟨top, ehi⟩
    have l2 : top.val = v.val / 2 ^ 22 := by rw [ehi, Nat.shiftRight_eq_div_pow]
    step as ⟨b, eb⟩
    have va : a.val = lo.val := by rw [ea, UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp only [IScalarTy.numBits] <;> omega
    have vb : b.val = top.val := by rw [eb, UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp only [IScalarTy.numBits] <;> omega
    have : (t.val + 1) * 257 ≤ n * 257 := Nat.mul_le_mul_right _ ht
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [d] at e2 e4
    step as ⟨row, er, lr⟩
    step with row_loop x y a b (by omega) (by omega) row (by scalar_tac) (t.val * 2 ^ 37) (by omega) (fun i hi => (q i hi).1) as ⟨x', y', q'⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    obtain ⟨⟨b1, b2⟩, b3⟩ := q i hi
    dsimp only at b1 b2 b3 ⊢
    obtain ⟨c1, c2⟩ := q' i hi
    have rr : -2 ^ 15 ≤ row.val[i]!.val ∧ row.val[i]!.val < 2 ^ 15 := by constructor <;> scalar_tac
    have p1 := abs_le.1 (small_product (a := a.val) (by omega) rr)
    have p2 := abs_le.1 (small_product (a := b.val) (by omega) rr)
    have rv : row.val[i]!.val = (ints M.val)[257 * t.val + i]! := by
      rw [er, ints, getElem!_pos (List.map _ _) _ (by simp; omega), List.getElem_map, List.getElem!_slice _ _ _ _ (by omega),
        getElem!_pos M.val _ (by omega)]
      congr 2; omega
    rw [abs_le] at b1 b2
    refine ⟨⟨by rw [c1, abs_le]; push_cast; omega, by rw [c2, abs_le]; push_cast; omega⟩, ?_⟩
    have wv : W t.val = (lo.val : F) + (top.val : F) * 2 ^ 22 := by
      rw [← eu, ← ZMod.natCast_zmod_val (fp u), ← ev, l1, l2]; exact_mod_cast congrArg Nat.cast (Nat.mod_add_div' v.val (2 ^ 22)).symm
    rw [sum_range_succ, ← b3, c1, c2, wv, va, vb, rv]; push_cast; ring
  · rintro it it' ⟨x, y⟩ e q
    simp only [relation.add_columns_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lw] using q⟩
  rintro ⟨x, y⟩ q
  step as ⟨k, ek⟩
  step as ⟨up, cup, eup⟩
  have : fp up = 2 ^ 22 := by rw [eup, ek]; simp [U64.size, U64.numBits]
  rw [show range 257 = range short.DIM.val by rw [d]]
  refine bump_loop (fun v : Slice Fp => v.val) _ _ f _ id _ out ho ?_ ?_
  · intro i it it' v g hi e hv
    obtain ⟨⟨b1, b2⟩, b3⟩ := q i.val (d ▸ hi)
    dsimp only at b1 b2 b3
    have nb : (n : ℤ) * 2 ^ 37 < 2 ^ 62 := by omega
    have g (l : Std.Array I64 257#usize) : l.val[i.val]! = l.val[i.val]'(by simpa [d] using hi) := getElem!_pos l.val _ _
    simp only [relation.add_columns_loop1.body, e, bind_tc_ok]
    step with slice_at v i hv (d ▸ hi) as ⟨u, back, o⟩
    have := o.canon
    rw [d] at hi
    step as ⟨u1, e1⟩
    step with Glaze.from_i64_spec u1 (by rw [e1, ← g]; omega) as ⟨f1, c1, v1⟩
    step as ⟨u2, e2⟩
    step with Glaze.from_i64_spec u2 (by rw [e2, ← g]; omega) as ⟨f2, c2, v2⟩
    step as ⟨f3, c3, v3⟩
    step as ⟨f4, c4, v4⟩
    step as ⟨f5, c5, v5⟩
    step as ⟨f6, c6, v6⟩
    exact ⟨_, rfl, o.bump f6 _ c6 (by rw [v6, v5, v4, v3, v1, v2, e1, e2, ← g, ← g, ‹fp up = _›, b3])⟩
  · intro it it' v e
    simp [relation.add_columns_loop1.body, e]

/-- The first bit, the count and the range of a group of bits. -/
def firstOf (k : ℕ) : ℕ := [0, 17, 80, 93, 106, 123, 140, 162, 182, 215][k]!
def countOf (k : ℕ) : ℕ := [17, 63, 13, 13, 17, 17, 22, 20, 33][k]!
def reachOf (n : relation.Numbers) (k : ℕ) : ℕ :=
  if k = 6 then (2 * n.n1.val).toNat else if k = 8 then (2 * n.slack.val).toNat else 2 ^ countOf k - 1
theorem reach_spec (n : relation.Numbers) (hn : 0 < n.n1.val ∧ n.n1.val < 2 ^ 32 ∧ 0 < n.slack.val ∧ n.slack.val < 2 ^ 32) (k : Usize) (hk : k.val < 9 ∧ k.val ≠ 1) :
    relation.reach n k ⦃ r => r.val = reachOf n k.val ∧ r.val < 2 ^ 40 ⦄ := by
  unfold relation.reach reachOf
  split
  · step as ⟨x, hx⟩
    have : (x.val : ℤ) = n.n1.val := by rw [hx, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
    step as ⟨y, hy⟩
    rw [if_pos (by assumption)]; omega
  · step as ⟨x, hx⟩
    have : (x.val : ℤ) = n.slack.val := by rw [hx, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
    step as ⟨y, hy⟩
    rw [if_neg (by omega), if_pos (by assumption)]; omega
  · rw [if_neg (by assumption), if_neg (by assumption)]
    step with group_spec k hk.1 as ⟨c, hc⟩
    have : ∀ j < 9, j ≠ 1 → countOf j ≤ 33 := by decide
    have b : c.val ≤ 33 := hc ▸ this _ hk.1 hk.2
    step as ⟨x, hx⟩
    have p : 2 ^ c.val ≤ 2 ^ 33 := Nat.pow_le_pow_right (by norm_num) b
    have : x.val = 2 ^ c.val := by rw [hx, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
    have := Nat.one_le_two_pow (n := c.val)
    step as ⟨y, hy⟩
    rw [countOf, ← hc]; omega
theorem add_range_spec (on : Slice Fp) (B : ℕ → F) (h : Has on.val 215 B) (n : relation.Numbers)
    (hn : 0 < n.n1.val ∧ n.n1.val < 2 ^ 32 ∧ 0 < n.slack.val ∧ n.slack.val < 2 ^ 32) (k : Usize) (hk : k.val < 9 ∧ k.val ≠ 1) (g : Fp) (hg : Canon g) :
    relation.add_range on n k g ⦃ r => Has r.val 215 (B + spreadOn (firstOf k.val) (countOf k.val) (reachOf n k.val) (fp g)) ⦄ := by
  unfold relation.add_range relation.add_range_loop
  step with group_spec k hk.1 as ⟨c, hc⟩
  have : ∀ j < 9, j ≠ 1 → countOf j ≤ 33 ∧ firstOf j + countOf j ≤ 215 := by decide
  obtain ⟨b1, b2⟩ := this _ hk.1 hk.2
  rw [spreadOn, show countOf k.val = c.val from hc.symm] at *
  refine bump_loop (fun v : Slice Fp => v.val) _ _ B _ _ _ on h ?_ ?_
  · intro i it it' v f hi e hv
    simp only [relation.add_range_loop.body, e, bind_tc_ok]
    step with first_bit_spec' k (by omega) as ⟨a, ha⟩
    have ha : a.val = firstOf k.val := ha
    step as ⟨p, hp⟩
    step with slice_at v p hv (by omega) as ⟨u, back, o⟩
    have := o.canon
    step with reach_spec n hn k hk as ⟨R, hR, hR'⟩
    step with weight_spec R i hR' (by omega) as ⟨x, hx⟩
    step as ⟨f1, c1, v1⟩
    step as ⟨f2, c2, v2⟩
    step as ⟨f3, c3, v3⟩
    exact ⟨_, rfl, by rw [← ha, ← hp]; exact o.bump f3 _ c3 (by rw [v3, v2, v1, hx, hR])⟩
  · intro it it' v e
    simp [relation.add_range_loop.body, e]
theorem back_spec (s : Usize) (hs : s.val < 32) (δ : U8) (hδ : δ.val < 32) :
    relation.back s δ ⦃ r => Canon r ∧ fp r = (((s.val + 32 - δ.val) % 32 : ℕ) : F) ⦄ := by
  unfold relation.back
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have : b.val = δ.val := by rw [hb]; simp
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨x, hx⟩
  step as ⟨r, cr, hr⟩
  exact ⟨cr, by rw [hr, hx, usize_cast_u64, hd, hc, ha, this]⟩

end Refine.GlazeJoined.Rel
