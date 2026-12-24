import Refine.GlazeJoined.Proof.Turn.Reflections
/-! # One reflection of a column -/
noncomputable section
namespace Refine.GlazeJoined.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze Glaze.Rotation

theorem low20 (x : I64) : (x &&& 1048575#i64).val = x.val % 2 ^ 20 := by
  have e : (x.bv &&& 1048575#64).toNat = x.bv.toNat % 2 ^ 20 := by rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 20
  show (x.bv &&& 1048575#64).toInt = x.bv.toInt % 2 ^ 20
  have := x.bv.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, e]
  split <;> split <;> omega
theorem up32 (x : I32) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; scalar_tac) (by simp; scalar_tac)
theorem down32 (x : I64) (h : |x.val| < 2 ^ 31) : (IScalar.cast .I32 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact bmod_small (k := 31) h
theorem mod32 (x : I64) : (IScalar.cast .I32 x).val % 2 ^ 20 = x.val % 2 ^ 20 := by
  rw [IScalar.cast_val_eq]
  show x.val.bmod (2 ^ 32) % _ = _
  simp only [Int.bmod]
  split <;> omega
theorem mul_abs_le {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem halves_spec (w : Slice I32) (tail : Slice I64) (u y : ℕ → ℤ) (hn : w.length ≤ 256) (hc : tail.length = w.length)
    (hw : ∀ i < w.length, (w.val[i]!).val = u i ∧ |u i| ≤ 2 ^ 29) (hz : ∀ i < w.length, ent tail.val i = y i ∧ |y i| ≤ 2 ^ 41) :
    glaze_joined.rotation.reflect_loop0 ⟨0#usize, w.len⟩ w 0#i64 0#i64 tail ⦃ a b => |a.val| ≤ 2 ^ 59 ∧ |b.val| ≤ 2 ^ 59 ∧
      a.val * 2 ^ 20 + b.val = ∑ i ∈ range w.length, u i * y i ⦄ := by
  unfold glaze_joined.rotation.reflect_loop0
  refine index_loop _ (fun k (s : I64 × I64) => |s.1.val| ≤ k * 2 ^ 51 ∧ |s.2.val| ≤ k * 2 ^ 51 ∧ s.1.val * 2 ^ 20 + s.2.val = ∑ i ∈ range k, u i * y i)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi' : i.val < w.length := hi
    obtain ⟨w1, w2⟩ := hw _ hi'
    obtain ⟨z1, z2⟩ := hz _ hi'
    have := abs_le.1 z2
    simp only [glaze_joined.rotation.reflect_loop0.body, e, bind_tc_ok, lift]
    step with slice_read w i hi' as ⟨x, ex⟩
    step with slice_read tail i (by have : tail.val.length = w.length := hc; omega) as ⟨c, ec⟩
    step as ⟨s, es⟩
    step with slice_read w i hi' as ⟨x', ex'⟩
    step with slice_read tail i (by have : tail.val.length = w.length := hc; omega) as ⟨c', ec'⟩
    have ec1 : c.val = y i.val := ec ▸ z1
    have ex1 : (IScalar.cast .I64 x).val = u i.val := by rw [up32, ex, w1]
    rw [shr_eq, ec1] at es
    have hi1 : (IScalar.cast .I64 (IScalar.cast .I32 s)).val = y i.val / 2 ^ 20 := by rw [up32, down32 _ (by rw [abs_lt]; omega), es]
    have lo1 : (IScalar.cast .I64 (IScalar.cast .I32 c') &&& 1048575#i64).val = y i.val % 2 ^ 20 := by rw [low20, up32, mod32, ec', ← ec, ec1]
    have p1 := abs_le.1 (mul_abs_le w2 (show |y i.val / 2 ^ 20| ≤ 2 ^ 22 by rw [abs_le]; omega))
    have p2 := abs_le.1 (mul_abs_le w2 (show |y i.val % 2 ^ 20| ≤ 2 ^ 22 by rw [abs_le]; omega))
    have := abs_le.1 h1
    have := abs_le.1 h2
    have q1 := wmul (IScalar.cast .I64 x) (IScalar.cast .I64 (IScalar.cast .I32 s)) (by rw [ex1, hi1, abs_lt]; omega)
    have q2 := wmul (IScalar.cast .I64 x') (IScalar.cast .I64 (IScalar.cast .I32 c') &&& 1048575#i64) (by rw [ex', ← ex, ex1, lo1, abs_lt]; omega)
    rw [ex1, hi1] at q1
    rw [lo1, show (IScalar.cast .I64 x').val = u i.val by rw [ex', ← ex, ex1]] at q2
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [wadd _ _ (by rw [q1, abs_lt]; omega), wadd _ _ (by rw [q2, abs_lt]; omega), q1, q2, sum_range_succ, ← h3, abs_le, abs_le]
    refine ⟨by omega, by omega, ?_⟩
    linear_combination (u i.val) * (Int.ediv_mul_add_emod (y i.val) (2 ^ 20))
  · rintro it it' ⟨a, b⟩ e ⟨h1, h2, h3⟩
    simp only [glaze_joined.rotation.reflect_loop0.body, e, bind_tc_ok]
    have : (w.len).val = w.length := rfl
    exact (spec_ok _).2 ⟨_, rfl, by dsimp only at h1 ⊢; omega, by dsimp only at h2 ⊢; omega, h3⟩

theorem move_spec (w : Slice I32) (tail : Slice I64) (u y : ℕ → ℤ) (α : ℤ) (a b : I64) (hc : tail.length = w.length)
    (hw : ∀ i < w.length, (w.val[i]!).val = u i ∧ |u i| ≤ 2 ^ 29) (hz : ∀ i < w.length, ent tail.val i = y i ∧ |y i| ≤ 2 ^ 41)
    (ha : a.val = α / 2 ^ 20) (hb : b.val = α % 2 ^ 20) (hα : |α| ≤ 2 ^ 39) :
    glaze_joined.rotation.reflect_loop1 ⟨0#usize, w.len⟩ w tail a b ⦃ c => c.length = w.length ∧
      ∀ i < w.length, ent c.val i = y i - roundedUp (α * u i) 20 ⦄ := by
  unfold glaze_joined.rotation.reflect_loop1
  refine index_loop _ (fun k (c : Slice I64) => c.val.length = w.length ∧ ∀ i < w.length, ent c.val i =
    if i < k then y i - roundedUp (α * u i) 20 else y i) _ _ _ _ (by simp) ⟨hc, fun i hi => by simpa using (hz i hi).1⟩ ?_ ?_
  · rintro i it it' c hi e ⟨h1, h2⟩
    have hi' : i.val < w.length := hi
    obtain ⟨w1, w2⟩ := hw _ hi'
    have := abs_le.1 (hz _ hi').2
    have := abs_le.1 hα
    have p1 := abs_le.1 (mul_abs_le (show |b.val| ≤ 2 ^ 20 by rw [abs_le]; omega) w2)
    have p2 := abs_le.1 (mul_abs_le (show |a.val| ≤ 2 ^ 20 by rw [abs_le]; omega) w2)
    simp only [glaze_joined.rotation.reflect_loop1.body, e, bind_tc_ok, lift]
    step with slice_read w i hi' as ⟨x, ex⟩
    have ex1 : (IScalar.cast .I64 x).val = u i.val := by rw [up32, ex, w1]
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [shl64 (by norm_num)] at e4 e5
    step as ⟨i6, e6⟩
    have q1 := wmul b (IScalar.cast .I64 x) (by rw [ex1, abs_lt]; omega)
    rw [ex1] at q1
    have q2 := wadd (core.num.I64.wrapping_mul b (IScalar.cast .I64 x)) i6 (by rw [q1, abs_lt]; omega)
    generalize core.num.I64.wrapping_add (core.num.I64.wrapping_mul b (IScalar.cast .I64 x)) i6 = i7 at q2 ⊢
    have q3 : ((IScalar.hcast .U64 i7).val : ℤ) = i7.val := by
      rw [IScalar.hcast_val_eq]
      show ((_ % 2 ^ 64 : ℤ).toNat : ℤ) = _
      omega
    step as ⟨p, ep, _⟩
    rw [Nat.shiftRight_eq_div_pow] at ep
    step with slice_read w i hi' as ⟨x', ex'⟩
    step as ⟨i14, e14⟩
    rw [shl64 (by norm_num)] at e14
    step with slice_read c i (by omega) as ⟨v, ev⟩
    have ev' : v.val = y i.val := by rw [ev]; exact (h2 _ hi').trans (if_neg (lt_irrefl _))
    step as ⟨s, es⟩
    refine ⟨_, rfl, by rw [es]; simpa using h1, fun j hj => ?_⟩
    rw [es, ent, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst j
      have q4 := wmul a (IScalar.cast .I64 x') (by rw [ex', ← ex, ex1, abs_lt]; omega)
      rw [show (IScalar.cast .I64 x').val = u i.val by rw [ex', ← ex, ex1]] at q4
      have q5 := to64 p (by omega)
      have q6 := wadd _ (UScalar.hcast .I64 p) (by rw [q4, q5, abs_lt]; omega)
      have q7 := wsub _ i14 (by rw [q6, q4, q5, abs_lt]; omega)
      have k : α * u i.val = a.val * u i.val * 2 ^ 20 + b.val * u i.val := by
        rw [ha, hb]; linear_combination -(u i.val) * (Int.ediv_mul_add_emod α (2 ^ 20))
      rw [if_pos (Nat.lt_succ_self _), wsub _ _ (by rw [q7, q6, q4, q5, abs_lt]; omega), q7, q6, q4, q5, ev', roundedUp, k]
      omega
    · exact (h2 j hj).trans (if_congr (by omega) rfl rfl)
  · rintro it it' c e ⟨h1, h2⟩
    simp only [glaze_joined.rotation.reflect_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => (h2 i hi).trans (if_pos hi)⟩

/-- The words of a coarse vector v. -/
structure Coarse (x : I64 × alloc.vec.Vec I32 × I128) (v : List ℤ) : Prop where
  (length : v.length = x.2.1.val.length + 1) (first : x.1.val = v[0]! ∧ (2 : ℤ) ^ 23 ≤ |v[0]!|) (square : x.2.2.val = sq v ∧ sq v ≤ 2 ^ 69)
  (rest : ∀ i < x.2.1.val.length, (x.2.1.val[i]!).val = v[i + 1]! ∧ |v[i + 1]!| ≤ 2 ^ 29)
theorem reflect_spec (x : I64 × alloc.vec.Vec I32 × I128) (v : List ℤ) (h : Coarse x v) (t : ℕ) (hl : t + v.length = 257) (z : ℕ → ℤ)
    (hq : sq257 z ≤ 2 ^ 81) (col : Slice I64) (hc : col.val.length = v.length) (hz : ∀ i < v.length, ent col.val i = z (t + i)) :
    glaze_joined.rotation.reflect x.1 x.2.1.deref x.2.2 col ⦃ c => c.val.length = v.length ∧ ∀ i < v.length, ent c.val i = reflect 20 v t z (t + i) ⦄ := by
  obtain ⟨first, w0, q⟩ := x
  obtain ⟨h1, ⟨h2, h2'⟩, ⟨h3, h3'⟩, h4⟩ := h
  dsimp only at h1 h2 h3 h4 ⊢
  rw [← deref_val] at h1 h4
  generalize w0.deref = w at *
  obtain ⟨-, co⟩ := coefficient_le 20 v t z (by omega)
  have bd := abs_le.1 (abs_of_sq (b := 2 ^ 75) (by norm_num) ((dot_le v t v.length z hl le_rfl).trans
    ((mul_le_mul h3' hq (sq257_nonneg z) (by norm_num)).trans (by norm_num))))
  have e0 := abs_of_sq (b := 2 ^ 35) (by norm_num) ((entry_le v 0).trans (h3'.trans (by norm_num)))
  have q0 : 0 < sq v := by have := entry_le v 0; nlinarith [sq_abs v[0]!]
  have z0 := entry_abs hq (show t < 257 by omega)
  simp only [reflect]
  generalize hD : ∑ i ∈ range v.length, v[i]! * z (t + i) = D at *
  generalize hα : (2 * D * 2 ^ 20).tdiv (sq v) = α at *
  have a0 : |α * v[0]!| ≤ 2 ^ 62 := abs_of_sq (by norm_num) ((co 0).trans (by omega))
  have aa : |α| ≤ 2 ^ 39 := by rw [abs_mul] at a0; nlinarith [abs_nonneg α]
  unfold glaze_joined.rotation.reflect
  step with core.slice.Slice.split_at_mut.spec col 1#usize (by simp; omega) as ⟨hd, tl, back, l1, l2, s1, s2, s3⟩
  have lt : tl.val.length = w.val.length := by rw [s2]; simp; omega
  step as ⟨tail, back', t1, t2, t3⟩
  have et : tail.val = tl.val := by rw [t1]; simp [List.slice, ← lt]
  have ht : ∀ i < w.length, ent tail.val i = z (t + (i + 1)) ∧ |z (t + (i + 1))| ≤ 2 ^ 41 := fun i hi => by
    have : i < w.val.length := hi
    exact ⟨by rw [← hz _ (by omega), et, s2]; simp [ent], entry_abs hq (by omega)⟩
  step with halves_spec w tail (fun i => v[i + 1]!) _ (by have : w.length = w.val.length := rfl; omega) ((congrArg List.length et).trans lt) h4 ht as ⟨hi, lo, b1, b2, b3⟩
  have := abs_le.1 b1
  have := abs_le.1 b2
  simp only [lift, bind_tc_ok]
  step with slice_read hd 0#usize (by rw [s1]; simp; omega) as ⟨u, eu⟩
  have eu' : u.val = z t := by rw [eu, s1, ← Nat.add_zero t, ← hz 0 (by omega)]; simp [ent, List.getElem!_eq_getElem?_getD]
  have p5 : (IScalar.cast .I128 first).val * (IScalar.cast .I128 u).val = v[0]! * z t := by rw [wide, wide, h2, eu']
  have := abs_le.1 (mul_abs_le e0 z0)
  step as ⟨i5, e5⟩
  step as ⟨i7, e7⟩
  rw [wide, shl128 (by rw [abs_lt]; omega)] at e7
  step as ⟨i8, e8⟩
  have wl := wide lo
  step as ⟨d, ed⟩
  have ed' : d.val = D := by
    rw [← hD, h1, sum_range_succ', ed, e8, e5, p5, e7, wl]
    have : (w.length) = w.val.length := rfl
    rw [← this, ← b3]; ring_nf
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  rw [shl128 (by rw [abs_lt]; omega)] at e11
  step as ⟨i12, e12⟩
  have e12' : i12.val = α := by rw [e12, e11, e10, ed', h3, hα]
  have ea : (IScalar.cast .I64 i12).val = α := by rw [IScalar.cast_val_eq, e12']; exact small64 (aa.trans_lt (by norm_num))
  generalize IScalar.cast .I64 i12 = al at ea ⊢
  have p13 : al.val * first.val = α * v[0]! := by rw [ea, h2]
  have := abs_le.1 a0
  have := abs_le.1 z0
  have := abs_le.1 aa
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  rw [shl64 (by norm_num)] at e14
  step as ⟨i15, e15⟩
  step as ⟨i16, e16⟩
  rw [shr_eq] at e16
  step with slice_read hd 0#usize (by rw [s1]; simp; omega) as ⟨u', eu2⟩
  rw [← eu] at eu2
  subst eu2
  step as ⟨i18, e18⟩
  step as ⟨hd', e19⟩
  step as ⟨i19, e20⟩
  rw [shr_eq] at e20
  step with move_spec w tail (fun i => v[i + 1]!) _ α (IScalar.cast .I64 (IScalar.cast .I32 i19)) (al &&& 1048575#i64) ((congrArg List.length et).trans lt) h4 ht
    (by rw [up32, down32 _ (by rw [abs_lt]; omega), e20, ea]) (by rw [low20, ea]) aa as ⟨c, c1, c2⟩
  have lc : c.val.length = w.val.length := c1
  have eb : (back' c).val = c.val := by rw [t3, List.setSlice!]; simp [lc, lt]
  have lh : hd'.val = [i18] := by
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 (show hd.val.length = 1 from l1)
    rw [e19, Slice.set_val_eq, hy]; rfl
  rw [(s3 hd' (back' c) (by rw [Slice.length, lh]; rfl) (by rw [Slice.length, eb, lc, ← lt]; exact l2)).1, lh, eb]
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [if_pos (by omega), Nat.add_sub_cancel_left]
  cases i with
  | zero => show i18.val = _; rw [e18, eu', e16, e15, e13, p13, e14]; rfl
  | succ i => exact c2 i (by have : w.length = w.val.length := rfl; omega)

end Refine.GlazeJoined.Turn
