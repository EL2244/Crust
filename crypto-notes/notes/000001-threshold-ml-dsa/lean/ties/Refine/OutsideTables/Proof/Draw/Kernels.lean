import Refine.OutsideTables.Statement.Draw
import Refine.Frazil.Proof.Draw
import Refine.Frazil.Proof.Sources
/-! # The loops on words -/
noncomputable section
namespace Refine.OutsideTables.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.forms (Both)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P Fp room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Roots (sget vget vmut rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open Refine.Frazil (Source Seeded Serves IsModulus WeighsG residues planes inSlot deg ringBits)
open Refine.Frazil.Draw (nth Near WordsAt Ahead inP wadd64 wmul64 wadd128 wmul128 nats_ext map_at sset)
open Refine.Frazil.Draw.Add (nth_eq nth_get nth_lt nth_set nth_take nth_drop from_mut slice_to)
open Refine.Frazil.Sources (D whole)

/-! ## Windows -/
section
variable {T : Type} [Inhabited T]
/-- The list after a window of it is written back. -/
theorem back_get {l r : List T} {a n : ℕ} (hr : r.length = n) (h : a + n ≤ l.length) (j : ℕ) :
    (l.setSlice! a ((l.drop a).setSlice! 0 r))[j]! = if a ≤ j ∧ j < a + n then r[j - a]! else l[j]! := by
  have e : ((l.drop a).setSlice! 0 r).length = l.length - a := by simp
  split
  · rename_i c
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), Nat.sub_zero]
  · by_cases d : j < a
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ d]
    · by_cases g : j < l.length
      · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), List.getElem!_setSlice!_suffix _ _ _ _ (by omega), List.getElem!_drop,
          show a + (j - a) = j by omega]
      · rw [getElem!_neg _ j (by simpa using g), getElem!_neg l j g]
omit [Inhabited T] in
theorem slice_from_mut (v : Slice T) (i : Usize) (h : i.val ≤ v.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨i⟩ ⦃ s back =>
      s.val = v.val.drop i.val ∧ ∀ s', (back s').val = v.val.setSlice! i.val s'.val ⦄ := by
  have : i.val ≤ v.length := h
  step as ⟨s, back, h1, h2, h3⟩
  exact ⟨h1, h3⟩
omit [Inhabited T] in
theorem slice_to_mut (v : Slice T) (i : Usize) (h : i.val ≤ v.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨i⟩ ⦃ s back =>
      s.val = v.val.take i.val ∧ ∀ s', (back s').val = v.val.setSlice! 0 s'.val ⦄ := by
  have : i.val ≤ v.length := h
  step as ⟨s, back, h1, h2, h3⟩
  exact ⟨by rw [h1]; simp [List.slice], h3⟩
omit [Inhabited T] in
theorem vec_to_mut (v : alloc.vec.Vec T) (i : Usize) (h : i.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨i⟩ ⦃ s back =>
      s.val = v.val.take i.val ∧ ∀ s', (back s').val = v.val.setSlice! 0 s'.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  have : i.val ≤ v.slice.length := h
  step as ⟨s, h1, h2, h3⟩
  exact ⟨h1.trans (by show List.slice 0 i.val v.val = _; simp [List.slice]), h3⟩
omit [Inhabited T] in
theorem vec_from (v : alloc.vec.Vec T) (i : Usize) (h : i.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨i⟩ ⦃ s => s.val = v.val.drop i.val ⦄ := by
  unfold alloc.vec.Vec.index
  have : i.val ≤ v.slice.length := h
  step as ⟨s, h1⟩
  exact h1
omit [Inhabited T] in
theorem slice_from (v : Slice T) (i : Usize) (h : i.val ≤ v.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨i⟩ ⦃ s => s.val = v.val.drop i.val ⦄ := by
  have : i.val ≤ v.length := h
  step as ⟨s, h1⟩
  exact h1
omit [Inhabited T] in
theorem split_at_spec (v : Slice T) (i : Usize) (h : i.val ≤ v.val.length) :
    core.slice.Slice.split_at v i ⦃ a b => a.val = v.val.take i.val ∧ b.val = v.val.drop i.val ⦄ := by
  have : i.val ≤ v.length := h
  step as ⟨a, b, h1, h2, h3, h4⟩
  exact ⟨h3, h4⟩
end
theorem nth_window {ty : UScalarTy} {l r : List (UScalar ty)} {a n : ℕ} (hr : r.length = n) (h : a + n ≤ l.length) (j : ℕ) :
    nth (l.setSlice! a ((l.drop a).setSlice! 0 r)) j = if a ≤ j ∧ j < a + n then nth r (j - a) else nth l j := by
  rw [nth_eq, back_get hr h]; split <;> rw [nth_eq]
theorem lend {T : Type} (v : alloc.vec.Vec T) : lift (alloc.vec.Vec.deref_mut v) = ok (v.slice, alloc.vec.Vec.mk) := rfl
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem multiple_eq (a b : Usize) : core.num.Usize.is_multiple_of a b = ok (decide (a.val % b.val = 0)) := by
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]; rfl
theorem span_spec (W : Words64) : draw.SPAN ⦃ r => r.val = 2 ^ 14 ⦄ := by
  unfold draw.SPAN draw.LONG
  have hb : System.Platform.numBits = 64 := W
  step as ⟨r, hr⟩
  rw [hr]; simp [Usize.size, Usize.numBits, UScalarTy.numBits, hb]

/-! ## Loops -/
theorem widen_spec (x : Slice U32) : draw.widen x ⦃ r => nats r.val = nats x.val ⦄ := by
  unfold draw.widen draw.widen_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun out ⟨_, ol⟩ => ?_
  refine spec_mono (rewrite_loop _ (fun j v => v.val = (x.val[j]!).val) _ out ol ?_ ?_) fun r ⟨l, p⟩ => nats_ext (by simpa using l) fun j hj => ?_
  · rintro i it it' y hi nx l -
    have hi' : i.val < x.val.length := by simpa using hi
    simp only [draw.widen_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget x i hi', vmut y i (by omega), lift]
    exact (spec_ok _).2 ⟨_, by scalar_tac, rfl⟩
  · rintro it it' y nx
    simp only [draw.widen_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · have hj' : j < x.val.length := by simpa [l] using hj
    rw [nth, nats_at, p j (by simpa using hj'), nats_at]

theorem scale_spec {x : frazil.draw.Modulus} (h : IsModulus x P) (a c : U64) :
    draw.scale x a c ⦃ s => s.val = scaled (2 ^ 22) ((((a.val % P : ℕ) : ZMod P), ((c.val % P : ℕ) : ZMod P))) ⦄ := by
  unfold draw.scale
  have hr := h.range
  have la : a.val < 2 ^ 64 := a.hBounds
  have lc : c.val < 2 ^ 64 := c.hBounds
  simp only [lift, bind_tc_ok]
  refine spec_bind (Frazil.Draw.divide_spec h _ (by rw [U64.cast_U128_val_eq]; omega)) ?_
  rintro ⟨_, v⟩ ⟨-, hv⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Frazil.Draw.divide_spec h _ (by rw [U64.cast_U128_val_eq]; omega)) ?_
  rintro ⟨_, w⟩ ⟨-, hw⟩
  rw [U64.cast_U128_val_eq] at hv hw
  have lv : v.val < P := hv ▸ Nat.mod_lt _ (by omega)
  have lw : w.val < P := hw ▸ Nat.mod_lt _ (by omega)
  have c22 : frazil.profile.CIRCLE.val = 22 := by simp [frazil.profile.CIRCLE]
  simp only [Std.uncurry_apply_pair]
  step as ⟨i3, e3, _⟩
  have e3 : i3.val = v.val * 2 ^ 22 := by
    rw [e3, U64.cast_U128_val_eq, c22, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega)
  have e : (core.num.U128.wrapping_add i3 (UScalar.cast .U128 w)).val = v.val * 2 ^ 22 + w.val := by
    rw [wadd128 _ _ (by rw [e3, U64.cast_U128_val_eq]; omega), e3, U64.cast_U128_val_eq]
  refine spec_bind (Frazil.Draw.divide_spec h _ (by omega)) ?_
  rintro ⟨s, _⟩ ⟨hs, -⟩
  simp only [Std.uncurry_apply_pair, spec_ok]
  have le : s.val ≤ 2 ^ 22 := by
    rw [hs, e]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega), hs, e, scaled, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod,
    Nat.mod_mod, ← hv, ← hw, Nat.mul_comm]

theorem add_row_spec (sums x : Slice U64) (row : Usize) (h : x.val.length * (row.val + 1) ≤ sums.val.length) :
    draw.add_row sums row x ⦃ r => r.val.length = sums.val.length ∧ ∀ j, D (nth r.val j) = D (nth sums.val j) +
      if x.val.length * row.val ≤ j ∧ j < x.val.length * row.val + x.val.length then D (nth x.val (j - x.val.length * row.val)) else 0 ⦄ := by
  have := sums.property
  rw [Nat.mul_succ] at h
  unfold draw.add_row draw.add_row_loop
  step as ⟨a, ha⟩
  simp only [Slice.len_val, Slice.length] at ha
  refine spec_bind (slice_from_mut sums a (by omega)) fun ⟨s, back⟩ ⟨s1, s2⟩ => ?_
  refine spec_bind (slice_to_mut s x.len (by rw [s1]; simp; omega)) fun ⟨u, back'⟩ ⟨u1, u2⟩ => ?_
  have ul : u.val.length = x.val.length := by rw [u1, s1]; simp; omega
  refine spec_bind (each_loop _ (fun j (v : U64) => D v.val = D (nth u.val j) + D (nth x.val j)) _ u (by simp [ul]) ?_ ?_)
    fun r ⟨l, p, _⟩ => (spec_ok _).2 ?_
  · rintro i it it' y hi nx l e
    have hi : i.val < x.val.length := by simpa using hi
    simp only [draw.add_row_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), sget x i hi, lift, e, sset y i _ (by omega)]
    exact (spec_ok _).2 ⟨_, by rw [UScalar.val_xor, D, Proof.digits_xor, nth_eq, nth_eq], rfl⟩
  · rintro it it' y nx
    simp only [draw.add_row_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  rw [s2, u2, s1, ← ha]
  refine ⟨by simp, fun j => ?_⟩
  rw [nth_window (l.trans ul) (by omega)]
  split
  · rename_i c
    have := p (j - a.val) (by simp; omega)
    rw [← nth_eq] at this
    rw [this, u1, nth_take _ (by simp; omega), s1, nth_drop, show a.val + (j - a.val) = j by omega]
  · rw [add_zero]

theorem rounded_lt {v : ℕ} (h : v < 2 ^ 17) : (2 * P * v + 2 ^ 17) / (2 * 2 ^ 17) < 2 ^ 49 := by norm_num [P, q]; omega
theorem add_rounded_spec (sums : Slice U128) (x : Array U32 256#usize) (n : Usize) (w : Array U64 256#usize) (hn : n.val = 17)
    (hl : sums.val.length = 256) (hw : ∀ i < 256, nth w.val i < 2 ^ 49) (hb : ∀ i < 256, nth sums.val i < 2 ^ 127) :
    draw.add_rounded sums x n w ⦃ r => r.val.length = 256 ∧ ∀ i < 256,
      nth r.val i = nth sums.val i + near P (nth x.val i : ZMod (2 ^ 17)) * nth w.val i ⦄ := by
  unfold draw.add_rounded draw.add_rounded_loop
  refine spec_bind (mask_spec n (by omega)) fun mask hm => ?_
  rw [hn] at hm
  obtain ⟨p, ep, hp⟩ := spec_imp_exists inP.1
  refine spec_mono (each_loop _ (fun i (v : U128) => v.val = nth sums.val i + near P (nth x.val i : ZMod (2 ^ 17)) * nth w.val i) _ sums
    (by simp [hl]) ?_ ?_) fun r ⟨l, q, _⟩ => ⟨l.trans hl, fun i hi => by rw [nth_eq]; exact q i hi⟩
  · rintro i it it' y hi nx l e
    have hi : i.val < 256 := hi
    have b1 := hb _ hi
    have b2 := hw _ hi
    simp only [nth_eq] at b1 b2 ⊢
    simp only [draw.add_rounded_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget x i (by simpa using hi), aget w i (by simpa using hi),
      sget y i (by omega), lift, ep, e]
    have e1 := Frazil.Draw.low_bits x.val[i.val]! mask hm
    generalize UScalar.cast .U64 x.val[i.val]! &&& mask = r at e1 ⊢
    have er : (p &&& mask).val = P % 2 ^ 17 := by rw [Rust.Scalar.and_low hm, hp]
    generalize p &&& mask = rest at er
    have lr : rest.val < 2 ^ 17 := er ▸ Nat.mod_lt _ (by norm_num)
    have l1 : r.val < 2 ^ 17 := e1 ▸ Nat.mod_lt _ (by norm_num)
    have p1 : r.val * rest.val < 2 ^ 17 * 2 ^ 17 := Nat.mul_lt_mul'' l1 lr
    step as ⟨i4, e4⟩
    step as ⟨i5, e5, _⟩
    have e5' : i5.val = 2 ^ 16 := by rw [e5, e4, hn]; simp [U64.size, U64.numBits]
    step as ⟨i7, e7, _⟩
    rw [wadd64 _ _ (by rw [wmul64 _ _ (by omega)]; omega), wmul64 _ _ (by omega), hn, Nat.shiftRight_eq_div_pow, e5'] at e7
    step as ⟨i9, e9, _⟩
    rw [hp, hn, Nat.shiftRight_eq_div_pow] at e9
    have l9 : i9.val < 2 ^ 32 := by rw [e9]; norm_num [P, q]
    have p2 : r.val * i9.val < 2 ^ 17 * 2 ^ 32 := Nat.mul_lt_mul'' l1 l9
    have piece : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul r i9) i7).val = near P ((x.val[i.val]!).val : ZMod (2 ^ 17)) := by
      rw [wadd64 _ _ (by rw [wmul64 _ _ (by omega)]; omega), wmul64 _ _ (by omega), near, ZMod.val_natCast, Frazil.Draw.rounded, e7, e9,
        e1, er, Nat.mul_comm]
    have small : near P ((x.val[i.val]!).val : ZMod (2 ^ 17)) < 2 ^ 49 := rounded_lt (ZMod.val_lt _)
    have p3 := Nat.mul_lt_mul'' small b2
    rw [sset y i _ (by omega), bind_tc_ok]
    exact (spec_ok _).2 ⟨_, by rw [Frazil.Draw.add_mul128 _ _ _ (by rw [piece]; omega), piece], rfl⟩
  · rintro it it' y nx
    simp only [draw.add_rounded_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

theorem split_spec (words : Slice U64) (x : Array U32 256#usize) (h : words.val.length = 128) :
    draw.split words x ⦃ r => ∀ i < 256, nth r.val i = nth words.val (i / 2) / 2 ^ (32 * (i % 2)) % 2 ^ 32 ⦄ := by
  unfold draw.split draw.split_loop
  refine index_loop _ (fun k (r : Array U32 256#usize) => ∀ i < 2 * k, nth r.val i = nth words.val (i / 2) / 2 ^ (32 * (i % 2)) % 2 ^ 32)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' y hk nx q
    have hk : k.val < 128 := hk
    have big := usize_big
    simp only [draw.split_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget words k (by omega), lift]
    step as ⟨s, hs⟩
    step as ⟨a, ha⟩
    step as ⟨y1, h1⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨y2, h2⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    have yl : y.val.length = 256 := y.property
    rw [h2, h1, Array.set_val_eq, Array.set_val_eq, nth_set (by simp; omega), nth_set (by omega)]
    split
    · rw [UScalar.cast_val_eq, hs, Nat.shiftRight_eq_div_pow, show i / 2 = k.val by omega, show i % 2 = 1 by omega, nth_eq]; rfl
    · split
      · rw [UScalar.cast_val_eq, show i / 2 = k.val by omega, show i % 2 = 0 by omega, nth_eq]; simp
      · exact q i (by omega)
  · rintro it it' y nx q
    simp only [draw.split_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩

theorem weigh_row_spec (row : Slice U64) (w : seed_engine.k.K) (out : Slice seed_engine.k.K) (h : 4 * out.val.length ≤ row.val.length) :
    draw.weigh_row row w out ⦃ r => r.val.length = out.val.length ∧ ∀ i < out.val.length,
      elK r.val[i]! = elK out.val[i]! + whole (fun t => D (nth row.val (4 * i + t))) * elK w ⦄ := by
  have := row.property
  unfold draw.weigh_row draw.weigh_row_loop
  refine spec_mono (each_loop _ (fun i (v : seed_engine.k.K) => elK v = elK out.val[i]! + whole (fun t => D (nth row.val (4 * i + t))) * elK w) _ out
    (by simp) ?_ ?_) fun r ⟨l, q, _⟩ => ⟨l, fun i hi => q i (by simpa using hi)⟩
  · rintro i it it' y hi nx l e
    have hi : i.val < out.val.length := by simpa using hi
    simp only [draw.weigh_row_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    refine spec_bind (slice_from row a (by omega)) fun x hx => ?_
    have xl : 4 ≤ x.val.length := by rw [hx]; simp; omega
    rw [sget y i (by omega), bind_tc_ok, sget x _ (by simp; omega), bind_tc_ok, sget x _ (by simp; omega), bind_tc_ok, sget x _ (by simp; omega),
      bind_tc_ok, sget x _ (by simp; omega), bind_tc_ok]
    refine spec_bind (Proof.timesK_spec _ _) fun k1 e1 => spec_bind (Proof.plusK_spec _ _) fun k2 e2 => ?_
    rw [sset y i _ (by omega), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, ?_, rfl⟩
    have ex (t : ℕ) : nth row.val (4 * i.val + t) = (x.val[t]!).val := by rw [← ha, ← nth_drop, ← hx, nth_eq]
    rw [e2, e1, e, Frazil.Sources.elK_four, whole, whole, ex, ex, ex, ex]
    simp
  · rintro it it' y nx
    simp only [draw.weigh_row_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

end Refine.OutsideTables.Proof.Draw
