import Refine.GlazeSamples.Statement.Weigh
import Refine.GlazeSamples.Proof.Extension
import Refine.GlazeSamples.Proof.Tags.Base
/-! # Elements of K, lists of them, and sums of products -/
noncomputable section
namespace Refine.GlazeSamples.Score.Weighing
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_from_i64 fp_reduce fp_value fp_zero fp_one)
open _root_.Refine.GlazeSamples.Tags (All all_replicate sec_new sec_deref sec_mut room)
set_option maxRecDepth 4000
set_option exponentiation.threshold 400

theorem zn {Z : Type} (i : zeroize.Zeroize Z) (x : Z) : zeroize.Zeroizing.new i x = ok ⟨x⟩ := rfl
theorem zd {Z : Type} (i : zeroize.Zeroize Z) (x) : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
theorem zm {Z : Type} (i : zeroize.Zeroize Z) (x) : zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem word_lt {a : U64} {x : F} (h : Word a x) : a.val < 2 ^ 44 := (Eq.trans_lt h x.val_lt).trans (by decide)
theorem word_cast {a : U64} {x : F} (h : Word a x) : (a.val : F) = x := by rw [h]; exact ZMod.natCast_zmod_val x
theorem _root_.Refine.GlazeSamples.IsE.to {a x y} (h : IsE a x) (e : x = y) : IsE a y := e ▸ h
theorem dv {T} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp
theorem isK_congr {a u v} (h : IsK a u) (e : ∀ d, v d = u d) : IsK a v := funext e ▸ h
theorem cell {a : field.K} {x} (h : IsE a x) (c : Usize) (hc : c.val < 5) : Array.index_usize a c ⦃ r => Word r (x.coords ⟨c.val, hc⟩) ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, ← getElem!_pos a.val c.val (by simpa using hc)]; exact h ⟨c.val, hc⟩

/-! ## Lists -/
section
variable {l : List field.K} {n : ℕ} {f g : ℕ → Kq}
theorem _root_.Refine.GlazeSamples.Score.AreE.all (h : AreE l n f) : All l n fun i a => IsE a (f i) := h
theorem _root_.Refine.GlazeSamples.Score.AreE.congr (h : AreE l n f) (e : ∀ i < n, f i = g i) : AreE l n g := ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem _root_.Refine.GlazeSamples.Score.AreE.set (h : AreE l n f) (j : ℕ) {a x} (ha : IsE a x) : AreE (l.set j a) n (Function.update f j x) :=
  h.all.set (P' := fun i a => IsE a (Function.update f j x i)) (by simpa using ha) fun i _ ne y hy => by rwa [Function.update_of_ne ne]
theorem _root_.Refine.GlazeSamples.Score.AreE.part (h : AreE l n f) {a b : ℕ} (hb : b ≤ n) : AreE (l.slice a b) (b - a) fun i => f (a + i) := h.all.slice hb
theorem idx {s : Slice field.K} (h : AreE s.val n f) (i : Usize) (j : ℕ) (e : i.val = j) (hj : j < n) : Slice.index_usize s i ⦃ r => IsE r (f j) ⦄ := by
  have := h.1; subst e
  exact spec_mono (Slice.index_usize_spec s i (by show _ < s.val.length; omega)) fun r hr => hr ▸ h.2 _ _
theorem vidx {s : alloc.vec.Vec field.K} (h : AreE s.val n f) (i : Usize) (j : ℕ) (e : i.val = j) (hj : j < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.K) s i ⦃ r => IsE r (f j) ⦄ := by
  have := h.1; subst e; rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec s i (by show _ < s.val.length; omega)) fun r hr => hr ▸ h.2 _ _
theorem aidx {N} {s : Std.Array field.K N} (h : AreE s.val n f) (i : Usize) (j : ℕ) (e : i.val = j) (hj : j < n) : Array.index_usize s i ⦃ r => IsE r (f j) ⦄ := by
  have := h.1; subst e
  exact spec_mono (Array.index_usize_spec s i (by show _ < s.val.length; omega)) fun r hr => hr ▸ h.2 _ _
theorem upd {N} {s : Std.Array field.K N} (h : AreE s.val n f) (i : Usize) (j : ℕ) (e : i.val = j) (hj : j < n) {a x} (ha : IsE a x) :
    Array.update s i a ⦃ r => AreE r.val n (Function.update f j x) ⦄ := by
  have := h.1; subst e
  exact spec_mono (Array.update_spec s i a (by show _ < s.val.length; omega)) fun r hr => by rw [hr, Array.set_val_eq]; exact h.set _ ha
theorem mid {s : Slice field.K} (h : AreE s.val n f) (a b : Usize) (x m : ℕ) (ea : a.val = x) (eb : b.val = x + m) (hn : x + m ≤ n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice field.K) s ⟨a, b⟩ ⦃ r => AreE r.val m fun i => f (x + i) ⦄ := by
  have := h.1
  step as ⟨r, hr, _⟩
  have := h.part (a := x) hn
  rw [show x + m - x = m by omega] at this
  rwa [hr, ea, eb]
theorem front {s : Slice field.K} (h : AreE s.val n f) (b : Usize) (m : ℕ) (eb : b.val = m) (hn : m ≤ n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice field.K) s ⟨b⟩ ⦃ r => AreE r.val m f ⦄ := by
  have := h.1
  step as ⟨r, hr, _⟩
  have := h.part (a := 0) hn
  simp only [Nat.sub_zero, zero_add] at this
  rwa [hr, eb]
theorem back {s : Slice field.K} (h : AreE s.val n f) (a : Usize) (x m : ℕ) (ea : a.val = x) (hn : x + m = n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice field.K) s ⟨a⟩ ⦃ r => AreE r.val m fun i => f (x + i) ⦄ := by
  have := h.1
  step as ⟨r, hr, _⟩
  have q := h.part (a := x) (b := n) le_rfl
  rw [show n - x = m by omega, List.slice, List.take_of_length_le (by simp; omega)] at q
  rwa [hr, ea]
theorem vback {s : alloc.vec.Vec field.K} (h : AreE s.val n f) (a : Usize) (x m : ℕ) (ea : a.val = x) (hn : x + m = n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice field.K) s ⟨a⟩ ⦃ r => AreE r.val m fun i => f (x + i) ⦄ := by
  have := h.1
  step as ⟨r, hr, _⟩
  have q := h.part (a := x) (b := n) le_rfl
  rw [show n - x = m by omega, List.slice, List.take_of_length_le (by simp; omega)] at q
  rwa [hr, ea]
end

/-! ## The calls on elements -/
section
variable [Q : Quintic.Laws] {a b : field.K} {x y : Kq}
theorem e_zero : IsE field.K.ZERO 0 := by rw [IsE, Kq.coords_zero]; exact Q.zero
theorem zeros (n) : AreE (List.replicate n field.K.ZERO) n fun _ => 0 := all_replicate (P := fun _ a => IsE a 0) fun _ _ => e_zero
theorem e_add (ha : IsE a x) (hb : IsE b y) : field.K.Insts.CoreOpsArithAddKK.add a b ⦃ r => IsE r (x + y) ⦄ := by
  simp only [IsE, Kq.coords_add]; exact Q.add ha hb
theorem e_sub (ha : IsE a x) (hb : IsE b y) : field.K.Insts.CoreOpsArithSubKK.sub a b ⦃ r => IsE r (x - y) ⦄ := by
  simp only [IsE, Kq.coords_sub]; exact Q.sub ha hb
theorem e_neg (ha : IsE a x) : field.K.Insts.CoreOpsArithNegK.neg a ⦃ r => IsE r (-x) ⦄ := by simp only [IsE, Kq.coords_neg]; exact Q.neg ha
theorem e_scale {w u} (ha : IsE a x) (hw : Word w u) : a.scale w ⦃ r => IsE r (x * inK u) ⦄ := by
  have : (x * inK u).coords = fun i => x.coords i * u := by
    rw [mul_comm, inK, ← Algebra.smul_def, Kq.coords_smul]; funext i; exact mul_comm _ _
  simp only [IsE, this]; exact Q.scale ha hw
theorem e_of {w u} (hw : Word w u) : field.K.of w ⦃ r => IsE r (inK u) ⦄ := by simp only [IsE, inK, Kq.coords_lift]; exact Q.of hw
theorem e_times (ha : IsE a x) (w : I64) (v : ℤ) (e : w.val = v) : relation.weigh.times a w ⦃ r => IsE r (x * v) ⦄ := by
  unfold relation.weigh.times
  exact spec_bind (fp_from_i64 w) fun f hf => spec_mono (e_scale ha hf) fun r hr => hr.to (by rw [e, inK, map_intCast])
end

theorem coefficient_spec {a b x y} (ha : IsE a x) (hb : IsE b y) (e : Usize) (he : e.val < 5) :
    field.coefficient a b e ⦃ r => Word r ((x * y).coords ⟨e.val, he⟩) ⦄ := by
  let t (i : ℕ) : F := if h : i < 5 then (if (⟨i, h⟩ : Fin 5) ≤ ⟨e.val, he⟩ then 1 else 2) * x.coords ⟨i, h⟩ * y.coords (⟨e.val, he⟩ - ⟨i, h⟩) else 0
  unfold field.coefficient field.coefficient_loop
  refine spec_bind (index_loop _ (fun j (s : U128) => s.val ≤ j * 2 ^ 89 ∧ (s.val : F) = ∑ i ∈ range j, t i) (fun s => s.val < 2 ^ 100 ∧ (s.val : F) = ∑ i ∈ range 5, t i)
    _ _ _ (by simp) (by simp) ?_ ?_) fun s ⟨s1, s2⟩ => spec_mono (Refine.Moulin.fp_reduce_wide_spec s s1) fun r hr => ?_
  · intro i it it' s hi en ⟨s1, s2⟩
    have hi : i.val < 5 := hi
    simp only [field.coefficient_loop.body, en, bind_tc_ok]
    refine spec_bind (cell ha i hi) fun f hf => ?_
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
    have v3 : i3.val = (e.val + 5 - i.val) % 5 := by scalar_tac
    refine spec_bind (cell hb i3 (by omega)) fun g hg => ?_
    rw [show (⟨i3.val, by omega⟩ : Fin 5) = ⟨e.val, he⟩ - ⟨i.val, hi⟩ from Fin.ext (by rw [Fin.sub_def]; simp only [v3]; omega)] at hg
    refine spec_bind (Refine.Moulin.fp_times_spec f g) fun p hp => ?_
    have bp : p.val ≤ 2 ^ 88 := by rw [hp]; exact (Nat.mul_le_mul (word_lt hf).le (word_lt hg).le).trans (by norm_num)
    refine spec_bind (?_ : _ ⦃ (q : U128) => q.val = (if i.val ≤ e.val then 1 else 2) * p.val ⦄) fun q hq => ?_
    · split
      · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac), one_mul])
      · step as ⟨q, hq⟩
        rw [if_neg (by scalar_tac), hq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega)]; ring
    have bq : q.val ≤ 2 ^ 89 := by rw [hq]; split <;> omega
    simp only [Std.lift, bind_tc_ok]
    have z : (core.num.U128.wrapping_add s q).val = s.val + q.val := by
      rw [core.num.U128.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [z, sum_range_succ, Nat.cast_add, s2, hq, hp]; simp only [t, dif_pos hi, Fin.mk_le_mk]
    push_cast; rw [word_cast hf, word_cast hg, mul_assoc]
  · intro it it' s en ⟨s1, s2⟩
    simp only [field.coefficient_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp at s1; omega, s2⟩
  · refine .ofp ⟨hr.1, hr.2.trans (s2.trans ?_)⟩
    rw [Kq.coords_mul, sum_range]; exact sum_congr rfl fun i _ => dif_pos i.2
theorem k_mul {a b x y} (ha : IsE a x) (hb : IsE b y) : field.K.Insts.CoreOpsArithMulKK.mul a b ⦃ r => IsE r (x * y) ⦄ := by
  unfold field.K.Insts.CoreOpsArithMulKK.mul field.K.Insts.CoreOpsArithMulKK.mul_loop
  refine spec_bind (index_loop _ (fun j (s : field.K × field.K × Std.Array U64 5#usize) => s.1 = a ∧ s.2.1 = b ∧
    All s.2.2.val 5 fun i w => ∀ h : i < 5, i < j → Word w ((x * y).coords ⟨i, h⟩)) (fun r => IsE r (x * y)) _ _ _ (by simp)
    ⟨rfl, rfl, by simp, fun _ _ _ h => by simp at h⟩ ?_ ?_) fun r h => (spec_ok _).2 h
  · rintro i it it' ⟨_, _, o⟩ hi en ⟨rfl, rfl, h⟩
    have hi : i.val < 5 := hi
    simp only [field.K.Insts.CoreOpsArithMulKK.mul_loop.body, en, bind_tc_ok]
    refine spec_bind (coefficient_spec ha hb i hi) fun f hf => ?_
    step as ⟨z, hz⟩
    exact ⟨_, rfl, rfl, rfl, by rw [hz, Array.set_val_eq]; exact h.set (fun _ _ => hf) fun j _ ne w hw hj lt => hw hj (by omega)⟩
  · rintro it it' ⟨_, _, o⟩ en ⟨rfl, rfl, h⟩
    simp only [field.K.Insts.CoreOpsArithMulKK.mul_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun i => ?_⟩
    rw [getElem!_pos o.val i.val (lt_of_lt_of_eq i.2 h.1.symm)]; exact h.2 _ _ i.2 i.2
theorem e_mul {a b x y} (ha : IsE a x) (hb : IsE b y) : relation.weigh.mul a b ⦃ r => IsE r (x * y) ⦄ := k_mul ha hb

/-- The words of a and b, multiplied at all pairs of places with the sum e. -/
def pairs (x y : Kq) (e : ℕ) : F := ∑ i : Fin 5, ∑ j : Fin 5, if i.val + j.val = e then x.coords i * y.coords j else 0
theorem fold_pairs (x y : Kq) (i : Fin 5) : pairs x y i + 2 * pairs x y (i + 5) = (x * y).coords i := by
  have n1 : (-1 : Fin 5) = 4 := rfl; have n2 : (-2 : Fin 5) = 3 := rfl; have n3 : (-3 : Fin 5) = 2 := rfl; have n4 : (-4 : Fin 5) = 1 := rfl
  rw [Kq.coords_mul]; fin_cases i <;> simp [pairs, Fin.sum_univ_five, n1, n2, n3, n4] <;> ring
/-- Ten sums, each at most n times 2^88. -/
def Sums (s : Std.Array U128 10#usize) (n : ℕ) (v : ℕ → F) : Prop := All s.val 10 fun e w => w.val ≤ n * 2 ^ 88 ∧ (w.val : F) = v e
theorem Sums.congr {s n m v u} (h : Sums s n v) (hn : n ≤ m) (e : ∀ i, v i = u i) : Sums s m u :=
  All.mono h fun i _ _ hy => ⟨hy.1.trans (Nat.mul_le_mul_right _ hn), e i ▸ hy.2⟩
theorem dot_one {a b : Slice field.K} {n m f g} (ha : AreE a.val n f) (hb : AreE b.val m g) (x : Usize) (hx : x.val < n) (hm : n ≤ m) {s N v} (hs : Sums s N v)
    (hN : N ≤ 2 ^ 26) : relation.weigh.dot_loop0_loop0 ⟨0#usize, 5#usize⟩ a b s x ⦃ r => Sums r (N + 25) fun e => v e + pairs (f x.val) (g x.val) e ⦄ := by
  let t (i j e : ℕ) : F := if h : i < 5 ∧ j < 5 then if i + j = e then (f x.val).coords ⟨i, h.1⟩ * (g x.val).coords ⟨j, h.2⟩ else 0 else 0
  unfold relation.weigh.dot_loop0_loop0
  refine index_loop _ (fun i s => Sums s (N + 5 * i) fun e => v e + ∑ i ∈ range i, ∑ j ∈ range 5, t i j e) _ _ _ _ (by simp) (hs.congr (by simp) (by simp)) ?_ ?_
  · intro i it it' s hi en h
    have hi : i.val < 5 := hi
    simp only [relation.weigh.dot_loop0_loop0.body, en, bind_tc_ok]
    refine spec_bind (?_ : _ ⦃ r => Sums r (N + 5 * (i.val + 1)) fun e => v e + ∑ i ∈ range (i.val + 1), ∑ j ∈ range 5, t i j e ⦄) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    unfold relation.weigh.dot_loop0_loop0_loop0
    refine index_loop _ (fun j s => Sums s (N + 5 * i.val + j) fun e => v e + ∑ i ∈ range i.val, ∑ j ∈ range 5, t i j e + ∑ j ∈ range j, t i.val j e) _ _ _ _ (by simp)
      (h.congr (by simp) (by simp)) ?_ ?_
    · intro j it it' s hj en h
      have hj : j.val < 5 := hj
      have ls := h.1
      simp only [relation.weigh.dot_loop0_loop0_loop0.body, en, bind_tc_ok]
      step as ⟨i1, e1⟩; step as ⟨w, ew⟩
      have hw := h.2 i1.val (by omega); rw [← ew] at hw
      refine spec_bind (idx ha x _ rfl hx) fun k hk => spec_bind (cell hk i hi) fun p hp => spec_bind (idx hb x _ rfl (by omega)) fun k1 hk1 =>
        spec_bind (cell hk1 j hj) fun q hq => spec_bind (Refine.Moulin.fp_times_spec p q) fun u hu => ?_
      have bu : u.val ≤ 2 ^ 88 := by rw [hu]; exact (Nat.mul_le_mul (word_lt hp).le (word_lt hq).le).trans (by norm_num)
      simp only [Std.lift, bind_tc_ok]
      have z : (core.num.U128.wrapping_add w u).val = w.val + u.val := by
        rw [core.num.U128.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
      step as ⟨i5, e5⟩; step as ⟨o, eo⟩
      refine ⟨_, rfl, ?_⟩
      rw [eo]; unfold Sums; rw [Array.set_val_eq]
      refine All.set h ⟨by omega, ?_⟩ fun e _ ne y hy => ⟨by omega, ?_⟩
      · rw [z, Nat.cast_add, hw.2]; beta_reduce; rw [hu, sum_range_succ _ j.val, e5, e1, Nat.cast_mul, word_cast hp, word_cast hq]
        simp only [t, dif_pos (And.intro hi hj), if_true, add_assoc]
      · rw [hy.2]; beta_reduce; rw [sum_range_succ _ j.val]; simp only [t, dif_pos (And.intro hi hj), if_neg (show ¬ i.val + j.val = e by omega), add_zero]
    · intro it it' s en h
      simp only [relation.weigh.dot_loop0_loop0_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.congr (by simp; omega) fun e => by rw [sum_range_succ, add_assoc]; rfl⟩
  · intro it it' s en h
    simp only [relation.weigh.dot_loop0_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.congr (by simp) fun e => ?_⟩
    show _ + ∑ i ∈ range 5, _ = _
    rw [sum_range, pairs]; refine congrArg _ ?_; refine sum_congr rfl fun i _ => ?_
    rw [sum_range]; exact sum_congr rfl fun j _ => dif_pos ⟨i.2, j.2⟩
theorem folded_spec {s N v} (hs : Sums s N v) (hN : N ≤ 2 ^ 26) (i : Usize) (hi : i.val < 5) : relation.weigh.folded s i ⦃ r => Word r (v i.val + 2 * v (i.val + 5)) ⦄ := by
  have ls := hs.1
  unfold relation.weigh.folded
  step as ⟨a, ea⟩; step as ⟨j, ej⟩; step as ⟨b, eb⟩; step as ⟨c, ec⟩
  have ha := hs.2 i.val (by omega); have hb := hs.2 j.val (by omega); rw [← ea] at ha; rw [← eb] at hb
  have vc : c.val = b.val * 2 := by rw [ec, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega)
  simp only [Std.lift, bind_tc_ok]
  have z : (core.num.U128.wrapping_add a c).val = a.val + c.val := by
    rw [core.num.U128.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; omega)
  refine spec_mono (Refine.Moulin.fp_reduce_sum_spec _ (by omega)) fun r hr => .ofp ⟨hr.1, hr.2.trans ?_⟩
  rw [z, vc]; push_cast; rw [ha.2, hb.2, ej]; simp [mul_comm]
theorem e_dot {a b : Slice field.K} {n m f g} (ha : AreE a.val n f) (hb : AreE b.val m g) (hm : n ≤ m) (hn : n ≤ 2 ^ 20) :
    relation.weigh.dot a b ⦃ r => IsE r (∑ i ∈ range n, f i * g i) ⦄ := by
  have la : a.len.val = n := ha.1
  unfold relation.weigh.dot relation.weigh.dot_loop0
  refine spec_bind (index_loop _ (fun x s => Sums s (25 * x) fun e => ∑ x ∈ range x, pairs (f x) (g x) e) (fun s => Sums s (25 * n) fun e => ∑ x ∈ range n, pairs (f x) (g x) e)
    _ _ _ (by simp) ⟨by simp, fun i h => by simp [-List.reduceReplicate]⟩ ?_ ?_) fun s hs => ?_
  · intro x it it' s hx en h
    simp only [relation.weigh.dot_loop0.body, en, bind_tc_ok]
    exact spec_bind (dot_one ha hb x (by omega) hm h (by omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr.congr (by omega) fun e => by rw [sum_range_succ]⟩
  · intro it it' s en h
    simp only [relation.weigh.dot_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, la ▸ h⟩
  have k (i : Fin 5) : ∑ x ∈ range n, pairs (f x) (g x) i + 2 * ∑ x ∈ range n, pairs (f x) (g x) (i + 5) = (∑ i ∈ range n, f i * g i).coords i := by
    rw [mul_sum, ← sum_add_distrib]; simp only [fold_pairs, Kq.coords, map_sum, Polynomial.finsetSum_coeff]
  have N : 25 * n ≤ 2 ^ 26 := by omega
  refine spec_bind (folded_spec hs N _ (by simp)) fun a0 h0 => spec_bind (folded_spec hs N _ (by simp)) fun a1 h1 => spec_bind (folded_spec hs N _ (by simp)) fun a2 h2 =>
    spec_bind (folded_spec hs N _ (by simp)) fun a3 h3 => spec_bind (folded_spec hs N _ (by simp)) fun a4 h4 => (spec_ok _).2 fun i => ?_
  rw [← k]; fin_cases i
  exacts [h0, h1, h2, h3, h4]

end Refine.GlazeSamples.Score.Weighing
