import Refine.PingoHelped.Proof.Dealt.Rows
import Refine.PingoHelped.Proof.Dealt.Bodies
import Refine.PingoHelped.Proof.Dealt.EntriesShell
/-! # The draw of row masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Rust.Scalar Finset ControlFlow
open Glaze (Fed)
open Refine.Pingo.En (c128 mul_abs)
open relation.rows (Entries)
namespace Pr

theorem Runs.last {α β γ : Type} {x : Result α} {f : α → Result γ} {s : Option β} {Q : α → β → Prop} {R : γ → β → Prop} (h : Runs x s Q)
    (k : ∀ a, ∀ y ∈ s, Q a y → f a ⦃ r => R r y ⦄) : Runs (x >>= f) s R := by
  simpa using Runs.map (g := id) h k
theorem full_mut {N : Usize} (a : Std.Array U8 N) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok (a.to_slice, a.from_slice) := by
  unfold core.array.Array.index_mut
  show (do let x ← ok (a.to_slice, fun s => s); ok (x.1, fun o => a.from_slice (x.2 o))) = _
  simp
theorem mut_vec {T : Type} (v : alloc.vec.Vec T) : ∃ s back, alloc.vec.Vec.deref_mut v = (s, back) ∧ s.val = v.val ∧ ∀ t : Slice T, (back t).val = t.val :=
  ⟨_, _, rfl, rfl, fun _ => rfl⟩
theorem cast32 (x : U32) : (UScalar.hcast .I64 x).val = x.val := by
  have : x.val < 2 ^ 32 := x.hBounds
  rw [UScalar.hcast_val_eq]; exact Sq.b64 (by omega) (by omega)

variable {c : relation.rows.Scale} {s : Scale} (hc : IsScale c s) {f : Flow}
include hc
theorem mask_runs {d i} (h : Gives d f i) : Runs (relation.rows.Scale.mask c d) (maskOf s f i) fun r q =>
    r.1.val = q.1 ∧ Gives r.2 f q.2 ∧ |q.1| ≤ 24 * s.b0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  unfold relation.rows.Scale.mask relation.rows.Scale.mask_loop maskOf
  refine Runs.last (Runs.firstKept _ 4 _ f (fun d j => Gives d f j)
    (fun r q => r.1 = c.b0 ∧ Gives r.2.1 f q.2 ∧ r.2.2.val - 24 * s.b0 = q.1 ∧ |q.1| ≤ 24 * s.b0) d i h fun d j hd => ?_) ?_
  · simp only [relation.rows.Scale.mask_loop.body, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair, full_mut]
    have l4 : (Array.repeat 4#usize 0#u8).to_slice.length = 4 := by simp
    step with Glaze.fill_spec d _ hd as ⟨d1, y, g1, g2, g3⟩
    rw [l4] at g1 g2 g3
    simp only [Std.lift, bind_tc_ok]
    step as ⟨m, hm, _⟩
    have pw : 2 ^ s.bits ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) h5
    have p0 : 0 < 2 ^ s.bits := by positivity
    have vm : m.val = 2 ^ s.bits := by
      rw [hm, h2, Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
    step as ⟨k, hk⟩
    have vy : (UScalar.hcast .I64 (core.num.U32.from_le_bytes ((Array.repeat 4#usize 0#u8).from_slice y) &&& k)).val = (number (read f j 4) % 2 ^ s.bits : ℕ) := by
      rw [cast32, and_low (k := s.bits) (by omega), u32_from_le, Glaze.back_val _ _ g1, g2]
    have ly := Nat.mod_lt (number (read f j 4)) p0
    generalize UScalar.hcast .I64 _ = v at vy ⊢
    step as ⟨u, hu⟩
    have vs := sub64 u v (by rw [abs_lt]; omega)
    simp only [core.hint.black_box, ct.open, bind_tc_ok]
    by_cases e : ((number (read f j 4) % 2 ^ s.bits : ℕ) : ℤ) ≤ 48 * s.b0
    · rw [if_pos e, if_pos (by rw [decide_eq_true_iff]; show (0 : ℤ) ≤ _; omega)]
      exact (spec_ok _).2 ⟨_, rfl, rfl, g3, by rw [vy], by rw [abs_le]; omega⟩
    · rw [if_neg e, if_neg (by rw [decide_eq_true_iff]; show ¬ (0 : ℤ) ≤ _; omega)]
      exact (spec_ok _).2 ⟨_, rfl, g3⟩
  · rintro ⟨b, d1, y⟩ q - ⟨rfl, g1, g2, g3⟩
    dsimp only at g1 g2
    simp only [uncurry_apply_pair]
    step as ⟨u, hu⟩
    rw [abs_le] at g3
    simp only [Std.lift, bind_tc_ok, spec_ok]
    exact ⟨by rw [sub64 _ _ (by rw [abs_lt]; omega)]; omega, g1, abs_le.2 g3⟩

omit hc
theorem dot_eq : ∀ (r x : List ℤ), r.length = x.length → dot r x = ∑ i ∈ range x.length, r[i]! * x[i]!
  | [], [], _ => rfl
  | a :: r, b :: x, h => by
    have := dot_eq r x (by simpa using h)
    rw [List.length_cons, sum_range_succ']
    simpa [dot, add_comm] using this
theorem dot_spec (x : Slice I64) (row : zeroize.Zeroizing (alloc.vec.Vec I32)) (z : I64) (lr : row.val.length = x.length) (lx : x.length ≤ 2 ^ 10)
    (hx : ∀ v ∈ ints x.val, |v| < 2 ^ 50) (hr : ∀ v ∈ ints row.val.val, |v| ≤ 2) (hz : |z.val| < 2 ^ 40) :
    relation.rows.sums_loop0_loop0 ⟨0#usize, x.len⟩ x row z ⦃ r => r.val = z.val + dot (ints row.val.val) (ints x.val) ∧ |r.val| < 2 ^ 62 ⦄ := by
  unfold relation.rows.sums_loop0_loop0
  rw [dot_eq _ _ (by simpa [ints] using lr), show (ints x.val).length = x.length by simp [ints]]
  rw [abs_lt] at hz
  refine index_loop _ (fun k (y : I64) => y.val = z.val + ∑ i ∈ range k, (ints row.val.val)[i]! * (ints x.val)[i]! ∧ |y.val - z.val| ≤ k * 2 ^ 51) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi : i.val < x.length := by simpa using hi
    simp only [relation.rows.sums_loop0_loop0.body, e, bind_tc_ok, Std.lift, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have va : (ints row.val.val)[i.val]! = a.val := by rw [getElem!_pos _ _ (by simp [ints]; scalar_tac), ha]; simp [ints]
    have vb : (ints x.val)[i.val]! = b.val := by rw [getElem!_pos _ _ (by simp [ints]; omega), hb]; simp [ints]
    have b1 := mul_abs (hr a.val (by rw [ha]; exact List.mem_map_of_mem (List.getElem_mem _))) (hx b.val (by rw [hb]; exact List.mem_map_of_mem (List.getElem_mem _))).le
    have m := mul64 (IScalar.cast .I64 a) b (by rw [Sq.cast64]; omega)
    rw [Sq.cast64] at m
    rw [abs_le] at b1 h2
    have t := add64 y (core.num.I64.wrapping_mul (IScalar.cast .I64 a) b) (by rw [m, abs_lt]; omega)
    rw [m] at t
    exact ⟨_, rfl, by rw [sum_range_succ, t, h1, va, vb, add_assoc], by rw [t, abs_le]; push_cast; omega⟩
  · rintro it it' y e ⟨h1, h2⟩
    simp only [relation.rows.sums_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have : x.len.val = x.length := by simp
    rw [this] at h1 h2
    rw [abs_le] at h2
    exact (spec_ok _).2 ⟨_, rfl, h1, by rw [abs_lt]; omega⟩

/-- One row more, if all rows so far have passed. -/
def more (s : Scale) (f : Flow) (x : List ℤ) (a : Option (List ℤ)) (v : ℤ) : Dr (Option (List ℤ)) := match a with
  | none => pure none
  | some z => do let w := v + dot (← rowOf f x.length) x; pure (if |w| ≤ 23 * s.b0 then some (z ++ [w]) else none)
theorem more_none (x l : List ℤ) (j : ℕ) : l.foldlM (more s f x) none j = some (none, j) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih
theorem more_cons (x z l : List ℤ) (v : ℤ) (j : ℕ) : (v :: l).foldlM (more s f x) (some z) j = rowOf f x.length j >>= fun q =>
    l.foldlM (more s f x) (if |v + dot q.1 x| ≤ 23 * s.b0 then some (z ++ [v + dot q.1 x]) else none) q.2 := by
  simp only [List.foldlM_cons, more, bind_assoc, pure_bind]; rfl
/-- out holds the sums z, each moved up. -/
def Sums (s : Scale) (out : List U32) (z : List ℤ) : Prop := nats (out.take z.length) = z.map (fun v => (v + 23 * s.b0).toNat) ∧ ∀ v ∈ z, |v| ≤ 23 * s.b0
include hc
theorem sums_runs {e j} (h : Pt.At e f j) (x y : Slice I64) (out : Slice U32) (lx : x.length ≤ 2 ^ 10) (hx : ∀ v ∈ ints x.val, |v| < 2 ^ 50)
    (ly : y.length = 96) (hy : ∀ v ∈ ints y.val, |v| ≤ 24 * s.b0) (lo : out.length = 96) :
    Runs (relation.rows.sums c e x y out) (sumsOf s f (ints x.val) (ints y.val) j) fun r q => r.2.2.length = 96 ∧
      q.1.elim (r.1 = false) fun z => r.1 = true ∧ z.length = 96 ∧ Sums s r.2.2.val z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  have n := rows_count
  have := @usize_big
  have ly' : (ints y.val).length = 96 := by simpa [ints] using ly
  unfold relation.rows.sums relation.rows.sums_loop0
  have key : ∀ (l : List ℤ) e j (out : Slice U32) (row : zeroize.Zeroizing (alloc.vec.Vec I32)) (t : Usize) z, Pt.At e f j → out.length = 96 →
      row.val.length = x.length → (ints y.val).drop t.val = l → t.val ≤ 96 → z.length = t.val → Sums s out.val z →
      Runs (loop (fun (e1, out1, row1, t1, pass1) => relation.rows.sums_loop0.body c x y e1 out1 row1 t1 pass1) (e, out, row, t, true))
        (l.foldlM (more s f (ints x.val)) (some z) j) fun r q => r.2.2.length = 96 ∧
          q.1.elim (r.1 = false) fun z => r.1 = true ∧ z.length = 96 ∧ Sums s r.2.2.val z := by
    intro l
    induction l with
    | nil =>
      intro e j out row t z _ lo _ hl ht lz hz
      have : t.val = 96 := by have := congrArg List.length hl; rw [List.length_drop, List.length_nil] at this; omega
      rw [Glaze.loop_turn]
      simp only [relation.rows.sums_loop0.body, if_true, if_neg (show ¬ t < relation.rows.ROWS by scalar_tac), bind_tc_ok]
      exact (spec_ok _).2 ⟨lo, rfl, by omega, hz⟩
    | cons v l ih =>
      intro e j out row t z he lo lr hl ht lz hz
      have lt : t.val < 96 := by have := congrArg List.length hl; rw [List.length_drop, List.length_cons] at this; omega
      have ev : (ints y.val)[t.val]! = v ∧ (ints y.val).drop (t.val + 1) = l := by
        have b : t.val < (ints y.val).length := by omega
        rw [List.drop_eq_getElem_cons b] at hl
        rw [getElem!_pos (ints y.val) _ b]; exact List.cons.inj hl
      rw [Glaze.loop_turn, more_cons]
      refine Runs.bind (Q := fun r q => ∃ e' o' r' t' p, r = cont (e', o', r', t', p) ∧ Pt.At e' f q.2 ∧ o'.length = 96 ∧ r'.val.length = x.length ∧
        t'.val = t.val + 1 ∧ (p = true ↔ |v + dot q.1 (ints x.val)| ≤ 23 * s.b0) ∧ (p = true → Sums s o'.val (z ++ [v + dot q.1 (ints x.val)]))) ?_ ?_
      · obtain ⟨s0, back, e0, e1, e2⟩ := mut_vec row.val
        simp only [relation.rows.sums_loop0.body, if_true, if_pos (show t < relation.rows.ROWS by scalar_tac),
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, Std.lift, e0]
        have := Pt.row_runs he s0
        rw [show s0.length = (ints x.val).length by simpa [ints, e1] using lr] at this
        refine Runs.last this ?_
        rintro ⟨e3, s1⟩ q - ⟨g1, g2, g3, g4⟩
        dsimp only at g1 g2 g3
        have g5 : (back s1).length = x.length := by simpa [ints, e2] using g3
        simp only [uncurry_apply_pair]
        step as ⟨a, ha⟩
        have va : a.val = v := by rw [← ev.1, getElem!_pos (ints y.val) _ (by omega), ha]; simp [ints]
        have bv := abs_le.1 (hy a.val (by rw [ha]; exact List.mem_map_of_mem (List.getElem_mem _)))
        step as ⟨b, hb⟩
        have vz := add64 a b (by rw [abs_lt]; omega)
        step with dot_spec x ⟨back s1⟩ (core.num.I64.wrapping_add a b) g5 lx hx (by rw [e2, g2]; exact g4)
          (by rw [vz, abs_lt]; omega) as ⟨z1, k1, k2⟩
        rw [vz, e2, g2] at k1
        rw [abs_lt] at k2
        step as ⟨u, hu⟩
        have vs := sub64 u z1 (by rw [abs_lt]; omega)
        have pass : decide ((z1 ||| core.num.I64.wrapping_sub u z1) ≥ 0#i64) = true ↔ |v + dot q.1 (ints x.val)| ≤ 23 * s.b0 := by
          rw [decide_eq_true_iff, abs_le, show ((z1 ||| core.num.I64.wrapping_sub u z1) ≥ 0#i64) ↔ ¬ (z1 ||| core.num.I64.wrapping_sub u z1).val < 0 from
            not_lt.symm, Sq.or_neg]
          omega
        simp only [core.hint.black_box, ct.open, bind_tc_ok]
        step as ⟨o1, ho1⟩
        step as ⟨t1, ht1⟩
        refine ⟨_, _, _, _, _, rfl, g1, by simp [ho1, lo], g5, ht1, pass, fun p => ?_⟩
        have b2 := pass.1 p
        refine ⟨?_, fun w hw => (List.mem_append.1 hw).elim (hz.2 w) fun hw => by rw [List.mem_singleton.1 hw]; exact b2⟩
        rw [abs_le] at b2
        have vh : (IScalar.hcast .U32 z1).val = (v + dot q.1 (ints x.val) + 23 * s.b0).toNat := by
          rw [IScalar.hcast_val_eq]; show (z1.val % 2 ^ 32).toNat = _; omega
        rw [List.length_append, List.length_singleton, List.map_append, ← hz.1, ho1, lz, Slice.set_val_eq,
          List.take_succ_eq_append_getElem (by have : out.val.length = 96 := lo; simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self]
        simp [nats, vh]
      · rintro _ q - ⟨e', o', r', t', p, rfl, g1, g2, g3, g4, g5, g6⟩
        cases p
        · dsimp only
          rw [if_neg (by simpa using g5), more_none, Glaze.loop_turn]
          simp only [relation.rows.sums_loop0.body, Bool.false_eq_true, if_false, bind_tc_ok]
          exact (spec_ok _).2 ⟨g2, rfl⟩
        · rw [if_pos (g5.1 rfl)]
          exact ih e' q.2 o' r' t' _ g1 g2 g3 (g4 ▸ ev.2) (by omega) (by simp; omega) (g6 rfl)
  refine Runs.step ?_
  step as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  exact key _ e j out ⟨v⟩ 0#usize [] h lo (by simp [hv]) rfl (by simp) rfl ⟨rfl, by simp⟩

/-- The masked row masks. -/
def maskedOf (y : List ℤ) (zero : List Fp) (n : ℕ) : Bytes := (List.range n).flatMap fun t => putFp ((y.map Int.cast)[t]! - zero[t]!)
theorem masks_runs (hw : Words64) {d i} (h : Gives d f i) (zero : Slice fp.Fp) {u} (hz : AreFp zero.val u) (lz : 96 ≤ u.length)
    (y : zeroize.Zeroizing (alloc.vec.Vec I64)) (ly : y.val.length = 96) :
    Runs (relation.rows.draw_loop0_loop0 ⟨0#usize, relation.rows.ROWS⟩ c zero d y ⟨alloc.vec.Vec.new U8⟩) ((List.range 96).mapM (fun _ => maskOf s f) i)
      fun r q => Gives r.1 f q.2 ∧ r.2.1.val.length = 96 ∧ ints r.2.1.val.val = q.1 ∧ (∀ v ∈ q.1, |v| ≤ 24 * s.b0) ∧
        bytes r.2.2.val.val = maskedOf q.1 u 96 ∧ r.2.2.val.length = 960 := by
  unfold relation.rows.draw_loop0_loop0
  have := @usize_big
  have b0 := hc.2.2.2.1
  rw [show List.range 96 = List.range relation.rows.ROWS.val by rw [rows_count]]
  refine Pt.mapM_runs _ _ (fun xs j (t : glaze.draw.Draw × zeroize.Zeroizing (alloc.vec.Vec I64) × zeroize.Zeroizing (alloc.vec.Vec U8)) =>
    Gives t.1 f j ∧ t.2.1.val.length = 96 ∧ ints (t.2.1.val.val.take xs.length) = xs ∧ (∀ v ∈ xs, |v| ≤ 24 * s.b0) ∧
    bytes t.2.2.val.val = maskedOf xs u xs.length ∧ t.2.2.val.length = 10 * xs.length) _ _ _ _ ⟨h, ly, rfl, by simp, rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨d, y, m⟩ xs j hk e lx ⟨g1, g2, g3, g4, g5, g6⟩
    rw [rows_count] at hk
    dsimp only at g1 g2 g3 g5 g6
    simp only [relation.rows.draw_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift]
    refine Runs.last (mask_runs hc g1) ?_
    rintro ⟨a, d1⟩ q - ⟨k1, k2, k3⟩
    dsimp only at k1 k2
    simp only [uncurry_apply_pair]
    have lk : k.val < y.val.length := by omega
    step as ⟨_, back, _, hback⟩
    have lk' : k.val < (back a).length := by simpa [hback] using lk
    step as ⟨b, hb⟩
    have vb : b = a := by rw [hb]; simp [hback]
    step with Pt.fsigned hw (IScalar.cast .I128 b) q.1 (by rw [c128, vb, k1]) (by omega) as ⟨x1, hx1⟩
    step with hz.index k (by have := hz.length; simp only [Slice.length]; omega) as ⟨x2, hx2⟩
    step with sub_spec hx1 hx2 as ⟨x3, hx3⟩
    step with encode_spec hx3 m.val (by omega) as ⟨o, ho⟩
    refine ⟨_, rfl, k2, by simp [hback, g2], ?_, fun w hw => (List.mem_append.1 hw).elim (g4 w) fun hw => by rw [List.mem_singleton.1 hw]; exact k3, ?_, ?_⟩
    · show ints ((back a).val.take (xs ++ [q.1]).length) = _
      rw [List.length_append, List.length_singleton, ← g3, hback]
      simp only [alloc.vec.Vec.set_val_eq, ints, List.length_map, List.length_take]
      rw [show min xs.length y.val.val.length = k.val by have : y.val.val.length = 96 := g2; omega, lx,
        List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self, List.map_append, ← k1]; rfl
    · show bytes o.val = _
      rw [ho, g5, List.length_append, List.length_singleton, maskedOf, maskedOf, List.range_succ, List.flatMap_append]
      congr 1
      · exact List.flatMap_congr fun t ht => by
          rw [List.map_append, List.getElem!_append_left _ _ _ (by simpa using ht)]
      · rw [List.flatMap_singleton, ← lx, List.map_append, List.getElem!_append_right _ _ _ (by simp)]; simp
    · have := congrArg List.length ho
      simp only [bytes_length, List.length_append, putFp_length, List.length_singleton] at this ⊢
      show o.val.length = _
      have : m.val.val.length = 10 * xs.length := g6
      omega
  · rintro it it' ⟨d, y, m⟩ xs j e lx ⟨g1, g2, g3, g4, g5, g6⟩
    rw [rows_count] at lx
    simp only [relation.rows.draw_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [lx] at g3 g5 g6
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, by rwa [List.take_of_length_le (le_of_eq g2)] at g3, g4, g5, g6⟩

omit hc in
theorem rows_succ (l ps x zero n i) : rowsOf s l ps x zero f (n + 1) i =
    ((List.range 96).mapM (fun _ => maskOf s f) i >>= fun q =>
      (sumsOf s (stream cshake l (ps ++ [maskedOf q.1 zero 96])) x q.1 64).map fun r => (q, r.1)) >>= fun p => match p.2 with
        | some z => some (some (maskedOf p.1.1 zero 96, putBits (.replicate 96 s.bits) (z.map fun v => (v + 23 * s.b0).toNat),
            read (stream cshake l (ps ++ [maskedOf p.1.1 zero 96])) 0 64), p.1.2)
        | none => rowsOf s l ps x zero f n p.1.2 := by
  rw [rowsOf]
  show ((List.range 96).mapM (fun _ => maskOf s f) i >>= _) = _
  cases (List.range 96).mapM (fun _ => maskOf s f) i with
  | none => rfl
  | some q =>
    show ((sumsOf s (stream cshake l (ps ++ [maskedOf q.1 zero 96])) x q.1 64 >>= _) >>= _) = (Option.map _ _ >>= _)
    rcases sumsOf s (stream cshake l (ps ++ [maskedOf q.1 zero 96])) x q.1 64 with _ | ⟨_ | _, _⟩ <;> rfl

theorem draw_runs' (hw : Words64) (fit : 46 * s.b0 < 2 ^ s.bits) {fixed l ps} (hf : Fed fixed l ps) (x : Slice I64) (lx : x.length ≤ 2 ^ 10)
    (hx : ∀ v ∈ ints x.val, |v| < 2 ^ 50) (zero : Slice fp.Fp) {u} (hz : AreFp zero.val u) (lz : 96 ≤ u.length) {d i} (h : Gives d f i) :
    Runs (relation.rows.draw c fixed x zero d) (rowsOf s l ps (ints x.val) u f (2 ^ 13) i) fun r q => Gives r.2 f q.2 ∧
      q.1.elim (r.1 = .Err .Own) fun y => ∃ a, r.1 = .Ok a ∧ bytes a.masked.val = y.1 ∧ bytes a.sums.val = y.2.1 ∧ bytes a.h.val = y.2.2 ∧
        a.masked.length = 960 ∧ a.sums.length = 12 * s.bits := by
  have n := rows_count
  have := @usize_big
  have tr : relation.rows.TRIES ⦃ r => r.val = 2 ^ 13 ⦄ := by
    unfold relation.rows.TRIES
    have w : System.Platform.numBits = 64 := hw
    refine spec_mono (Usize.ShiftLeft_IScalar_spec _ _ (by simp) (by simp [w])) fun r hr => ?_
    rw [hr.1]; simp [Usize.size, Usize.numBits, w]
  obtain ⟨T, eT, vT⟩ := spec_imp_exists tr
  have key : ∀ (k : ℕ) d i (y : zeroize.Zeroizing (alloc.vec.Vec I64)) m (z : zeroize.Zeroizing (alloc.vec.Vec U32)) (t : Usize) g, Gives d f i →
      y.val.length = 96 → z.val.length = 96 → t.val + k = 2 ^ 13 →
      Runs (relation.rows.draw_loop0 c fixed x zero d y m z t g false) (rowsOf s l ps (ints x.val) u f k i) fun r q => Gives r.1 f q.2 ∧
        q.1.elim (r.2.2.2.2 = false) fun w => r.2.2.2.2 = true ∧ bytes r.2.1.val.val = w.1 ∧ r.2.1.val.length = 960 ∧ bytes r.2.2.2.1.val.val = w.2.2 ∧
          r.2.2.1.val.length = 96 ∧ (∀ v ∈ r.2.2.1.val.val, v.val < 2 ^ s.bits) ∧ putBits (.replicate 96 s.bits) (nats r.2.2.1.val.val) = w.2.1 := by
    intro k
    unfold relation.rows.draw_loop0
    induction k with
    | zero =>
      intro d i y m z t g hd _ _ ht
      rw [Glaze.loop_turn]
      simp only [relation.rows.draw_loop0.body, Bool.false_eq_true, if_false, eT, bind_tc_ok, if_neg (show ¬ t < T by scalar_tac)]
      exact (spec_ok _).2 ⟨hd, rfl⟩
    | succ k ih =>
      intro d i y m z t g hd ly lz' ht
      rw [Glaze.loop_turn, rows_succ]
      refine Runs.bind (Q := fun r p => ∃ d' y' m' z' t' g' b, r = cont (d', y', m', z', t', g', b) ∧ Gives d' f p.1.2 ∧ y'.val.length = 96 ∧
        z'.val.length = 96 ∧ t'.val = t.val + 1 ∧ bytes m'.val.val = maskedOf p.1.1 u 96 ∧ m'.val.length = 960 ∧
        bytes g'.val.val = read (stream cshake l (ps ++ [maskedOf p.1.1 u 96])) 0 64 ∧
        p.2.elim (b = false) fun w => b = true ∧ w.length = 96 ∧ Sums s z'.val.val w) ?_ ?_
      · obtain ⟨s0, back, e0, e1, e2⟩ := mut_vec z.val
        simp only [relation.rows.draw_loop0.body, Bool.false_eq_true, if_false, eT, bind_tc_ok, if_pos (show t < T by scalar_tac), uncurry_apply_pair,
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.clear, Std.lift, e0]
        refine Runs.bind (masks_runs hc hw hd zero hz lz y ly) ?_
        rintro ⟨d1, y1, m1⟩ q - ⟨g1, g2, g3, g4, g5, g6⟩
        dsimp only at g1 g2 g3 g5 g6
        simp only [uncurry_apply_pair]
        refine Runs.step (spec_mono (Pt.entries_new hf m1.val.deref (by have : m1.val.val.length = 960 := g6; simp only [Slice.length, deref_val]; omega)) ?_)
        rintro ⟨first, e⟩ ⟨k1, k2⟩
        rw [deref_val, g5] at k1 k2
        simp only [uncurry_apply_pair]
        have := sums_runs hc k2 x y1.val.deref s0 lx hx (by simpa using g2) (by rw [deref_val, g3]; exact g4) (by simpa [e1] using lz')
        rw [deref_val, g3] at this
        refine Runs.map this ?_
        rintro ⟨b, e', o⟩ r - ⟨j1, j2⟩
        simp only [uncurry_apply_pair]
        step as ⟨t1, ht1⟩
        exact ⟨_, _, _, _, _, _, _, rfl, g1, g2, by simpa [e2] using j1, ht1, g5, g6, k1, by rw [e2]; exact j2⟩
      · rintro _ ⟨q, w⟩ - ⟨d', y', m', z', t', g', b, rfl, g1, g2, g3, g4, g5, g6, g7, g8⟩
        rcases w with _ | w
        · obtain rfl : b = false := g8
          exact ih d' q.2 y' m' z' t' g' g1 g2 g3 (by omega)
        · obtain ⟨rfl, lw, s1, s2⟩ := g8
          dsimp only
          rw [Glaze.loop_turn]
          simp only [relation.rows.draw_loop0.body, if_true, bind_tc_ok]
          rw [lw, List.take_of_length_le (le_of_eq g3)] at s1
          refine (spec_ok _).2 ⟨g1, rfl, g5, g6, g7, g3, fun v hv => ?_, by rw [s1]⟩
          obtain ⟨a, ha, e⟩ := List.mem_map.1 (s1 ▸ show v.val ∈ nats z'.val.val from List.mem_map_of_mem hv)
          have := abs_le.1 (s2 a ha)
          have : ((2 ^ s.bits : ℕ) : ℤ) = 2 ^ s.bits := by push_cast; rfl
          omega
  unfold relation.rows.draw
  simp only [zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, ct.open, ct.open_slice]
  refine Runs.step ?_
  step as ⟨v, hv⟩
  refine Runs.step ?_
  have := bytes_val
  step as ⟨k, _⟩
  refine Runs.step ?_
  step as ⟨v2, hv2⟩
  refine Runs.last (key _ d i ⟨v⟩ _ ⟨v2⟩ 0#usize _ h (by simp [hv, n]) (by simp [hv2, n]) (by simp)) ?_
  rintro ⟨d1, m, z, g, b⟩ ⟨_ | y, j⟩ - ⟨g1, g2⟩
  · obtain rfl : b = false := g2
    simp only [uncurry_apply_pair, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨g1, rfl⟩
  · obtain ⟨rfl, g3, g4, g5, g6, g7, g8⟩ := g2
    simp only [uncurry_apply_pair, if_true]
    step with scale_len_spec hc as ⟨k1, _⟩
    have lz : z.val.deref.length = 96 := by simpa using g6
    step with pack_spec hw c.bits (by have := hc.2.1; have := hc.2.2.2.2; omega) z.val.deref (alloc.vec.Vec.with_capacity U8 k1) (by rw [hc.2.1, deref_val]; exact g7)
      (by rw [lz]; simp [alloc.vec.Vec.with_capacity]) as ⟨o, ho⟩
    step as ⟨w, hw'⟩
    have ew : w.val = m.val.val := by rw [← deref_val m.val, hw']
    rw [lz, hc.2.1, deref_val] at ho
    have eo : bytes o.val = y.2.1 := ho.trans (by rw [← g8]; rfl)
    refine ⟨g1, _, rfl, by rw [← g3, ew], eo, g5, ?_, ?_⟩
    · exact (congrArg List.length ew).trans g4
    · have := congrArg List.length ho
      simp only [bytes_length, putBits, List.length_append, le_length, List.sum_replicate, smul_eq_mul] at this
      show o.val.length = _
      simp at this; omega

end Pr
end Refine.PingoHelped.Dealt
