import Refine.GlazeJoined.Proof.Relation.Columns
import Refine.GlazeProof.Proof.HashDraws
/-! # The matrix of the test of shortness -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument
attribute [local irreducible] Glaze.Runs

def fits (b : Bytes) : Option ℕ := if number b / 2 < 2147483548 then some (number b) else none
def valueOf (w : ℕ) : ℤ := (if w % 2 = 1 then -1 else 1) * ((sizes.take 190).countP (· ≤ w / 2) : ℕ)
/-- The word at the place i of a row, after its further draws. -/
def redraw (f : Flow) (a : ℕ) (i j : ℕ) : Option (ℕ × ℕ) := (fits (read f (a + 4 * i) 4)).elim (Glaze.firstKept 4 fits f j) fun w => some (w, j)
theorem matrixRow_eq (f : Flow) (a : ℕ) : matrixRow f a =
    (List.range 257).foldlM (fun t i => (redraw f a i t.2).map fun q => (t.1 ++ [valueOf q.1], q.2)) ([], a + 1028) := rfl
theorem past_spec (w : U32) : short.past_the_table w ⦃ b => b = true ↔ 2147483548 ≤ w.val / 2 ⦄ := by
  unfold short.past_the_table
  step as ⟨i, hi⟩
  step as ⟨s, hs⟩
  have : s.len.val = 191 := by rw [hs]; simp
  step as ⟨k, hk⟩
  step as ⟨x, hx⟩
  have e : ∀ k (h : k < short.SIZES.val.length), k = 190 → short.SIZES.val[k].val = 2147483548 := by
    rintro _ h rfl
    rw [← getElem!_pos short.SIZES.val 190 h]; unfold short.SIZES; decide +kernel
  rw [decide_eq_true_eq, ge_iff_le, UScalar.le_equiv, hx, e _ _ (by omega), hi, Nat.shiftRight_eq_div_pow]
theorem read_part (f : Flow) (j n a k : ℕ) (h : a + k ≤ n) : ((read f j n).drop a).take k = read f (j + a) k := by
  refine List.ext_getElem (by simp [Mldsa.read]; omega) fun i h1 h2 => ?_
  simp [Mldsa.read, Nat.add_assoc]
theorem each_const {Z : Type} (f : Z → Result Z) (z : Z) (hf : ∀ x, f x = ok z) :
    ∀ l : List Z, zeroize.each f l = ok ⟨.replicate l.length z, by simp⟩
  | [] => rfl
  | x :: l => by simp [zeroize.each, hf, each_const f z hf l, List.replicate_succ]
theorem words_spec {f j} (s : mldsa.keccak.Stream) (hs : Gives s f j) (out : Slice U32) (ho : out.length ≤ 257) : short.words s out ⦃ s' o =>
    o.length = out.length ∧ (∀ i < out.length, o.val[i]!.val = number (read f (j + 4 * i) 4)) ∧ Gives s' f (j + 4 * out.length) ⦄ := by
  unfold short.words short.words_loop
  have ho' : out.val.length ≤ 257 := ho
  have big := @usize_big
  step as ⟨n, hn⟩
  step as ⟨b, hb, lb⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step with Mldsa.squeeze_spec s b.slice hs as ⟨t, y, e2, e1, e3⟩
  have lb : b.slice.val.length = 4 * out.val.length := hn ▸ lb
  rw [lb] at e1 e2 e3
  refine spec_bind (index_loop _ (fun k (o : Slice U32) => o.val.length = out.val.length ∧ ∀ i < k, o.val[i]!.val = number (read f (j + 4 * i) 4))
    (fun o => o.val.length = out.val.length ∧ ∀ i < out.val.length, o.val[i]!.val = number (read f (j + 4 * i) 4)) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < out.val.length := by simpa using hi
    have ly : (alloc.vec.Vec.val ⟨y⟩).length = 4 * out.val.length := e2
    simp only [short.words_loop.body, e, bind_tc_ok]
    step as ⟨i1, a1⟩
    step as ⟨x0, b0⟩
    step as ⟨i3, a3⟩
    step as ⟨i4, a4⟩
    step as ⟨x1, b1⟩
    step as ⟨i6, a6⟩
    step as ⟨i7, a7⟩
    step as ⟨x2, b2⟩
    step as ⟨i9, a9⟩
    step as ⟨i10, a10⟩
    step as ⟨x3, b3⟩
    step as ⟨w, hw⟩
    step as ⟨o', ho'⟩
    have v : w.val = number (read f (j + 4 * i.val) 4) := by
      rw [← read_part f j (4 * out.val.length) (4 * i.val) 4 (by omega), ← e1]
      show w.bv.toNat = _
      rw [hw, BitVec.toNat_cast, fromLE_toNat]
      congr 1
      refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
      have : k < 4 := by simpa using h1
      simp only [bytes, List.getElem_map, List.getElem_take, List.getElem_drop, b0, b1, b2, b3, a1, a4, a3, a7, a6, a10, a9]
      interval_cases k <;> rfl
    refine ⟨o', rfl, by simp [ho', h1], fun k hk => ?_⟩
    rw [ho', Slice.set_val_eq, List.getElem!_eq_getElem?_getD]
    by_cases c : k = i.val
    · rw [c, List.getElem?_set_self (by omega), Option.getD_some, v]
    · rw [List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, h2 k (by omega)]
  · rintro it it' o e h
    simp only [short.words_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨o, rfl, by simpa using h⟩
  rintro o ⟨h1, h2⟩
  have wipe (v : alloc.vec.Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v =
      ok (alloc.vec.Vec.new U8) := by
    unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    rw [each_const (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize 0#u8 fun _ => rfl, bind_tc_ok]
  rw [wipe, bind_tc_ok]
  exact (spec_ok _).2 ⟨h1, h2, e3⟩

abbrev Row := Std.Array U32 257#usize
theorem at_row (w : Row) (i : Usize) (h : i.val < 257) : Array.index_usize w i ⦃ x => x = w.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos w.val _ (by simpa using h)]
/-- A word past the table is drawn again. -/
theorem again_spec {f j} (s : mldsa.keccak.Stream) (hs : Gives s f j) (w : Row) (i : Usize) (hi : i.val < 257) (h : 2147483548 ≤ w.val[i.val]!.val / 2) :
    short.matrix_row_loop1_loop0.body i s w ⦃ r => ∃ s' w', r = cont (s', w') ∧ Gives s' f (j + 4) ∧ w'.val[i.val]!.val = number (read f j 4) ∧
      ∀ k, k ≠ i.val → w'.val[k]! = w.val[k]! ⦄ := by
  unfold short.matrix_row_loop1_loop0.body
  step with at_row w i hi as ⟨x, hx⟩
  step with past_spec x as ⟨b, hb⟩
  step as ⟨b1, h1⟩
  rw [if_pos (by rw [h1, hb, hx]; exact h)]
  step as ⟨i2, h2⟩
  step as ⟨u, back, u1, u2, u3⟩
  have lu : u.length = 1 := by scalar_tac
  step with words_spec s hs u (by omega) as ⟨s', y, l, v, g⟩
  rw [lu] at l v g
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 (show y.val.length = 1 from l)
  have lw : w.val.length = 257 := by simp
  refine ⟨s', _, rfl, g, ?_, fun k hk => ?_⟩
  · rw [u3, List.getElem!_setSlice!_middle _ _ _ _ (by rw [hz]; simp; omega), Nat.sub_self]
    simpa using v 0 (by omega)
  · rw [u3, List.getElem!_setSlice!_same _ _ _ _ (by rw [hz]; simp; omega)]
theorem kept_spec (s : mldsa.keccak.Stream) (w : Row) (i : Usize) (hi : i.val < 257) (h : w.val[i.val]!.val / 2 < 2147483548) :
    short.matrix_row_loop1_loop0.body i s w = ok (done (s, w)) := by
  have : short.matrix_row_loop1_loop0.body i s w ⦃ r => r = done (s, w) ⦄ := by
    unfold short.matrix_row_loop1_loop0.body
    step with at_row w i hi as ⟨x, hx⟩
    step with past_spec x as ⟨b, hb⟩
    step as ⟨b1, h1⟩
    rw [if_neg (by rw [h1, hb, hx]; omega)]
    simp
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this
  exact e
theorem redraw_runs {f j} (a : ℕ) (s : mldsa.keccak.Stream) (hs : Gives s f j) (w : Row) (i : Usize) (hi : i.val < 257)
    (h : w.val[i.val]!.val = number (read f (a + 4 * i.val) 4)) : Runs (short.matrix_row_loop1_loop0 s w i) (redraw f a i.val j) fun r q =>
      Gives r.1 f q.2 ∧ r.2.val[i.val]!.val = q.1 ∧ ∀ k, k ≠ i.val → r.2.val[k]! = w.val[k]! := by
  unfold short.matrix_row_loop1_loop0 redraw fits
  split
  · rw [Glaze.loop_turn]
    simp only [kept_spec s w i hi (by omega), bind_tc_ok, Option.elim]
    exact Glaze.Runs.ok ⟨hs, h, fun _ _ => rfl⟩
  let P (x : mldsa.keccak.Stream × Row) (j : ℕ) : Prop := Gives x.1 f j ∧ 2147483548 ≤ x.2.val[i.val]!.val / 2 ∧ ∀ k, k ≠ i.val → x.2.val[k]! = w.val[k]!
  simp only [Option.elim]
  unfold Glaze.firstKept
  split
  · rename_i ex
    have : ∀ n t (x : mldsa.keccak.Stream × Row), t + n = Nat.find ex → P x (j + 4 * t) →
        loop (fun (x : mldsa.keccak.Stream × Row) => short.matrix_row_loop1_loop0.body i x.1 x.2) x ⦃ r => Gives r.1 f (j + 4 * (Nat.find ex + 1)) ∧
          r.2.val[i.val]!.val = number (read f (j + 4 * Nat.find ex) 4) ∧ ∀ k, k ≠ i.val → r.2.val[k]! = w.val[k]! ⦄ := by
      intro n
      induction n with
      | zero =>
        rintro t ⟨s, x⟩ e ⟨p1, p2, p3⟩
        obtain ⟨_, q, s', w', rfl, g, v, o⟩ := spec_imp_exists (again_spec s p1 x i hi p2)
        have k := Nat.find_spec ex
        rw [← e, Nat.add_zero] at k ⊢
        rw [Glaze.loop_turn, q, bind_tc_ok]
        dsimp only
        rw [Glaze.loop_turn, kept_spec s' w' i hi (by rw [v]; by_contra c; simp [c] at k), bind_tc_ok]
        exact (spec_ok _).2 ⟨by rwa [Nat.mul_add, ← Nat.add_assoc], v, fun k c => (o k c).trans (p3 k c)⟩
      | succ n ih =>
        rintro t ⟨s, x⟩ e ⟨p1, p2, p3⟩
        obtain ⟨_, q, s', w', rfl, g, v, o⟩ := spec_imp_exists (again_spec s p1 x i hi p2)
        have k := Nat.find_min ex (show t < Nat.find ex by omega)
        rw [Glaze.loop_turn, q, bind_tc_ok]
        exact ih (t + 1) (s', w') (by omega) ⟨by rwa [Nat.mul_add, ← Nat.add_assoc], by rw [v]; by_contra c; simp [show _ < 2147483548 from not_le.1 c] at k,
          fun k c => (o k c).trans (p3 k c)⟩
    refine Glaze.Runs.some (spec_mono (this _ 0 (s, w) (Nat.zero_add _) ⟨hs, by dsimp only; omega, fun _ _ => rfl⟩) fun r ⟨a, b, c⟩ => ⟨a, ?_, c⟩)
    have k := Nat.find_spec ex
    rw [b]; dsimp only at k; split at k
    · rename_i q; simp [q]
    · simp at k
  · rename_i ex
    unfold Glaze.Runs
    refine Glaze.loop_div _ (fun x => ∃ t, P x (j + 4 * t)) ?_ (s, w) ⟨0, hs, by dsimp only; omega, fun _ _ => rfl⟩
    rintro ⟨s, x⟩ ⟨t, p1, p2, p3⟩
    refine spec_mono (again_spec s p1 x i hi p2) ?_
    rintro _ ⟨s', w', rfl, g, v, o⟩
    refine ⟨_, rfl, t + 1, by rwa [Nat.mul_add, ← Nat.add_assoc], ?_, fun k c => (o k c).trans (p3 k c)⟩
    rw [v]; by_contra c
    exact ex ⟨t, by simp [show _ < 2147483548 from not_le.1 c]⟩

theorem count_spec (w : Row) (n : Usize) (hn : n.val = 190) : short.matrix_row_loop2 ⟨0#usize, n⟩ w (Array.repeat 257#usize 0#u32) ⦃ r =>
    ∀ i < 257, r.val[i]!.val = (sizes.take 190).countP (· ≤ w.val[i]!.val / 2) ⦄ := by
  unfold short.matrix_row_loop2
  have d := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ls : sizes.length = 191 := by simp [sizes]
  refine index_loop _ (fun k (r : Row) => ∀ i < 257, r.val[i]!.val = (sizes.take k).countP (· ≤ w.val[i]!.val / 2)) _ _ _ _ (by simp) (fun i hi => ?_) ?_ ?_
  · rw [Array.repeat_val, getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; exact hi), List.getElem_replicate]; rfl
  · intro j it it' r hj e q
    simp only [short.matrix_row_loop2.body, e, bind_tc_ok, short.matrix_row_loop2_loop0]
    refine spec_bind (fill_loop _ (fun i v => v.val = (sizes.take (j.val + 1)).countP (· ≤ w.val[i]!.val / 2)) _ _ _ (by simp) (by simp [d]) ?_ ?_)
      fun y hy => (spec_ok _).2 ⟨y, rfl, fun i hi => hy.1 i (by simp) (by omega)⟩
    · intro i it it' x _ hi e _ same
      rw [d] at hi
      simp only [short.matrix_row_loop2_loop0.body, e, bind_tc_ok]
      step with at_row x i hi as ⟨u, hu⟩
      step with at_row w i hi as ⟨v, hv⟩
      step as ⟨v2, h2⟩
      step as ⟨t, ht⟩
      step as ⟨c, hc⟩
      step as ⟨z, hz⟩
      step as ⟨x', hx'⟩
      refine ⟨z, ?_, by rw [hx']⟩
      have tv : t.val = sizes[j.val]'(by omega) := by simp [sizes, nats, ht]
      have uv : u.val = (sizes.take j.val).countP (· ≤ w.val[i.val]!.val / 2) := by rw [hu, same _ (.inr le_rfl), q _ hi]
      have ub : u.val ≤ j.val := by rw [uv]; exact List.countP_le_length.trans (by simp)
      have cv : c.val = if t.val ≤ w.val[i.val]!.val / 2 then 1 else 0 := by
        rw [hc, ← hv, show v.val / 2 = v2.val by rw [h2, Nat.shiftRight_eq_div_pow]]
        simp only [UScalar.cast_fromBool_val_eq, ge_iff_le, UScalar.le_equiv]
        split <;> rename_i q <;> simp only [q, decide_true, decide_false] <;> rfl
      rw [hz, core.num.U32.wrapping_add_val_eq, Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; split at cv <;> omega),
        List.take_succ_eq_append_getElem (by omega), List.countP_append, uv, cv, tv]
      simp
    · intro it it' x e
      simp [short.matrix_row_loop2_loop0.body, e]
  · intro it it' r e q
    simp only [short.matrix_row_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, hn ▸ q⟩
theorem signed : ∀ n < 191, ∀ b < 2, (((BitVec.ofNat 32 n ^^^ (0 - BitVec.ofNat 32 b)) - (0 - BitVec.ofNat 32 b)).setWidth 16).toInt =
    (if b = 1 then -1 else 1) * (n : ℤ) := by decide +kernel
theorem sign_spec (w size : Row) (h : ∀ i < 257, size.val[i]!.val = (sizes.take 190).countP (· ≤ w.val[i]!.val / 2)) (out : Slice I16) (ho : out.length = 257) :
    short.matrix_row_loop3 ⟨0#usize, short.DIM⟩ out w size ⦃ r => ints r.val = (List.range 257).map fun i => valueOf w.val[i]!.val ⦄ := by
  unfold short.matrix_row_loop3
  have d := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine index_loop _ (fun k (r : Slice I16) => r.val.length = 257 ∧ ∀ i < k, r.val[i]!.val = valueOf w.val[i]!.val) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    rw [d] at hi
    simp only [short.matrix_row_loop3.body, e, bind_tc_ok, lift]
    step with at_row w i hi as ⟨u, hu⟩
    step with at_row size i hi as ⟨c, hc⟩
    step as ⟨r', hr'⟩
    refine ⟨r', rfl, by simp [hr', h1], fun k hk => ?_⟩
    rw [hr', Slice.set_val_eq, List.getElem!_eq_getElem?_getD]
    by_cases q : k = i.val
    · have cb : c.val < 191 := by rw [hc, h _ hi]; exact lt_of_le_of_lt List.countP_le_length (by simp)
      have := signed c.val cb (u.val % 2) (Nat.mod_lt _ (by norm_num))
      rw [q, List.getElem?_set_self (by omega), Option.getD_some, valueOf, ← h _ hi, ← hc, ← hu, ← this]
      have e1 : BitVec.ofNat 32 c.val = c.bv := by simp
      have e2 : BitVec.ofNat 32 (u.val % 2) = u.bv &&& 1#32 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact (Nat.and_one_is_mod _).symm)
      rw [e1, e2]; rfl
    · rw [List.getElem?_set_ne (Ne.symm q), ← List.getElem!_eq_getElem?_getD, h2 k (by omega)]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [short.matrix_row_loop3.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, List.ext_getElem (by simp [h1]) fun i a b => ?_⟩
    have hi : i < r.val.length := by simpa using a
    simp only [ints, List.getElem_map, List.getElem_range, ← h2 i (by omega), getElem!_pos r.val i hi]

end Refine.GlazeJoined.Rel
