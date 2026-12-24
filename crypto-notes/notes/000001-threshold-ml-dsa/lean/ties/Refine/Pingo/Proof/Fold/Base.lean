import Refine.Pingo.Statement.Fold
import Refine.Pingo.Proof.Hash
import Refine.Mldsa.Proof.Wipe
import Common.Threshold.Proof.Fixed
/-! # Lists of elements, the coins of a level, and the small maps -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Scalar

theorem add_is {a b x y} (ha : Is a x) (hb : Is b y) : Fe.Insts.CoreOpsArithAddFeFe.add a b ⦃ r => Is r (x + y) ⦄ :=
  ha.2 ▸ hb.2 ▸ add_spec a b ha.1 hb.1
theorem sub_is {a b x y} (ha : Is a x) (hb : Is b y) : Fe.Insts.CoreOpsArithSubFeFe.sub a b ⦃ r => Is r (x - y) ⦄ :=
  ha.2 ▸ hb.2 ▸ sub_spec a b ha.1 hb.1
theorem mul_is {a b x y} (ha : Is a x) (hb : Is b y) : Fe.Insts.CoreOpsArithMulFeFe.mul a b ⦃ r => Is r (x * y) ⦄ :=
  ha.2 ▸ hb.2 ▸ mul_spec a b
theorem encode_is {a x} (ha : Is a x) : Fe.encode a ⦃ r => bytes r.val = putF x ⦄ := ha.2 ▸ encode_spec a ha.1
theorem Is.congr {a x y} (h : Is a x) (e : x = y) : Is a y := e ▸ h

/-- The first n places of l hold the elements X. -/
def Upto (l : List Fe) (n : ℕ) (X : ℕ → F) : Prop := n ≤ l.length ∧ ∀ i < n, Is l[i]! (X i)
theorem Upto.get {l n X} (h : Upto l n X) {i : ℕ} (hi : i < n) (hl : i < l.length) : Is l[i] (X i) := by
  rw [← getElem!_pos l i hl]; exact h.2 i hi
theorem Upto.congr {l n X} (h : Upto l n X) {m Y} (hm : m ≤ n) (e : ∀ i < m, X i = Y i) : Upto l m Y :=
  ⟨hm.trans h.1, fun i hi => e i hi ▸ h.2 i (by omega)⟩
theorem Upto.set {l n X} (h : Upto l n X) (i : ℕ) {y w} (hy : Is y w) : Upto (l.set i y) n (Function.update X i w) := by
  refine ⟨by simpa using h.1, fun j hj => ?_⟩
  have hl : j < l.length := lt_of_lt_of_le hj h.1
  rw [getElem!_pos _ _ (by simpa using hl), List.getElem_set]
  by_cases e : i = j
  · subst e; simpa using hy
  · rw [if_neg e, Function.update_of_ne (Ne.symm e)]; exact h.get hj hl
theorem Upto.read {v : alloc.vec.Vec Fe} {n X} (h : Upto v.val n X) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ r => Is r (X i.val) ⦄ := by
  have := h.1
  step as ⟨r, hr⟩
  exact hr ▸ h.get hi _
theorem Upto.write {v : alloc.vec.Vec Fe} {n X} (h : Upto v.val n X) (i : Usize) (hi : i.val < n) :
    v.index_mut_usize i ⦃ _ back => ∀ y w, Is y w →
      (back y).val.length = v.val.length ∧ Upto (back y).val n (Function.update X i.val w) ⦄ := by
  have := h.1
  step as ⟨r, back, _, hb⟩
  rename_i y w hy
  subst hb
  exact ⟨by simp, by simpa using h.set i.val hy⟩
theorem Upto.slice {v : Slice Fe} {n X} (h : Upto v.val n X) (i : Usize) (hi : i.val < n) :
    Slice.index_usize v i ⦃ r => Is r (X i.val) ⦄ := by
  have := h.1
  step as ⟨r, hr⟩
  exact hr ▸ h.get hi _
theorem Upto.array {N} {v : Std.Array Fe N} {n X} (h : Upto v.val n X) (i : Usize) (hi : i.val < n) :
    Array.index_usize v i ⦃ r => Is r (X i.val) ⦄ := by
  have := h.1
  step as ⟨r, hr⟩
  exact hr ▸ h.get hi _
theorem Holds.upto {l x} (h : Holds l x) : Upto l x.length (x[·]!) :=
  ⟨h.length.ge, fun i hi => by rw [getElem!_pos l i (h.length ▸ hi)]; exact h.get i _⟩
theorem Upto.holds {l X} {x : List F} (h : Upto l x.length X) (hl : l.length = x.length) (e : ∀ i (hi : i < x.length), X i = x[i]) :
    Holds l x := by
  refine ⟨fun w hw => ?_, List.ext_getElem (by simpa) fun i h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact (h.get (hl ▸ hi) hi).1
  · rw [List.getElem_map, (h.get h2 (hl ▸ h2)).2, e i h2]
theorem Upto.snoc {l} {pre : List F} {n} (h : Upto l n (pre[·]!)) (hp : pre.length = n) (hl : n < l.length) {y w} (hy : Is y w) :
    Upto (l.set n y) (n + 1) ((pre ++ [w])[·]!) := by
  refine ⟨by simpa using hl, fun j hj => ?_⟩
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_set]
  split_ifs with c
  · subst c; simpa [← hp] using hy
  · refine (h.get (by omega) _).congr ?_
    simp [List.getElem?_append_left (show j < pre.length by omega)]
theorem upto_replicate {a x} (h : Is a x) (n : ℕ) : Upto (List.replicate n a) n fun _ => x :=
  ⟨by simp, fun i hi => by rw [getElem!_pos _ _ (by simpa)]; simpa using h⟩
theorem upto_resize {l x} (h : Holds l x) (n : ℕ) (hn : x.length ≤ n) :
    (l.resize n Fe.ZERO).length = n ∧ Upto (l.resize n Fe.ZERO) n (x.getD · 0) := by
  have hl := h.length
  have e : l.resize n Fe.ZERO = l ++ List.replicate (n - l.length) Fe.ZERO := by
    simp [List.resize, List.take_of_length_le (show l.length ≤ n by omega)]
  have hn' : (l ++ List.replicate (n - l.length) Fe.ZERO).length = n := by simp; omega
  rw [e]
  refine ⟨hn', hn'.ge, fun i hi => ?_⟩
  rw [getElem!_pos _ _ (by omega)]
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]
    refine (h.get i c).congr ?_
    simp [List.getD_eq_getElem?_getD, show i < x.length by omega]
  · rw [List.getElem_append_right (by omega), List.getElem_replicate]
    refine zero_is.congr ?_
    simp [List.getD_eq_getElem?_getD, show x.length ≤ i by omega]

theorem label_named : Named relation.LABEL "pingo/fold" := by
  unfold relation.LABEL; exact named _ (by simp)
theorem ofFn_dig (h : Digest) : List.ofFn (dig h) = bytes h.val := ofFn_fixed 64 _ (by simp)
theorem WIDTH_spec : relation.WIDTH ⦃ r => r.val = 512 ⦄ := by
  unfold relation.WIDTH
  have : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  have := @usize_big
  step as ⟨r, hr⟩
  · rcases System.Platform.numBits_eq with e | e <;> omega
  · rw [hr, ‹relation.LEVELS.val = 9›, Usize.size, Usize.numBits, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with e | e <;> simp [e]

/-- The digest and the coin that a level gives. -/
def lvl (l : ℕ) (h : Dig) (v : F × F) : Dig × F := folds 0 (.level l h v)

theorem level_spec (hx : Laws) (l : Usize) (hl : l.val < 255) (h : Digest) {a b x y} (ha : Is a x) (hb : Is b y) :
    relation.level l h a b ⦃ c h' => Is c (lvl l.val (dig h) (x, y)).2 ∧ dig h' = (lvl l.val (dig h) (x, y)).1 ⦄ := by
  unfold relation.level
  step as ⟨i, hi⟩
  have vi : i.val = l.val := by rw [hi, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
  step as ⟨j, hj⟩
  simp only [lift, bind_tc_ok, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
  step with encode_is ha as ⟨p, hp⟩
  step with encode_is hb as ⟨q, hq⟩
  step with hx.xof _ _ label_named as ⟨s, hs⟩
  · simp
  have e : parts (Array.make 4#usize [(Array.make 1#usize [j]).to_slice, h.to_slice, p.to_slice, q.to_slice]).to_slice.val =
      [[.ofNat 256 (l.val + 1)], List.ofFn (dig h), putF x, putF y] := by
    have : byte j = Fin.ofNat 256 (l.val + 1) := Fin.ext (by simp [hj, vi]; omega)
    rw [ofFn_dig]
    simp [parts, hp, hq, this]
  rw [e] at hs
  simp only [Array.to_slice_mut]
  step with Mldsa.squeeze_spec s h.to_slice hs as ⟨t, u, h1, h2, h3⟩
  have l64 : h.to_slice.val.length = 64 := by simp
  rw [l64] at h1 h2 h3
  step as ⟨c, _, hc, _⟩
  refine ⟨hc, ?_⟩
  simp only [dig, fixed]
  rw [back_val _ _ h1, h2]
  rfl

@[step] theorem lift_spec (v : Slice I128) : relation.lift v ⦃ r => Holds r.val ((ints v.val).map (↑)) ⦄ := by
  unfold relation.lift relation.lift_loop
  refine index_loop _ (fun k x => Holds x.val (((ints v.val).take k).map (↑))) _ _ _ _ (by simp) (by simp [Holds]) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.val.length := by simpa using hi
    have hl : x.val.length = i.val := by rw [hx.length]; simp; omega
    simp only [relation.lift_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨f, hf⟩
    step as ⟨y, hy⟩
    refine ⟨y, rfl, ?_⟩
    rw [hy, List.take_succ_eq_append_getElem (by simpa using hi), List.map_append]
    exact hx.snoc (by simpa [ints, ha] using hf)
  · intro it it' x e hx
    simpa [relation.lift_loop.body, e, List.take_of_length_le] using hx

theorem as_bytes_spec (hw : Words64) (v : Slice I128) (hv : v.length < 2 ^ 56) :
    relation.as_bytes v ⦃ r => bytes r.val = (ints v.val).flatMap put16 ∧ r.length = 16 * v.length ⦄ := by
  unfold relation.as_bytes relation.as_bytes_loop
  have := hw.max
  step as ⟨n, hn⟩
  refine index_loop _ (fun k x => bytes x.val = ((ints v.val).take k).flatMap put16 ∧ x.val.length = 16 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e ⟨hx, hl⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [relation.as_bytes_loop.body, e, lift, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    refine ⟨y, rfl, ?_, by rw [hy]; simp; omega⟩
    rw [hy, List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, bytes_append, hx, to_slice_val, put16_bytes]
    simp [ints, ha]
  · intro it it' x e hx
    simpa [relation.as_bytes_loop.body, e, List.take_of_length_le] using hx

end Refine.Pingo
