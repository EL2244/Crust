import Refine.Mqom.Proof.Blocks
import Refine.Mqom.Proof.FieldWords
import Refine.Mqom.Proof.FieldProduct
/-! field.rs -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem reduce_spec (x : U16) : field.fold x ⦃ y => y.bv = fold x.bv ⦄ := by
  unfold field.fold
  step*
  simp [fold, *]

theorem mul256_spec {a b : U16} {x y : GF 8} (ha : a.bv = wide x) (hb : b.bv = wide y) :
    field.mul256 a b ⦃ c => c.bv = wide (x * y) ⦄ := by
  have m (u k v l : U16) (hk : k.val ≤ 255) (hl : l.val ≤ 255) :
      (u &&& k) * (v &&& l) ⦃ w => w.bv = (u.bv &&& k.bv) * (v.bv &&& l.bv) ⦄ := by
    have : (u &&& k).val * (v &&& l).val ≤ 255 * 255 :=
      Nat.mul_le_mul (le_trans (by simpa using Nat.and_le_right) hk) (le_trans (by simpa using Nat.and_le_right) hl)
    exact spec_mono (U16.mul_bv_spec (by scalar_tac)) fun w hw => by simpa using hw.2
  simp only [field.mul256, Std.lift, bind_tc_ok]
  iterate 9 step with m
  iterate 2 step with reduce_spec
  rw [← product_wide, ← ha, ← hb]
  simp [product, *]

theorem mul65536_spec (a b : U16) : field.mul65536 a b ⦃ c => c.bv = mul16 a.bv b.bv ⦄ := by
  simp only [field.mul65536, Std.lift, bind_tc_ok]
  step as ⟨a1, _, ha⟩
  step as ⟨b1, _, hb⟩
  have la : (a &&& 255#u16).bv = _ := low_wide a.bv
  have lb : (b &&& 255#u16).bv = _ := low_wide b.bv
  replace ha := ha.trans (high_wide _)
  replace hb := hb.trans (high_wide _)
  step with mul256_spec la lb as ⟨low, h1⟩
  step with mul256_spec ha hb as ⟨high, h2⟩
  step with mul256_spec (b := 32#u16) (y := ⟨0x20⟩) h2 rfl as ⟨i, h3⟩
  step with mul256_spec (x := L.lo a.bv + L.hi a.bv) (y := L.lo b.bv + L.hi b.bv) as ⟨j, h4⟩
  · rw [wide_add, ← la, ← ha]; rfl
  · rw [wide_add, ← lb, ← hb]; rfl
  step as ⟨k, _, hk⟩
  rw [← karatsuba, ← h1, ← h3, ← h4]
  simp [hk]

theorem fast_spec (a b : L .fast) : field.mul256 (word a) (word b) ⦃ c => c = word (a * b) ⦄ :=
  spec_mono (mul256_spec (x := ⟨a.val⟩) (y := ⟨b.val⟩) rfl rfl) fun _ h => u16_ext h
theorem short_spec (a b : L .short) : field.mul65536 (word a) (word b) ⦃ c => c = word (a * b) ⦄ :=
  spec_mono (mul65536_spec _ _) fun _ h => u16_ext h

theorem mul_spec (h : Set P p) (a b : L P) : p.field.mul (word a) (word b) ⦃ c => c = word (a * b) ⦄ := by
  obtain ⟨rfl, e⟩ | ⟨rfl, e⟩ := h.field <;> rw [e]
  exacts [fast_spec a b, short_spec a b]

theorem add_products_spec (h : Set P p) {sum a b : Slice U16} {n} {s x y : Nat → L P}
    (hs : Words sum.val n s) (ha : Words a.val n x) (hb : Words b.val n y) :
    p.field.add_products sum a b ⦃ r => Words r.val n fun i => s i + x i * y i ⦄ := by
  have := hs.length; have := ha.length; have := hb.length
  obtain ⟨rfl, e⟩ | ⟨rfl, e⟩ := h.field <;> rw [e]
  all_goals
    unfold field.Field.add_products
    step*
    refine words_loop Slice.val (·) s _ _ _ hs.start (by scalar_tac) ?_ ?_
    · intro i it it' r hi e hr
      have := hr.length
      simp only [field.Field.add_products_loop0.body, field.Field.add_products_loop1.body, e, bind_tc_ok, Std.lift]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      rw [hu, hv, ha.getElem, hb.getElem]
      first | step with fast_spec as ⟨w, hw⟩ | step with short_spec as ⟨w, hw⟩
      step as ⟨z, hz⟩
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr', Slice.set_val_eq]
      exact hr.set (by rw [hz, hw, hr.getElem, upto_ge le_rfl, word_add])
    · intro it it' r e
      simp only [field.Field.add_products_loop0.body, field.Field.add_products_loop1.body, e, bind_tc_ok]; rfl

theorem dot_spec (h : Set P p) {a b : Slice U16} {n} {x y : Vector (L P) n}
    (ha : Words a.val n (x.getD · 0)) (hb : Words b.val n (y.getD · 0)) :
    p.field.dot a b ⦃ r => r = word (Selection.Mqom.dot x y) ⦄ := by
  have := ha.length; have := hb.length
  obtain ⟨rfl, e⟩ | ⟨rfl, e⟩ := h.field <;> rw [e]
  all_goals
    unfold field.Field.dot
    step*
    refine index_loop _ (fun k r => r = word (total k fun i => x.getD i 0 * y.getD i 0)) _ _ _ _ (by simp) word_zero.symm ?_ ?_
    · rintro i it it' _ hi e rfl
      simp only [field.Field.dot_loop0.body, field.Field.dot_loop1.body, e, bind_tc_ok, Std.lift]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      rw [hu, hv, ha.getElem, hb.getElem]
      first | step with fast_spec as ⟨w, hw⟩ | step with short_spec as ⟨w, hw⟩
      rw [hw, total_succ, word_add]
    · rintro it it' _ e rfl
      simp only [field.Field.dot_loop0.body, field.Field.dot_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [dot_total, show a.len.val = n by scalar_tac]⟩

theorem byte_at (l : List U8) {i : Nat} (hi : i < l.length) : l[i].bv = ofBits 8 ((bits l).drop (8 * i)) := by
  rw [← bits_drop, List.drop_eq_getElem_cons hi, bits_cons, TfCore.ofBits_toBits]

theorem pair_at (l : List U8) {i j : Nat} (e : j = i + 1) (hj : j < l.length) :
    ofBits 16 (bits [l[i], l[j]]) = ofBits 16 ((bits l).drop (8 * i)) := by
  subst e
  rw [← bits_drop, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hj,
    ← TfCore.ofBits_take (k := 8 * 2) (bits (_ :: _ :: List.drop _ _)) le_rfl, ← bits_take]; rfl

/-- `k` is any length that covers the string. -/
theorem parse_spec (h : Set P p) (b : Slice U8) {k : Nat} (hk : 8 * b.val.length ≤ k) :
    p.field.parse b ⦃ r => Words (P := P) r.val (8 * b.val.length / P.b) (elem (ofBits k (bits b.val))) ⦄ := by
  obtain ⟨rfl, e⟩ | ⟨rfl, e⟩ := h.field <;> rw [e]
  all_goals
    simp only [field.Field.parse, field.Field.bits, bind_tc_ok, Mqom.Params.b]
    step as ⟨w, hw⟩
    step as ⟨n, hn⟩
    step as ⟨v, hv, hl⟩
    rw [show 8 * b.val.length / _ = n.val by scalar_tac]
    refine words_loop alloc.vec.Vec.val (·) (fun _ => 0) _ _ _ (Words.zeros hv).start (by scalar_tac) ?_ ?_
    · intro i it it' r hi e hr
      have := hr.length
      simp only [field.Field.parse_loop0.body, field.Field.parse_loop1.body, e, bind_tc_ok, Std.lift]
      step*
      subst_vars
      refine ⟨_, rfl, ?_⟩
      rw [alloc.vec.Vec.set_val_eq]
      refine hr.set (u16_ext ?_)
      first
        | rw [core.convert.num.FromU16U8.from_bv_eq, byte_at]
        | rw [u16_from_le]
          refine (pair_at _ i3_post _).trans ?_
          rw [show 8 * i1.val = 16 * i.val by omega]
      simp only [word_bv, elem, Mqom.Params.b]
      rw [extract_ofBits _ (by scalar_tac)] <;> simp
    · intro it it' r e
      simp only [field.Field.parse_loop0.body, field.Field.parse_loop1.body, e, bind_tc_ok]; rfl

theorem Set.width (h : Set P p) : P.b = 8 ∨ P.b = 16 := by cases h <;> decide

theorem take_word (h : Set P p) (a : L P) : (toBits (word a).bv).take P.b = toBits a.val := by
  have := h.width
  refine List.ext_getElem (by simp; omega) fun i _ hi => ?_
  have : i < 16 := by simp at hi; omega
  simp [toBits, word_bv, this]

theorem serialize_spec (h : Set P p) {a : Slice U16} {n} {x : Vector (L P) n} (hn : n ≤ 2 ^ 22)
    (ha : Words a.val n (x.getD · 0)) :
    p.field.serialize a ⦃ r => bits r.val = toBits (pack x (n * P.b)) ⦄ := by
  have := ha.length
  have := h.width
  unfold field.Field.serialize
  step with bits_spec h as ⟨b, hb⟩
  step as ⟨w, hw⟩
  have hw : P.b = 8 * w.val ∧ w.val ≤ 2 := by scalar_tac
  step
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length ≤ 2 * k ∧
    bits r.val = tab (k * P.b) fun i => (x.getD (i / P.b) 0).val.getLsbD (i % P.b)) _ _ _ _ (by simp)
    (by simp [tab, alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' r hi e ⟨hl, hr⟩
    simp only [field.Field.serialize_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨u, hu⟩
    step as ⟨s, hs, ls⟩
    step with extend_spec as ⟨r', hr'⟩
    refine ⟨_, rfl, by rw [hr', List.length_append, show s.val.length = _ from ls]; omega, ?_⟩
    rw [hr', bits_append, hr, hs, List.slice_zero_j, bits_take, Array.val_to_slice, u16_to_le, ← hw.1, hu, ha.getElem, take_word h]
    simp only [tab, toBits, Nat.add_mul, Nat.one_mul, List.range_add, List.map_append, List.map_map, List.append_cancel_left_eq]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp [Nat.mul_comm i.val, Nat.mul_add_div b_pos, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  · rintro it it' r e ⟨-, hr⟩
    simp only [field.Field.serialize_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, show a.len.val = n by simpa]
    exact List.map_congr_left fun j hj => by simp [pack, List.mem_range.1 hj]

theorem embed_spec (h : Set P p) (x : U8) :
    field.embed x ⦃ y => y = word (Selection.Mqom.lift (P := P) (x.bv.extractLsb' 0 P.base)) ⦄ := by
  unfold field.embed
  step*
  refine u16_ext (.trans ?_ (embedded_eq h.cases x.bv))
  simp [embedded, *]

theorem high_nibble (x : BitVec 8) (k : Nat) : (x >>> 4).extractLsb' 0 k = x.extractLsb' 4 k := by ext; simp

theorem solution_at (h : Set P p) (x : Bits) {t : Nat} (ht : t < 64) :
    (solution (P := P) #v[blockAt x 0, blockAt x 1]).getD t 0 = Selection.Mqom.lift (ofBits P.base (x.drop (4 * t))) := by
  obtain ⟨hn, hb, -⟩ := h.sizes
  simp only [solution, Vector.getD, Vector.toArray_ofFn, Array.getD, Array.size_ofFn, hn.symm ▸ ht, dite_eq_left, Array.getInternal_eq_getElem,
    Array.getElem_ofFn, coord]
  congr 1
  split <;> rename_i c <;> simp only [hb] at c <;> refine (extract_ofBits _ (by rw [hb]; omega)).trans ?_ <;>
    rw [List.drop_drop] <;> congr 2 <;> simp only [hb] <;> omega

theorem embed_all_spec (h : Set P p) (b : Slice U8) (hb : b.val.length = 32) :
    field.embed_all b ⦃ r => Words (P := P) r.val 64
      ((solution #v[blockAt (bits b.val) 0, blockAt (bits b.val) 1]).getD · 0) ⦄ := by
  have := h.sizes.2.1
  unfold field.embed_all
  step as ⟨n, hn⟩
  step as ⟨v, hv, hl⟩
  refine words_loop alloc.vec.Vec.val (2 * ·) (fun _ => 0) _ _ _
    (Words.zeros (by rw [hv, show n.val = 64 by scalar_tac])).start (by scalar_tac) ?_ ?_
  · intro i it it' r hi e hr
    have := hr.length
    simp only [field.embed_all_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with embed_spec h as ⟨lo, hlo⟩
    step as ⟨j, hj⟩
    step as ⟨_, back, _, hb0⟩
    subst hb0
    step as ⟨y, _, hy⟩
    step with embed_spec h as ⟨up, hhi⟩
    step as ⟨j', hj'⟩
    step as ⟨_, back, _, hb1⟩
    subst hb1
    have hi : i.val < 32 := by scalar_tac
    rw [hx, byte_at] at hlo hy
    refine ⟨_, rfl, ?_⟩
    simp only [alloc.vec.Vec.set_val_eq, hj', hj]
    refine (hr.set ?_).set ?_
    · rw [hlo, solution_at h _ (by omega), extract_ofBits _ (by omega), List.drop_drop]; congr 4; omega
    · rw [hhi, show y.bv = _ from hy, high_nibble,
        solution_at h _ (by omega), extract_ofBits _ (by omega), List.drop_drop]; congr 4; omega
  · intro it it' r e
    simp only [field.embed_all_loop.body, e, bind_tc_ok]; rfl

end Refine.Mqom
