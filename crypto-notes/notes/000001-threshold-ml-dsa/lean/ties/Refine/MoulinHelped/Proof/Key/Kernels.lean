import Refine.MoulinHelped.Core.Proof.Fips.Base
import Refine.MoulinHelped.Proof.Open.Math
import Refine.MoulinHelped.Proof.Points
import Rust.MoulinMajority.Funs.Keygen
open Common Refine.Moulin MoulinMajority
/-! # Sums of key generation that run alike in both fields -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {F : Type} {I : field.Scalar F} {m n : ℕ} {L : Laws I m} {l l' : List F} {f g : ℕ → ZMod m}

theorem rows21 : key.ROWS.val = 21 := by unfold key.ROWS; rfl
theorem seeds12 : key.SEEDS.val = 12 := by unfold key.SEEDS; rfl
theorem quot20 : key.QUOTIENT_BITS.val = 20 := by unfold key.QUOTIENT_BITS; rfl
theorem coords2816 : dist.COORDINATES.val = 2816 := by unfold dist.COORDINATES; rfl
theorem n256 : ntt.N.val = 256 := by unfold ntt.N; rfl
/-- The list holds the n values f. -/
def Row (L : Laws I m) (l : List F) (n : ℕ) (f : ℕ → ZMod m) : Prop := l.length = n ∧ ∀ i (h : i < l.length), L.good l[i] ∧ L.val l[i] = f i
theorem row_iff : Row L l n f ↔ Goods L l ∧ l.map L.val = (List.range n).map f := by
  refine ⟨fun h => ⟨fun x hx => ?_, List.ext_getElem (by simp [h.1]) fun i a b => ?_⟩,
    fun h => ⟨by simpa using congrArg List.length h.2, fun i hi => ⟨h.1 _ (List.getElem_mem hi), ?_⟩⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (h.2 i hi).1
  · simp only [List.getElem_map, List.getElem_range]; exact (h.2 i _).2
  · have e := List.getElem_of_eq h.2 (i := i) (by simpa using hi)
    simpa only [List.getElem_map, List.getElem_range] using e
theorem row_nil (f : ℕ → ZMod m) : Row L [] 0 f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Row.congr (h : Row L l n f) (e : ∀ i < n, f i = g i) : Row L l n g := ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem Row.append {k : ℕ} (h : Row L l n f) (h' : Row L l' k fun i => f (n + i)) : Row L (l ++ l') (n + k) f := by
  refine ⟨by simp [h.1, h'.1], fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h.2 i c
  · rw [List.getElem_append_right (by omega)]
    have := h'.2 (i - l.length) (by simp at hi; omega)
    exact ⟨this.1, this.2.trans (congrArg f (by have := h.1; omega))⟩
theorem Row.push (h : Row L l n f) {x : F} (e : L.good x ∧ L.val x = f n) : Row L (l ++ [x]) (n + 1) f :=
  h.append ⟨rfl, fun i hi => by obtain rfl : i = 0 := by simpa using hi
                                exact e⟩
theorem Row.take (h : Row L l n f) {k : ℕ} (hk : k ≤ n) : Row L (l.take k) k f :=
  ⟨by simp [h.1, hk], fun i hi => by rw [List.getElem_take]; exact h.2 i _⟩
theorem Row.drop (h : Row L l n f) (k : ℕ) : Row L (l.drop k) (n - k) fun i => f (k + i) :=
  ⟨by simp [h.1], fun i hi => by rw [List.getElem_drop]; exact h.2 _ _⟩
theorem Row.at {v : Slice F} (h : Row L v.val n f) (i : Usize) (hi : i.val < n) : Slice.index_usize v i ⦃ x => L.good x ∧ L.val x = f i.val ⦄ := by
  have := h.1
  step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem Row.vec {v : alloc.vec.Vec F} (h : Row L v.val n f) (i : Usize) (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i ⦃ x => L.good x ∧ L.val x = f i.val ⦄ := by
  have := h.1
  step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem row_holds {b : Bool} {L : Laws I (MoulinHelped.modulus b)} {z : Vals} : HoldsIn L b l n z ↔ Row L l n fun k => half b (z k) :=
  holdsIn_iff.trans row_iff.symm
theorem row_p {l : List U64} {z : Vals} : HoldsP l n z ↔ Row fpLaws l n fun k => (z k).1 := holdsIn_p.symm.trans (row_holds (b := false))
theorem row_q {l : List U32} {z : Vals} : HoldsQ l n z ↔ Row fqLaws l n fun k => (z k).2 := holdsIn_q.symm.trans (row_holds (b := true))
theorem dot_rows {a b : List F} (ha : Row L a n f) (hb : Row L b n g) : dotOf L.val a b = ∑ i ∈ range n, f i * g i := by
  rw [dotOf, ha.1, hb.1, min_self, (row_iff.1 ha).2, (row_iff.1 hb).2]
  exact sum_congr rfl fun i hi => by simp [List.getD_eq_getElem?_getD, mem_range.1 hi]

/-- A wide integer mod the field. -/
theorem of_wide_spec (L : Laws I m) (h0 : 0 < m) (hm : m < 2 ^ 60) (w : I64) (hw : |w.val| < 2 ^ 61) :
    keygen.of_wide I w ⦃ r => L.good r ∧ L.val r = (w.val : ZMod m) ⦄ := by
  unfold keygen.of_wide
  step as ⟨i, hi⟩
  have ei : i.val = 2 ^ 62 := by rw [hi]; simp [U64.size, U64.numBits]
  refine spec_bind L.modulus fun i1 h1 => ?_
  step as ⟨i2, h2⟩
  refine spec_bind L.modulus fun i3 h3 => ?_
  have le : i2.val * i3.val ≤ 2 ^ 62 := by rw [h2, h1, h3, ei]; exact Nat.div_mul_le_self ..
  have ge : 2 ^ 62 < i2.val * i3.val + m := by rw [h2, h1, h3, ei]; exact Nat.lt_div_mul_add h0
  step as ⟨i4, h4⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (L.reduce _) fun r ⟨g, e⟩ => ⟨g, ?_⟩
  have c : ((IScalar.hcast .U64 w).val : ℤ) = w.val % 2 ^ 64 := by
    rw [IScalar.hcast_val_eq]; simp [UScalarTy.numBits]; omega
  have s : ((core.num.U64.wrapping_add i4 (IScalar.hcast .U64 w)).val : ℤ) = i4.val + w.val := by
    rw [core.num.U64.wrapping_add_val_eq]
    have := abs_lt.1 hw
    simp only [UScalar.size, UScalarTy.numBits]
    omega
  rw [e, ← Int.cast_natCast, s, h4, h3]; push_cast; simp
theorem wide1301 : key.WIDE ⦃ r => r.val = 1301 ⦄ := by
  have := rows21
  unfold key.WIDE
  refine spec_bind Fips.len_l_spec fun i hi => ?_
  step*
/-- Each value times the weight, less its wide mask, times the sign. -/
theorem less_wide_spec (L : Laws I m) (h0 : 0 < m) (hm : m < 2 ^ 60) {u w : F} (hu : L.good u) (hw : L.good w) {x : Slice F} (hx : Row L x.val 1301 f)
    {wide : Slice I64} (hl : wide.val.length = 1301) (hb : ∀ z ∈ wide.val, |z.val| < 2 ^ 61) :
    keygen.less_wide I u w x wide ⦃ r => Row L (alloc.vec.Vec.val r) 1301 fun i =>
      L.val u * (L.val w * f i - (((ints wide.val).getD i 0 : ℤ) : ZMod m)) ⦄ := by
  have big := Rust.usize_big
  unfold keygen.less_wide keygen.less_wide_loop
  refine spec_bind wide1301 fun _ _ => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind wide1301 fun n hn => span_loop _ (fun i (r : alloc.vec.Vec F) => Row L r.val i fun i =>
    L.val u * (L.val w * f i - (((ints wide.val).getD i 0 : ℤ) : ZMod m))) _ _ _ _ (by simp) (row_nil _)
    (fun i it it' s _ hi e J => ?_) fun it it' s e J => ?_
  · unfold keygen.less_wide_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (hx.at i (by omega)) fun t ht => spec_bind (L.mul _ _ hw ht.1) fun t1 h1 => ?_
    step as ⟨z, hz⟩
    refine spec_bind (of_wide_spec L h0 hm z (hz ▸ hb _ (List.getElem_mem _))) fun t2 h2 => spec_bind (L.sub _ _ h1.1 h2.1) fun t3 h3 =>
      spec_bind (L.mul _ _ hu h3.1) fun t4 h4 => spec_bind (secret_push _ s t4 (by rw [J.1]; omega)) fun o ho =>
      (spec_ok _).2 ⟨o, rfl, ho ▸ J.push ⟨h4.1, ?_⟩⟩
    rw [h4.2, h3.2, h1.2, h2.2, ht.2, hz, List.getD_eq_getElem _ _ (by simp; omega)]; simp [ints]
  · unfold keygen.less_wide_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hn ▸ J⟩
/-- Further values times the weight follow. -/
theorem add_weighted_spec (L : Laws I m) {out : alloc.vec.Vec F} (ho : Row L out.val n f) {w : F} (hw : L.good w) {x : Slice F} {k} (hx : Row L x.val k g)
    (hn : n + k < 2 ^ 20) (e' : ∀ i < k, f (n + i) = L.val w * g i) : keygen.add_weighted I out w x ⦃ r => Row L (alloc.vec.Vec.val r) (n + k) f ⦄ := by
  have big := Rust.usize_big
  have lx : x.len.val = k := by simpa using hx.1
  unfold keygen.add_weighted keygen.add_weighted_loop
  refine span_loop _ (fun i (r : alloc.vec.Vec F) => Row L r.val (n + i) f) _ _ _ _ (by simp) ho (fun i it it' s _ hi e J => ?_) fun it it' s e J => ?_ <;>
    unfold keygen.add_weighted_loop.body <;> simp only [e, bind_tc_ok]
  · exact spec_bind (hx.at i (by omega)) fun t ht => spec_bind (L.mul _ _ hw ht.1) fun t1 h1 => spec_bind (secret_push _ s t1 (by rw [J.1]; omega)) fun o ho =>
      (spec_ok _).2 ⟨o, rfl, ho ▸ J.push ⟨h1.1, by rw [h1.2, ht.2, e' _ (by omega)]⟩⟩
  · exact (spec_ok _).2 ⟨s, rfl, lx ▸ J⟩

/-- Row l of the weights, less 128. -/
theorem small_spec (L : Laws I m) {w : Slice (alloc.vec.Vec U8)} {G : Weights} (hw : owned w.val = List.ofFn fun l => List.ofFn (G l))
    (j n : Usize) (hj : j.val < 21) (hn : n.val = 1280) (v : alloc.vec.Vec F) (hv : v.val = []) :
    keygen.rows_loop0_loop0 I ⟨0#usize, n⟩ w j v ⦃ r => Row L r.val 1280 fun k => ((((G (.ofNat 21 j.val) (.ofNat _ k)).val : ℤ) - 128 : ℤ) : ZMod m) ⦄ := by
  have big := Rust.usize_big
  have wl : w.val.length = 21 := by have := congrArg List.length hw; rwa [owned, List.length_map, List.length_ofFn] at this
  have row : bytes (w.val[j.val]'(by omega)).val = List.ofFn (G (.ofNat 21 j.val)) := by
    have := List.getElem_of_eq hw (i := j.val) (by rw [owned, List.length_map]; omega)
    simp only [owned, List.getElem_map, List.getElem_ofFn] at this
    rw [this]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt hj).symm
  have rl : (w.val[j.val]'(by omega)).val.length = 1280 := by
    have := congrArg List.length row; rwa [bytes_length, List.length_ofFn] at this
  unfold keygen.rows_loop0_loop0
  refine span_loop _ (fun i (r : alloc.vec.Vec F) => Row L r.val i fun k => ((((G (.ofNat 21 j.val) (.ofNat _ k)).val : ℤ) - 128 : ℤ) : ZMod m))
    _ _ _ _ (by simp) (hv ▸ row_nil _) (fun i it it' s _ hi e J => ?_) fun it it' s e J => ?_
  · unfold keygen.rows_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨u, hu⟩
    subst hu
    step as ⟨b, hb⟩
    step as ⟨b2, h2⟩
    have e2 : b2.val = b.val := by
      rw [h2]; simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 b (by scalar_tac)
    step as ⟨b3, h3⟩
    have := J.1
    refine spec_bind (L.small b3) fun t ht => ?_
    step as ⟨o, ho⟩
    refine ⟨o, rfl, ho ▸ J.push ⟨ht.1, ?_⟩⟩
    have := List.getElem_of_eq row (i := i.val) (by rw [bytes_length]; omega)
    simp only [bytes, List.getElem_map, List.getElem_ofFn] at this
    have eb : b.val = (G (.ofNat 21 j.val) (.ofNat _ i.val)).val := by
      rw [hb, ← byte_val, this]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    rw [ht.2, h3, e2, eb]
  · unfold keygen.rows_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hn ▸ J⟩
/-- The sum of row l on the first 1,280 values f. -/
def rowSum (G : Weights) (f : ℕ → ZMod m) (l : ℕ) : ZMod m :=
  ∑ k : Fin (5 * 256), ((((G (.ofNat 21 l) k).val : ℤ) - 128 : ℤ) : ZMod m) * f k
theorem rowSum_eq (G : Weights) (f : ℕ → ZMod m) (l : ℕ) : rowSum G f l =
    ∑ k ∈ range (5 * 256), ((((G (.ofNat 21 l) (.ofNat _ k)).val : ℤ) - 128 : ℤ) : ZMod m) * f k := by
  rw [← Fin.sum_univ_eq_sum_range fun k => ((((G (.ofNat 21 l) (.ofNat _ k)).val : ℤ) - 128 : ℤ) : ZMod m) * f k]
  exact sum_congr rfl fun k _ => by rw [show (Fin.ofNat (5 * 256) k.val) = k from Fin.ext (Nat.mod_eq_of_lt k.isLt)]
/-- The random sums on the values f, each plus its mask. -/
theorem rows_spec (L : Laws I m) {w : Slice (alloc.vec.Vec U8)} {G : Weights} (hw : owned w.val = List.ofFn fun l => List.ofFn (G l))
    {x masks : Slice F} (hx : Row L x.val n f) (hn : 1280 ≤ n) {k : ℕ} (hm : Row L masks.val k g) (hk : 21 ≤ k) :
    keygen.rows I w x masks ⦃ r => Row L (alloc.vec.Vec.val r) 21 fun l => rowSum G f l + g l ⦄ := by
  have big := Rust.usize_big
  have rv := rows21
  have ne : x.val ≠ [] := fun e => by have := hx.1; rw [e] at this; simp at this; omega
  unfold keygen.rows keygen.rows_loop0
  simp only [secret_new, bind_tc_ok, core.slice.Slice.is_empty]
  rw [if_neg (by simpa using ne), bind_tc_ok]
  refine span_loop _ (fun i (r : alloc.vec.Vec F) => Row L r.val i fun l => rowSum G f l + g l) _ _ _ _ (by simp) (row_nil _)
    (fun i it it' s _ hi e J => ?_) fun it it' s e J => ?_
  · unfold keygen.rows_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind Fips.len_l_spec fun i0 _ => spec_bind Fips.len_l_spec fun i1 h1 => spec_bind (small_spec L hw i i1 (by omega) h1 _ rfl) fun sm hs =>
      spec_bind Fips.len_l_spec fun i2 h2 => spec_bind (slice_to x i2 (by rw [hx.1]; omega)) fun s1 e1 => ?_
    have r1 : Row L s1.val 1280 f := by rw [e1, h2]; exact hx.take hn
    have r0 := (deref_val sm).symm ▸ hs
    refine spec_bind (L.dot _ _ (row_iff.1 r0).1 (row_iff.1 r1).1 (by rw [r0.1, r1.1]; omega)) fun t ht =>
      spec_bind (hm.at i (by omega)) fun t1 h1 => spec_bind (L.add _ _ ht.1 h1.1) fun t2 h2 =>
      spec_bind (secret_push _ s t2 (by rw [J.1]; omega)) fun o ho => (spec_ok _).2 ⟨o, rfl, ho ▸ J.push ⟨h2.1, ?_⟩⟩
    rw [h2.2, ht.2, h1.2, dot_rows r0 r1, rowSum_eq]
  · unfold keygen.rows_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, rv ▸ J⟩
theorem rows_nil (w : Slice (alloc.vec.Vec U8)) {x : Slice F} (masks : Slice F) (hx : x.val = []) :
    keygen.rows I w x masks ⦃ r => alloc.vec.Vec.val r = [] ⦄ := by
  unfold keygen.rows keygen.rows_loop0
  simp only [secret_new, bind_tc_ok, core.slice.Slice.is_empty]
  rw [if_pos (by simp [hx]), bind_tc_ok]
  refine span_loop _ (fun _ (r : alloc.vec.Vec F) => r.val = []) _ _ _ _ (by simp) rfl (fun i it it' s _ hi e J => absurd hi (by simp))
    fun it it' s e J => ?_
  unfold keygen.rows_loop0.body
  simp only [e, bind_tc_ok]
  exact (spec_ok _).2 ⟨s, rfl, J⟩
/-- A public value mod P, centred and read mod q. -/
theorem narrow_spec (x : U64) (hx : FpOk x) : keygen.narrow x ⦃ r => FqOk r ∧ fqOf r = ((fpOf x).valMinAbs : Fq) ⦄ := by
  unfold keygen.narrow
  exact spec_bind (fp_centred_spec x hx) fun i hi => hi ▸ fq_from_i64_spec i
end Refine.Helped.Key
