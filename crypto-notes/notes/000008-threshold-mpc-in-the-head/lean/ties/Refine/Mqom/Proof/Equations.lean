import Refine.Mqom.Proof.EquationsTables
import Refine.Mqom.Proof.Shake
import Refine.Mqom.Proof.Tree
/-! equations.rs -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

/-- The crate keeps the lower triangle of a matrix whose other entries are zero. -/
structure EquationOf (q : equations.Equation) (Q : Equation P) : Prop where
  b : Words q.b.val 64 (Q.b.getD · 0)
  length : q.triangle.val.length = 2080
  lower : ∀ r c : Fin P.n, c ≤ r → q.triangle.val[r.val * (r.val + 1) / 2 + c.val]! = word Q.A[r][c]
  upper : ∀ r c : Fin P.n, r < c → Q.A[r][c] = 0

theorem triangle_lt : ∀ r < 64, r * (r + 1) / 2 + r < 2080 := by decide

theorem counters_spec (n : Usize) : equations.expand_loop0 ⟨0#usize, n⟩ (alloc.vec.Vec.new K) ⦃ r =>
    r.val = tab n.val fun t => ⟨.ofNat _ t⟩ ⦄ := by
  refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val = tab k fun t => ⟨.ofNat _ t⟩) _ _ _ _ (by simp) (by simp [tab]) ?_ ?_
  · intro i it it' r hi e hr
    have : r.val.length = i.val := by simp [hr, tab]
    simp only [equations.expand_loop0.body, e, bind_tc_ok, Std.lift]
    step as ⟨g, hg⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', hr, hg, show U128.bv (UScalar.cast .U128 i) = .ofNat 128 i.val from (BitVec.ofNat_toNat ..).symm]
    simp [tab, List.range_succ]
  · intro it it' r e hr
    simp only [equations.expand_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

/-- The equation that a stream of elements gives. -/
def equationOf (next : Nat → L P) : Equation P :=
  ⟨.ofFn fun j => .ofFn fun c => if c ≤ j then next (j * (j + 1) / 2 + c) else 0, .ofFn fun c => next (P.tri + c)⟩

def stream (seed : BitVec 256) (i n : Nat) : List K :=
  tab n fun t => cipher ⟨xof 0 (toBits seed ++ toBits (BitVec.ofNat 16 i)) 128⟩ ⟨.ofNat _ t⟩

theorem ev_equations (seed : BitVec 256) {i : Nat} (hi : i < P.m) : (ev (fns P D) (Selection.Mqom.equations seed))[i] =
    equationOf fun t => elem ((stream seed i P.ne).getD (t / P.eta) 0).val (t % P.eta) := by
  have e (f : Nat → K) (j) : (Vector.ofFn fun t : Fin P.ne => f t).getD j 0 = (tab P.ne f).getD j 0 := by
    by_cases c : j < P.ne <;> simp [Vector.getD, tab, c]
  simp only [Selection.Mqom.equations, ev_tabulate, Vector.getElem_ofFn, ev_bind, ev_pure, ev_enc, ev_hash, stream, ← e]
  rfl

theorem EquationOf.intro (h : Set P p) {q : equations.Equation} {next : Nat → L P} (ht : Words q.triangle.val 2080 next)
    (hb : Words q.b.val 64 fun c => next (2080 + c)) : EquationOf q (equationOf next) := by
  have hn := h.sizes.1
  refine ⟨hb.congr fun c hc => ?_, ht.length, fun r c hc => ?_, fun r c hc => ?_⟩
  · simp [equationOf, Vector.getD, hn, hc, Mqom.Params.tri]
  · have := triangle_lt r (by omega)
    rw [ht.get (by omega)]; simp [equationOf, hc]
  · simp [equationOf, not_le.2 hc]

theorem expand_spec (h : Set P p) (seed : Digest) : equations.expand p seed ⦃ r => r.val.length = P.m ∧
    ∀ i (hi : i < r.val.length) (hi' : i < P.m), EquationOf r.val[i] (ev (fns P D) (Selection.Mqom.equations (dig seed)))[i] ⦄ := by
  have hm := h.sizes.2.2.2.2.2.2.2.1
  have hb := h.width
  unfold equations.expand params.VARIABLES
  step with bits_spec h as ⟨b, hb'⟩
  step as ⟨w, hw⟩
  have hw : P.b = 8 * w.val ∧ P.ne = 134 * w.val ∧ 0 < w.val ∧ w.val ≤ 2 := by
    rw [hw, hb']; cases h <;> decide
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have h3 : i3.val = 2080 := by omega
  step as ⟨t, ht⟩
  rw [h3] at ht
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨n, hn⟩
  have hn : n.val = P.ne := by omega
  step with counters_spec as ⟨c, hc⟩
  step with equations_spec h as ⟨m, hm'⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec equations.Equation) => r.val.length = k ∧ ∀ i (hi : i < r.val.length) (hi' : i < P.m),
    EquationOf r.val[i] (ev (fns P D) (Selection.Mqom.equations (dig seed)))[i]) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' r hi e ⟨hl, hr⟩
    have lc : c.val.length = P.ne := by simp [hc, hn, tab]
    simp only [equations.expand_loop1.body, e, bind_tc_ok, Std.lift]
    step with xof_spec as ⟨s, hs⟩
    step with shake_absorb_spec as ⟨s1, _, hs1⟩
    step with shake_absorb_spec as ⟨s2, _, hs2⟩
    step with shake_finish_spec as ⟨o, ho, ho'⟩
    step with xof_bytes_spec as ⟨y, _, hy⟩
    step as ⟨key, hkey⟩
    step as ⟨k, _⟩
    step with encrypt_spec as ⟨v, hv⟩
    have lv : v.deref.val.length = P.ne := by simp [alloc.vec.Vec.deref, hv, lc]
    step with append_spec (.with_capacity U8 k) _ (by rw [lv]; simp [alloc.vec.Vec.with_capacity]; have := Usize.cMax_bound_concrete.1; omega) as ⟨x, hx, lx⟩
    replace lx : x.val.length = 16 * P.ne := by simpa [alloc.vec.Vec.with_capacity, lv] using lx
    replace hx : bits x.val = (stream (dig seed) i.val P.ne).flatMap (toBits ·.val) := by
      have : key = ⟨xof 0 (toBits (dig seed) ++ toBits (BitVec.ofNat 16 i.val)) 128⟩ := by
        rw [hkey, hy, ho, ho', bits_output (d := 128) _ (by simp), hs2, hs1, hs, toBits_dig, ← cast16, ← u16_to_le]
        simp [xof, TfCore.ofBits_take]
      simp [hx, alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref, hv, hc, hn, stream, tab, this, List.flatMap_map]
    step as ⟨a, ha, la⟩
    step with parse_spec h a le_rfl as ⟨tri, htri⟩
    step as ⟨a', ha', la'⟩
    step with parse_spec h a' le_rfl as ⟨u, hu⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', hl], fun j hj hj' => ?_⟩
    simp only [hr', List.getElem_append]
    split
    · exact hr ..
    obtain rfl : j = i.val := by simp [hr'] at hj; omega
    replace la : a.val.length = 2080 * w.val := ht ▸ la
    replace la' : a'.val.length = 64 * w.val := by simp only [Slice.length, alloc.vec.Vec.length] at la'; omega
    have div (k : Nat) : 8 * (k * w.val) / P.b = k := by
      rw [hw.1, Nat.mul_div_mul_left _ _ (by omega), Nat.mul_div_cancel _ hw.2.2.1]
    have le {k j : Nat} (hj : j < k) : P.b * j + P.b ≤ 8 * (k * w.val) := by
      rw [Nat.mul_comm k, ← Nat.mul_assoc, ← hw.1]; exact Nat.mul_le_mul_left _ hj
    rw [la, div] at htri; rw [la', div] at hu
    rw [List.getElem_singleton, ev_equations]
    refine .intro h (htri.congr fun k hk => ?_) (hu.congr fun k hk => ?_) <;> rw [← elem_blocks h, ← hx, elem, extract_ofBits _ (le hk)]
    · rw [ha, List.slice_zero_j, bits_take, List.drop_take, TfCore.ofBits_take _ (by have := le hk; omega)]
    · rw [ha', bits_drop, List.drop_drop]; congr 3; grind
  · rintro it it' r e ⟨hl, hr⟩
    simp only [equations.expand_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl.trans hm', hr⟩

variable {s : equations.Vectors} {count : Nat} {v : Nat → Vector (L P) P.n} {q : equations.Equation} {Q : Equation P}

theorem entry_spec (h : Set P p) (hq : EquationOf q Q) (r c : Usize) (hr : r.val < 64) (hc : c.val ≤ r.val) :
    q.entry r c ⦃ y => y = word (entry Q.A r.val c.val) ⦄ := by
  have := h.sizes.1
  have := triangle_lt _ hr
  have := hq.length
  have : r.val * (r.val + 1) ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
  have e := hq.lower ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ hc
  unfold equations.Equation.entry
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [hi] at hj
  step as ⟨k, hk⟩
  step as ⟨t, ht⟩
  step as ⟨y, hy⟩
  rw [entry, dite_eq_left (by omega), hy, ← getElem!_pos, ht, hk, hj]; exact e

theorem EquationOf.zero (hq : EquationOf q Q) {r c : Nat} (h : r < c) : entry Q.A r c = 0 := by
  unfold entry; split
  exacts [hq.upper ⟨r, by omega⟩ ⟨c, by omega⟩ h, rfl]

theorem add_row_spec (h : Set P p) (hs : VectorsOf p s count v) (hq : EquationOf q Q) {sum : Slice U16} {x : Nat → L P}
    (hx : Words sum.val count x) (r : Usize) (hr : r.val < 64) :
    s.add_row sum q r ⦃ y => Words y.val count fun e => x e + (mulVec Q.A (v e)).getD r.val 0 ⦄ := by
  have hn := h.sizes.1
  unfold equations.Vectors.add_row
  step as ⟨i, hi⟩
  refine sum_loop Slice.val (fun c e => entry Q.A r.val c * (v e).getD c 0) _ _ _ _ (by simp) hx (fun e _ => ?_) ?_ ?_
  · rw [mulVec_at _ _ (by omega), total_split (show i.val ≤ P.n by omega),
      total_zeros (k := _ - i.val) fun c _ => by rw [hq.zero (by omega), L.zero_mul]]
    simp [L.add_zero]
  · intro c it it' y g _ hc e hy
    simp only [equations.Vectors.add_row_loop.body, e, bind_tc_ok]
    step with entry_spec h hq r c hr (by omega) as ⟨f, hf⟩
    rw [hf]
    step with vectors_add_spec h hs hy _ c (by omega) as ⟨y', hy'⟩
    exact ⟨_, rfl, hy'⟩
  · intro it it' r e
    simp only [equations.Vectors.add_row_loop.body, e, bind_tc_ok]; rfl

theorem add_column_spec (h : Set P p) (hs : VectorsOf p s count v) (hq : EquationOf q Q) {sum : Slice U16} {x : Nat → L P}
    (hx : Words sum.val count x) (c : Usize) (hc : c.val < 64) :
    s.add_column sum q c ⦃ y => Words y.val count fun e => x e + (mulVecT Q.A (v e)).getD c.val 0 ⦄ := by
  have hn := h.sizes.1
  unfold equations.Vectors.add_column params.VARIABLES
  refine sum_loop Slice.val (fun r e => entry Q.A r c.val * (v e).getD r 0) _ _ _ _ (by scalar_tac) hx (fun e _ => ?_) ?_ ?_
  · rw [mulVecT_at _ _ (by omega), total_split (show c.val ≤ P.n by omega),
      total_zeros (k := c.val) fun r hr => by rw [hq.zero hr, L.zero_mul]]
    simp [L.zero_add, hn]
  · intro r it it' y g _ hr e hy
    have hr : r.val < 64 := by simpa using hr
    simp only [equations.Vectors.add_column_loop.body, e, bind_tc_ok]
    step with entry_spec h hq r c hr (by omega) as ⟨f, hf⟩
    rw [hf]
    step with vectors_add_spec h hs hy _ r hr as ⟨y', hy'⟩
    exact ⟨_, rfl, hy'⟩
  · intro it it' r e
    simp only [equations.Vectors.add_column_loop.body, e, bind_tc_ok]; rfl

theorem times_spec (h : Set P p) (hs : VectorsOf p s count v) (hq : EquationOf q Q) :
    s.times q ⦃ r => Lanes r.val count fun e => mulVec Q.A (v e) ⦄ := by
  have ⟨_, hn, _, h1, _⟩ := hs
  unfold equations.Vectors.times params.VARIABLES
  step with times_count 64#usize hn h1 (by simp) as ⟨n, hn'⟩
  step as ⟨z, hz, _⟩
  refine words_loop alloc.vec.Vec.val (· * count) (fun _ => 0) _ _ _ (by simpa [hn'] using (Words.zeros hz).start) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < 64 := by simpa using hi
    simp only [equations.Vectors.times_loop.body, e, bind_tc_ok]
    step with times_count i hn h1 (by omega) as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step with times_count i1 hn h1 (by omega) as ⟨b, hb⟩
    rw [hi1] at hb
    step with vec_block (k := count) a b (ha ▸ hr) (by rw [ha, hb, Nat.succ_mul]) (hb ▸ Nat.mul_le_mul_right _ hi)
      as ⟨u, back, hu, hback⟩
    step with add_row_spec h hs hq hu i hi as ⟨y, hy⟩
    exact ⟨_, rfl, hb ▸ hback _ (hy.congr fun e he => by simp only [ha, lane he, L.zero_add])⟩
  · intro it it' r e
    simp only [equations.Vectors.times_loop.body, e, bind_tc_ok]; rfl

theorem times_transpose_spec (h : Set P p) (hs : VectorsOf p s count v) (hq : EquationOf q Q) :
    s.times_transpose q ⦃ r => Lanes r.val count fun e => mulVecT Q.A (v e) ⦄ := by
  have ⟨_, hn, _, h1, _⟩ := hs
  unfold equations.Vectors.times_transpose params.VARIABLES
  step with times_count 64#usize hn h1 (by simp) as ⟨n, hn'⟩
  step as ⟨z, hz, _⟩
  refine words_loop alloc.vec.Vec.val (· * count) (fun _ => 0) _ _ _ (by simpa [hn'] using (Words.zeros hz).start) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < 64 := by simpa using hi
    simp only [equations.Vectors.times_transpose_loop.body, e, bind_tc_ok]
    step with times_count i hn h1 (by omega) as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step with times_count i1 hn h1 (by omega) as ⟨b, hb⟩
    rw [hi1] at hb
    step with vec_block (k := count) a b (ha ▸ hr) (by rw [ha, hb, Nat.succ_mul]) (hb ▸ Nat.mul_le_mul_right _ hi)
      as ⟨u, back, hu, hback⟩
    step with add_column_spec h hs hq hu i hi as ⟨y, hy⟩
    exact ⟨_, rfl, hb ▸ hback _ (hy.congr fun e he => by simp only [ha, lane he, L.zero_add])⟩
  · intro it it' r e
    simp only [equations.Vectors.times_transpose_loop.body, e, bind_tc_ok]; rfl

theorem dot_b_spec (h : Set P p) (hs : VectorsOf p s count v) (hq : EquationOf q Q) :
    s.dot_b q ⦃ r => Words r.val count fun e => Selection.Mqom.dot Q.b (v e) ⦄ := by
  have := hq.b.length
  unfold equations.Vectors.dot_b params.VARIABLES
  step as ⟨z, hz, _⟩
  refine sum_loop alloc.vec.Vec.val (fun i e => Q.b.getD i 0 * (v e).getD i 0) _ _ _ _ (by simp) (Words.zeros (hs.2.1 ▸ hz))
    (fun e _ => by simp [dot_total, L.zero_add, h.sizes.1]) ?_ ?_
  · intro i it it' y g _ hi e hy
    simp only [equations.Vectors.dot_b_loop.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    step as ⟨f, hf⟩
    rw [hf, hq.b.getElem]
    step with vectors_add_spec (sum := y.slice) h hs hy _ i (by simpa using hi) as ⟨y', hy'⟩
    exact ⟨_, rfl, hy'⟩
  · intro it it' r e
    simp only [equations.Vectors.dot_b_loop.body, e, bind_tc_ok]; rfl

theorem Lanes.add (h : Set P p) {l} {u : Nat → Vector (L P) P.n}
    (hl : Words l (64 * count) fun t => (u (t % count)).getD (t / count) 0 + (v (t % count)).getD (t / count) 0) :
    Lanes l count fun e => u e + v e := by
  refine hl.congr fun t ht => ?_
  have : t / count < P.n := h.sizes.1 ▸ Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ ht)
  simp [Vector.getD, this]

theorem dots_spec (h : Set P p) {a b : Slice U16} {u : Nat → Vector (L P) P.n} (h0 : 0 < count) (h1 : count ≤ 2 ^ 16)
    (ha : Lanes a.val count u) (hb : Lanes b.val count v) :
    equations.dots p.field a b ⦃ r => Words r.val count fun e => Selection.Mqom.dot (u e) (v e) ⦄ := by
  have := ha.length
  unfold equations.dots params.VARIABLES
  step as ⟨c, hc⟩
  have hc : c.val = count := by scalar_tac
  step as ⟨z, hz, _⟩
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step with add_products_spec (sum := z.slice) h (Words.zeros (hz.trans (by simp [this]))) ha hb as ⟨y, hy⟩
  step as ⟨z', hz', _⟩
  refine sum_loop alloc.vec.Vec.val (fun i e => (u e).getD i 0 * (v e).getD i 0) _ _ _ _ (by simp) (Words.zeros (hc ▸ hz'))
    (fun e _ => by simp [dot_total, L.zero_add, h.sizes.1]) ?_ ?_
  · intro i it it' r g _ hi e hr
    have hi : i.val < 64 := by simpa using hi
    simp only [equations.dots_loop.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    step with times_count i hc h1 (by omega) as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step with times_count i1 hc h1 (by omega) as ⟨b, hb⟩
    rw [hi1] at hb
    step with vec_range (l := ⟨y⟩) (k := count) hy a b (by rw [ha, hb, Nat.succ_mul]) (hb ▸ Nat.mul_le_mul_right _ hi) as ⟨w, hw⟩
    step with add_spec (sum := r.slice) hr hw as ⟨r', hr'⟩
    exact ⟨_, rfl, hr'.congr fun e he => by simp only [ha, lane he, L.zero_add]⟩
  · intro it it' r e
    simp only [equations.dots_loop.body, e, bind_tc_ok]; rfl

theorem interleave_spec (h : Set P p) {l : Slice (Std.Array U16 64#usize)} (h1 : l.val.length ≤ 2 ^ 16)
    (hl : ∀ e (he : e < l.val.length), Words l.val[e].val 64 ((v e).getD · 0)) :
    equations.interleave l ⦃ r => Lanes r.val l.val.length v ⦄ := by
  unfold equations.interleave params.VARIABLES
  step as ⟨n, hn⟩
  have hn : n.val = 64 * l.val.length := by simpa using hn
  step as ⟨z, hz, _⟩
  refine words_loop alloc.vec.Vec.val (·) (fun _ => 0) _ _ _ (Words.zeros (hn ▸ hz)).start hn.ge ?_ ?_
  · intro i it it' r hi e hr
    have := hr.length
    have : i.val / l.val.length < 64 := Nat.div_lt_of_lt_mul (by omega)
    have : i.val % l.val.length < l.val.length := Nat.mod_lt _ (by omega)
    simp only [equations.interleave_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    simp only [Slice.len_val, Slice.length] at ha hb
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    subst hx
    exact hr.set (by rw [hy, (hl _ _).getElem, ha, hb])
  · intro it it' r e
    simp only [equations.interleave_loop.body, e, bind_tc_ok]; rfl

end Refine.Mqom
