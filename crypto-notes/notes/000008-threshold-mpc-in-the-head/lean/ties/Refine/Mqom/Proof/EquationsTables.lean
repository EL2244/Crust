import Refine.Mqom.Proof.EquationsSums
import Refine.Mqom.Proof.Field
/-! equations.rs, the tables of multiples -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}
variable {s : equations.Vectors} {count : Nat} {v : Nat → Vector (L P) P.n}

theorem cast16 (i : Usize) : U16.bv (UScalar.cast .U16 i) = BitVec.ofNat 16 i.val := (BitVec.ofNat_toNat ..).symm

theorem times_count (x : Usize) {y : Usize} (hy : y.val = count) (h1 : count ≤ 2 ^ 16) (hx : x.val ≤ 4096) :
    x * y ⦃ z => z.val = x.val * count ⦄ := by
  have := Nat.mul_le_mul hx h1
  subst hy; exact Usize.mul_spec (by scalar_tac)

section
variable {n k : Nat} {g new old : Nat → L P}

theorem slice_range {l : Slice U16} (h : Words l.val n g) (a b : Usize) (hb : b.val = a.val + k) (hk : b.val ≤ n) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ l ⦃ r => Words r.val k fun i => g (a.val + i) ⦄ := by
  have := h.length
  step as ⟨r, hr, _⟩
  exact hr ▸ h.range hb hk

theorem vec_range {l : alloc.vec.Vec U16} (h : Words l.val n g) (a b : Usize) (hb : b.val = a.val + k) (hk : b.val ≤ n) :
    l.index (core.slice.index.SliceIndexRangeUsizeSlice U16) ⟨a, b⟩ ⦃ r => Words r.val k fun i => g (a.val + i) ⦄ :=
  slice_range h a b hb hk

theorem slice_head {l : Slice U16} (h : Words l.val n g) (b : Usize) (hb : b.val = k) (hk : k ≤ n) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨b⟩ l ⦃ (r : Slice U16) (back : Slice U16 → Slice U16) =>
      Words r.val k g ∧ ∀ r' new, Words r'.val k new → Words (back r').val n (upto k new g) ⦄ := by
  have := h.length
  step as ⟨r, back, hr, _, hback⟩
  refine ⟨by simpa [hr] using h.range (a := 0) (b := b.val) (k := k) (by omega) (by omega), fun r' new hr' => ?_⟩
  simpa [hback] using h.start.block (new := new) (by simpa using hr') (by omega)

theorem vec_block {l : alloc.vec.Vec U16} (a b : Usize) (h : Words l.val n (upto a.val new old)) (hb : b.val = a.val + k)
    (hk : b.val ≤ n) : l.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U16) ⟨a, b⟩
    ⦃ (r : Slice U16) (back : Slice U16 → alloc.vec.Vec U16) => Words r.val k (fun i => old (a.val + i)) ∧
      ∀ r', Words r'.val k (fun i => new (a.val + i)) → Words (back r').val n (upto b.val new old) ⦄ := by
  have := h.length
  step as ⟨r, back, hr, _, hback⟩
  refine ⟨hr ▸ (h.range hb hk).congr fun i _ => upto_ge (by omega), fun r' hr' => ?_⟩
  simpa [hback, hb, alloc.vec.Vec.setSlice!, alloc.vec.Vec.val] using h.block hr' (by omega)
end

theorem add_spec {sum terms : Slice U16} {n} {x y : Nat → L P} (hs : Words sum.val n x) (ht : Words terms.val n y) :
    equations.add sum terms ⦃ r => Words r.val n fun i => x i + y i ⦄ := by
  have := hs.length; have := ht.length
  unfold equations.add
  step
  refine words_loop Slice.val (·) x _ _ _ hs.start (by scalar_tac) ?_ ?_
  · intro i it it' r hi e hr
    have := hr.length
    simp only [equations.add_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', Slice.set_val_eq]
    exact hr.set (by rw [hz, hu, hr.getElem, ht.getElem, upto_ge le_rfl, word_add])
  · intro it it' r e
    simp only [equations.add_loop.body, e, bind_tc_ok]; rfl

theorem tabulate_spec (h : Set P p) {table l : Slice U16} {x : Nat → L P} (j : Usize) (h0 : 0 < count) (h1 : count ≤ 2 ^ 16)
    (ht : table.val.length = 16 * count) (hl : Words l.val count x) (hj : j.val < P.b / 4) :
    equations.tabulate p.field table l j ⦃ r => Words r.val (16 * count) fun t => nibble P (t / count) j.val * x (t % count) ⦄ := by
  have hc : l.len.val = count := by simpa using hl.length
  have : j.val < 4 := by have := h.width; omega
  unfold equations.tabulate
  step as ⟨z, _, hz⟩
  generalize hn : (fun t => nibble P (t / count) j.val * x (t % count)) = new
  have hn (k) {e} (he : e < count) : new (k * count + e) = nibble P k j.val * x e := by
    simp only [← hn, lane he]
  refine index_loop _ (fun k (r : Slice U16) => 0 < k ∧ Words r.val (16 * count) (upto (k * count) new fun _ => 0))
    _ _ _ _ (by simp) ⟨by simp, (Words.zeros (by simp [hz, ht])).congr fun t _ => ?_⟩ ?_ ?_
  · have := @hn 0 t
    grind [upto, nibble_zero]
  · rintro i it it' r hi e ⟨hi0, hr⟩
    have hi : i.val < 16 := by simpa using hi
    have := hr.length
    have : (i.val + 1) * count ≤ 16 * count := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at this
    simp only [equations.tabulate_loop.body, e, bind_tc_ok, Std.lift]
    step with times_count i hc h1 (by omega) as ⟨a, ha⟩
    refine spec_bind (core.slice.Slice.split_at_mut.spec r a (by scalar_tac)) ?_
    rintro ⟨⟨done, rest⟩, back⟩ ⟨-, -, hd, hrest, hback⟩
    dsimp only at hd hrest ⊢
    step as ⟨i1, hi1⟩
    have hd : Words done.val a.val new := hd ▸ (hr.take (by omega)).finish ha.le
    have hrest : Words (P := P) rest.val (16 * count - a.val) fun _ => 0 :=
      hrest ▸ (hr.drop (by omega)).congr fun t _ => upto_ge (by omega)
    have close (rest' : Slice U16) (old' : Nat → L P) (ho : ∀ t, count ≤ t → old' t = 0)
        (hw : Words rest'.val (16 * count - a.val) (upto count (fun t => new (a.val + t)) old')) :
        Words (back (done, rest')).val (16 * count) (upto ((i.val + 1) * count) new fun _ => 0) := by
      rw [(hback _ _ hd.length (by have := hw.length; scalar_tac)).1]
      convert hd.join (old := fun _ => 0) hw ho using 2 <;> [omega; (rw [Nat.add_mul]; omega)]
    split
    · step with slice_head hrest _ hc (by omega) as ⟨u, bk, hu, hbk⟩
      step as ⟨j4, hj4⟩
      step as ⟨f, _, hf⟩
      step as ⟨c, hcv, _⟩
      have hcv : Words c.deref.val count fun _ => nibble P i.val j.val := by
        have : f = word (nibble P i.val j.val) := u16_ext (hf.trans (by rw [cast16, hj4, nibble_word h _ hi _ hj]))
        simp [Words, tab, alloc.vec.Vec.deref, hcv, this, hl.length]
      step with add_products_spec h hu hcv hl as ⟨y, hy⟩
      exact ⟨_, rfl, by omega, close _ _ (fun _ _ => rfl) (hbk _ _ (hy.congr fun t ht => by rw [ha, hn _ ht, L.zero_add]))⟩
    · have hlow : (i &&& i1).val = i.val &&& (i.val - 1) := by simp [hi1]
      have : (i &&& i1).val < i.val := by have := @Nat.and_le_right i.val (i.val - 1); omega
      rename_i hne
      have hne : (i &&& i1).val ≠ 0 := fun c => hne (by scalar_tac)
      generalize i &&& i1 = low at *
      have : (low.val + 1) * count ≤ i.val * count := Nat.mul_le_mul_right _ (by omega)
      have : (i.val - low.val + 1) * count ≤ i.val * count := Nat.mul_le_mul_right _ (by omega)
      step with slice_head hrest _ hc (by omega) as ⟨u, bk, hu, hbk⟩
      step with times_count low hc h1 (by omega) as ⟨b0, hb0⟩
      step as ⟨l1, hl1⟩
      step with times_count l1 hc h1 (by omega) as ⟨b1, hb1⟩
      rw [hl1] at hb1
      step with slice_range (k := count) hd b0 b1 (by rw [hb0, hb1, Nat.succ_mul]) (by omega) as ⟨w, hw⟩
      step with add_spec hu hw as ⟨y, hy⟩
      step with slice_head (hbk _ _ hy) _ hc (by omega) as ⟨u', bk', hu', hbk'⟩
      step as ⟨m, hm, _⟩
      step with times_count m hc h1 (by omega) as ⟨c0, hc0⟩
      step as ⟨m1, hm1⟩
      step with times_count m1 hc h1 (by omega) as ⟨c1, hc1⟩
      rw [hm1] at hc1; rw [hm] at hc0 hc1
      step with slice_range (k := count) hd c0 c1 (by rw [hc0, hc1, Nat.succ_mul]) (by omega) as ⟨w', hw'⟩
      step with add_spec hu' hw' as ⟨y', hy'⟩
      refine ⟨_, rfl, by omega, close _ _ (fun t ht => upto_ge ht) (hbk' _ _ (hy'.congr fun t ht => ?_))⟩
      simp only [upto_lt ht, ha, hb0, hc0, hn _ ht, L.zero_add, ← L.add_mul, hlow, nibble_add h _ hi _ hj]
  · rintro it it' r e ⟨-, hr⟩
    simp only [equations.tabulate_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.finish (by simp)⟩

/-- The tables of multiples of the coordinates of `v 0, …, v (count - 1)`. -/
def VectorsOf (p : params.Params) (s : equations.Vectors) (count : Nat) (v : Nat → Vector (L P) P.n) : Prop :=
  s.field = p.field ∧ s.count.val = count ∧ 0 < count ∧ count ≤ 2 ^ 16 ∧
  Words s.multiples.val (64 * (P.b / 4) * 16 * count) fun t =>
    ⟨BitVec.ofNat _ (t / count % 16 * 16 ^ (t / count / 16 % (P.b / 4)))⟩ * (v (t % count)).getD (t / count / 16 / (P.b / 4)) 0

def multiple (count : Nat) (v : Nat → Vector (L P) P.n) (t : Nat) : L P :=
  nibble P (t / count % 16) (t / count / 16 % (P.b / 4)) * (v (t % count)).getD (t / count / 16 / (P.b / 4)) 0

theorem multiple_at (k : Nat) {x e : Nat} (hx : x < 16) (he : e < count) :
    multiple count v ((k * 16 + x) * count + e) = nibble P x (k % (P.b / 4)) * (v e).getD (k / (P.b / 4)) 0 := by
  simp only [multiple, lane he, lane hx]

theorem vectors_new_spec (h : Set P p) {l : Slice U16} {count} {v : Nat → Vector (L P) P.n} (h0 : 0 < count)
    (h1 : count ≤ 2 ^ 16) (hl : Lanes l.val count v) :
    equations.Vectors.new p.field l ⦃ s => VectorsOf p s count v ⦄ := by
  have := hl.length
  have hw : 0 < P.b / 4 ∧ P.b / 4 ≤ 4 := by have := h.width; omega
  unfold equations.Vectors.new params.VARIABLES
  step as ⟨c, hc⟩
  have hc : c.val = count := by scalar_tac
  step with nibbles_spec h as ⟨w, hw'⟩
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  step with times_count m hc h1 (by omega) as ⟨i4, _⟩
  step as ⟨k, hk⟩
  step as ⟨z, _, hz⟩
  step as ⟨n', hn'⟩
  have loop : equations.Vectors.new_loop ⟨0#usize, n'⟩ p.field l c (alloc.vec.Vec.with_capacity U16 i4) z
      ⦃ (r : alloc.vec.Vec U16) (_ : alloc.vec.Vec U16) => Words r.val (n'.val * 16 * count) (multiple count v) ⦄ := by
    refine index_loop _ (fun i (r : alloc.vec.Vec U16 × alloc.vec.Vec U16) =>
      Words r.1.val (i * 16 * count) (multiple count v) ∧ r.2.val.length = 16 * count) _ _ _ _ (by simp)
      ⟨by simp [Words, tab, alloc.vec.Vec.with_capacity], by scalar_tac⟩ ?_ ?_
    · rintro i it it' ⟨r, t⟩ hi e ⟨hr, ht⟩
      dsimp only at hr ht
      simp only [equations.Vectors.new_loop.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
      step with nibbles_spec h as ⟨w, hw'⟩
      step as ⟨x, hx⟩
      step as ⟨j, hj⟩
      rw [hw'] at hx hj
      have : x.val < 64 := by rw [hx]; exact Nat.div_lt_of_lt_mul (by omega)
      step with times_count x hc h1 (by omega) as ⟨a, ha⟩
      step as ⟨x1, hx1⟩
      step with times_count x1 hc h1 (by omega) as ⟨b, hb⟩
      step with slice_range (k := count) hl a b (by rw [ha, hb, hx1, Nat.succ_mul])
        (hb ▸ Nat.mul_le_mul_right _ (by omega)) as ⟨u, hu⟩
      step with tabulate_spec h j h0 h1 ht hu (hj ▸ Nat.mod_lt _ (by omega)) as ⟨y, hy⟩
      have ly := hy.length
      have : i.val * 16 * count ≤ 4096 * 2 ^ 16 := Nat.mul_le_mul (by omega) h1
      have := hr.length
      have ey : (alloc.vec.Vec.deref ⟨y⟩).val = y.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      step with extend_spec core.clone.CloneU16 r _ (fun _ _ => rfl) (by rw [ey]; scalar_tac) as ⟨r', hr'⟩
      refine ⟨_, rfl, ?_, ly⟩
      rw [hr', ey, show (i.val + 1) * 16 * count = i.val * 16 * count + 16 * count by grind]
      refine hr.append (hy.congr fun q hq => ?_)
      have := multiple_at (v := v) i.val (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hq)) (Nat.mod_lt q h0)
      rw [Nat.add_mul, Nat.add_assoc, Nat.div_add_mod'] at this
      simp only [this, ha, hx, hj, lane (Nat.mod_lt q h0)]
    · rintro it it' ⟨r, t⟩ e ⟨hr, -⟩
      simp only [equations.Vectors.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  step with loop as ⟨r, t, hr⟩
  simp only [Std.lift, bind_tc_ok, tf_core.ct.wipe, alloc.vec.Vec.deref_mut]
  exact (spec_ok _).2 ⟨rfl, hc, h0, h1, by rwa [hn', hw'] at hr⟩

theorem vectors_add_spec (h : Set P p) (hs : VectorsOf p s count v) {sum : Slice U16} {x : Nat → L P} (hx : Words sum.val count x)
    (a : L P) (c : Usize) (hc : c.val < 64) :
    s.add sum (word a) c ⦃ r => Words r.val count fun e => x e + a * (v e).getD c.val 0 ⦄ := by
  obtain ⟨hf, hn, h0, h1, hm⟩ := hs
  replace hm : Words _ _ (multiple count v) := hm
  have hw : 0 < P.b / 4 ∧ P.b / 4 ≤ 4 := by have := h.width; omega
  unfold equations.Vectors.add
  rw [hf]
  step with nibbles_spec h as ⟨w, hw'⟩
  refine sum_loop Slice.val (fun j e => nibble P ((word a).val >>> (4 * j) % 16) j * (v e).getD c.val 0) _ _ _ _ (by simp) hx
    (fun e _ => by simp [← total_mul, hw', nibbles h]) ?_ ?_
  · intro j it it' r y _ hj e hr
    simp only [equations.Vectors.add_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨j4, hj4⟩
    step as ⟨f, hf, _⟩
    have hv : (core.convert.num.FromUsizeU16.from (f &&& 15#u16)).val = (word a).val >>> (4 * j.val) % 16 := by
      simp [hf, hj4, Nat.and_two_pow_sub_one_eq_mod _ 4]
    generalize core.convert.num.FromUsizeU16.from _ = d at *
    have hd : d.val < 16 := hv ▸ Nat.mod_lt _ (by omega)
    step with nibbles_spec h as ⟨w', hw''⟩
    have : c.val * w'.val + w'.val ≤ 64 * w'.val := Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hc
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step with times_count i8 hn h1 (by omega) as ⟨t, ht⟩
    have : i8.val * count + count ≤ 64 * (P.b / 4) * 16 * count := Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ (by omega)
    have : 64 * (P.b / 4) * 16 * count ≤ 4096 * 2 ^ 16 := Nat.mul_le_mul (by omega) h1
    step as ⟨t', ht'⟩
    step with vec_range (k := count) hm t t' (by omega) (by omega) as ⟨u, hu⟩
    step with add_spec hr hu as ⟨r', hr'⟩
    refine ⟨_, rfl, hr'.congr fun e he => ?_⟩
    rw [ht, h8, h7, multiple_at _ hd he, h6, h5, hw'', (lane (by omega) _).1, (lane (by omega) _).2, hv]
  · intro it it' r e
    simp only [equations.Vectors.add_loop.body, e, bind_tc_ok]; rfl

end Refine.Mqom
