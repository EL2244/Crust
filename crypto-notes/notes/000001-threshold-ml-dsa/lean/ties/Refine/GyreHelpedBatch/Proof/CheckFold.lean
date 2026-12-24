import Refine.GyreHelpedBatch.Proof.CheckNodes
/-! # Columns, products and the vectors at the coin -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

/-- The entries of a type stand for elements of the field of coins. -/
structure Lawful {T : Type} (E : check.Entry T) (R : T → Ext Fq → Prop) : Prop where
  clone : ∀ a, E.coremarkerCopyInst.cloneInst.clone a = ok a
  zero : E.zero ⦃ r => R r 0 ⦄
  plus : ∀ {a b x y}, R a x → R b y → E.plus a b ⦃ r => R r (x + y) ⦄
  scaled : ∀ {a c x z}, R a x → Is c z → E.scaled a c ⦃ r => R r (x.scale z) ⦄
  times : ∀ {a b x y}, R a x → IsCoin b y → E.times a b ⦃ r => IsCoin r (x.mul y) ⦄
  wide : ∀ {a x}, R a x → E.wide a ⦃ r => IsCoin r x ⦄
theorem lawful_coin : Lawful extension.Ext16.Insts.Gyre_helpedCheckEntry IsCoin :=
  ⟨fun _ => rfl, by simpa [extension.Ext16.Insts.Gyre_helpedCheckEntry.zero] using coin_zero, coin_plus, coin_scale, coin_times,
    fun h => by simpa [extension.Ext16.Insts.Gyre_helpedCheckEntry.wide] using h⟩
/-- A word as the first coordinate. -/
def IsBase (a : U32) (x : Ext Fq) : Prop := ∃ z, Is a z ∧ x = .of z
theorem isBase_zero : IsBase 0#u32 0 := ⟨0, rfl, Ext.ev_injective (by simp)⟩
theorem lawful_word : Lawful U32.Insts.Gyre_helpedCheckEntry IsBase := by
  refine ⟨fun _ => rfl, by simpa [U32.Insts.Gyre_helpedCheckEntry.zero] using isBase_zero, ?_, ?_, ?_, ?_⟩
  · rintro a b _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact WP.spec_mono (add_is hx hy) fun r hr => ⟨_, hr, Ext.ev_injective (by simp)⟩
  · rintro a c _ z ⟨x, hx, rfl⟩ hz
    exact WP.spec_mono (mul_is hx hz) fun r hr => ⟨_, hr, Ext.ev_injective (by simp)⟩
  · rintro a b _ y ⟨x, hx, rfl⟩ hy
    exact WP.spec_mono (coin_scale hy hx) fun r hr => by rwa [show (Ext.of x).mul y = y.scale x from Ext.ev_injective (by simp [mul_comm])]
  · rintro a _ ⟨x, hx, rfl⟩
    exact coin_of hx

theorem wipe_any {Z : Type} {inst : zeroize.Zeroize Z} {d : Z} (h : ∀ x, inst.zeroize x = ok d) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v = ok (alloc.vec.Vec.new Z) := by
  have : ∀ l : List Z, zeroize.each inst.zeroize l = ok ⟨List.replicate l.length d, by simp⟩ := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [zeroize.each, h, ih, bind_tc_ok]; rfl
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, this, bind_tc_ok]
theorem vec_set {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ _ back => ∀ a, (back a).val = v.val.set i.val a ⦄ :=
  WP.spec_mono (alloc.vec.Vec.index_mut_usize_spec v i h) fun ⟨_, _⟩ e => by
    intro a
    rw [e.2]
    simp

variable [Wide] {K lo len : ℕ} {x : check.Fold} {T : Type} [Inhabited T] {E : check.Entry T} {R : T → Ext Fq → Prop}
theorem column_new (hE : Lawful E R) (h : IsFold K lo len x) : check.Column.new E x ⦃ c =>
    c.val.length = 2 * K + 1 - 2 * lo ∧ ∀ i < 2 * K + 1 - 2 * lo, R c.val[i]! 0 ⦄ := by
  have := Wide.max
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have b := (nats_cell h.base).1
  have e := (nats_cell h.extra).1
  unfold check.Column.new
  refine WP.spec_bind hE.zero fun t ht => ?_
  step as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec _ t n (hE.clone t) as ⟨v, hv, hv'⟩
  have hn : n.val = 2 * K + 1 - 2 * lo := by simp at hn; omega
  exact ⟨by simp [hv, hn], fun i hi => by rw [hv, getElem!_pos _ _ (by simpa [hn] using hi)]; simpa using ht⟩
theorem entry_spec (hE : Lawful E R) (h : IsFold K lo len x) (v : Slice T) {w : ℕ → Ext Fq} (hl : v.val.length = len)
    (hv : ∀ i < len, R v.val[i]! (w i)) (c p : Usize) (hc : 1 ≤ c.val) (hc' : c.val ≤ K) (hp : p.val ≤ 2 ^ 28) (a : Ext Fq) :
    check.entry E v x c p ⦃ t => R t (chunk K len w a c.val p.val) ⦄ := by
  have := Wide.max
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have hk := h.chunks
  have : p.val * x.chunks.val ≤ 2 ^ 28 * 16 := Nat.mul_le_mul hp (by omega)
  unfold check.entry
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e : i2.val = p.val * K + c.val - 1 := by rw [hi2, hi1, hi, hk]
  rw [chunk, if_neg (show ¬ c.val = 0 by omega), ← e]
  by_cases d : i2.val < len
  · rw [if_pos d, if_pos (by simpa [hl] using d)]
    exact WP.spec_mono (slice_get v i2 (by omega)) fun t ht => ht ▸ hv _ d
  · rw [if_neg d, if_neg (by simpa [hl] using d)]
    exact hE.zero
theorem read_spec (hE : Lawful E R) (h : IsFold K lo len x) (col : alloc.vec.Vec T) (hc : col.val.length = 2 * K + 1 - 2 * lo)
    (v : Slice T) {w : ℕ → Ext Fq} (hl : v.val.length = len) (hv : ∀ i < len, R v.val[i]! (w i)) (p : Usize) (hp : p.val ≤ 2 ^ 28)
    {m a} (hm : R m a) : check.Column.read E col v x p m ⦃ c => c.val.length = 2 * K + 1 - 2 * lo ∧
      ∀ i < K + 1 - lo, R c.val[i]! (chunk K len w a (lo + i) p.val) ⦄ := by
  have := Wide.max
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have hk := h.chunks
  have hf : (UScalar.cast_fromBool .Usize x.masked).val = 1 - lo := by
    have := h.shape.2
    rw [UScalar.cast_fromBool_val_eq]
    cases e : x.masked <;> simp_all
    omega
  have put : check.put_mask col x.masked m ⦃ c => c.val.length = 2 * K + 1 - 2 * lo ∧
      ∀ i < 1 - lo, R c.val[i]! (chunk K len w a (lo + i) p.val) ⦄ := by
    have := h.shape.2
    unfold check.put_mask
    split
    · rename_i d
      obtain rfl := this.1 d
      simp only [alloc.vec.Vec.index_mut_slice_index]
      step with vec_set col 0#usize (by simp; omega) as ⟨u, back, hb⟩
      refine ⟨by simp [hb, hc], fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      rw [hb, get_set (by omega)]
      simpa [chunk] using hm
    · rename_i d
      exact ⟨hc, fun i hi => absurd (this.2 (by omega)) d⟩
  simp only [check.Column.read, Std.lift, bind_tc_ok]
  step with put as ⟨c, c1, c2⟩
  step as ⟨i, hi⟩
  unfold check.Column.read_loop
  refine WP.spec_bind (index_loop _ (fun k (s : alloc.vec.Vec T) => 1 ≤ k ∧ s.val.length = 2 * K + 1 - 2 * lo ∧
    ∀ i < k - lo, R s.val[i]! (chunk K len w a (lo + i) p.val)) (fun s => s.val.length = 2 * K + 1 - 2 * lo ∧
      ∀ i < K + 1 - lo, R s.val[i]! (chunk K len w a (lo + i) p.val)) _ _ _ (by simp; omega) ⟨by simp, c1, c2⟩ ?_ ?_)
    fun r hr => by simpa using hr
  · rintro j it it' s hj e ⟨g0, g1, g2⟩
    simp only [check.Column.read_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
    step with entry_spec hE h v hl hv j p g0 (by omega) hp a as ⟨t, ht⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e4 : i3.val = j.val - lo := by omega
    step with vec_set s i3 (by omega) as ⟨u, back, hb⟩
    refine ⟨_, rfl, by omega, by simp [hb, g1], fun n hn => ?_⟩
    rw [hb, get_set (by omega)]
    split_ifs with d
    · rwa [show lo + n = j.val by omega]
    · exact g2 n (by omega)
  · rintro it it' s e ⟨-, g⟩
    simp only [check.Column.read_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [hi, hk] at g⟩
theorem extend_spec (hE : Lawful E R) (h : IsFold K lo len x) (col : alloc.vec.Vec T) (hc : col.val.length = 2 * K + 1 - 2 * lo)
    {f : ℕ → Ext Fq} (hf : ∀ i < K + 1 - lo, R col.val[i]! (f (lo + i))) : check.Column.extend E col x ⦃ c =>
      c.val.length = 2 * K + 1 - 2 * lo ∧
      ∀ i < 2 * K + 1 - 2 * lo, R c.val[i]! (interp lo (K + 1 - lo) f (.of ((lo + i : ℕ) : Fq))) ⦄ := by
  have := Wide.max
  have hq : 100 < q := by decide
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have b := (nats_cell h.base).1
  have e := (nats_cell h.extra).1
  have hx := List.forall₂_iff_get.1 h.ext
  have lx : x.ext.val.length = K - lo := by simpa using hx.1
  have row (j : ℕ) (hj : j < K - lo) : Holds x.ext.val[j]!.val ((List.range' lo (K + 1 - lo)).map fun b : ℕ =>
      nodeWeight lo (K + 1 - lo) b (.of ((K + 1 + j : ℕ) : Fq)) 0) := by
    have := hx.2 j (by omega) (by simpa using hj)
    rw [getElem!_pos _ _ (by omega)]
    simpa using this
  unfold check.Column.extend check.Column.extend_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec T) => s.val.length = 2 * K + 1 - 2 * lo ∧
    (∀ i < K + 1 - lo, R s.val[i]! (f (lo + i))) ∧
    ∀ i < K + 1 - lo + k, R s.val[i]! (interp lo (K + 1 - lo) f (.of ((lo + i : ℕ) : Fq)))) _ _ _ _ (by simp)
    ⟨hc, hf, fun i hi => ?_⟩ ?_ ?_
  · rw [interp_node (by omega) (by simp at hi ⊢; omega)]
    exact hf i (by simpa using hi)
  · rintro j it it' s hj e' ⟨g1, g2, g3⟩
    have hj : j.val < K - lo := by simpa [e] using hj
    have r1 := row _ hj
    have r2 : x.ext.val[j.val]!.val.length = K + 1 - lo := by simpa using r1.length
    have inner (t : T) (ht : R t 0) : check.Column.extend_loop0_loop0 E ⟨0#usize, x.base.len⟩ s x.ext j t ⦃ s' u => s' = s ∧
        R u (interp lo (K + 1 - lo) f (.of ((K + 1 + j.val : ℕ) : Fq))) ⦄ := by
      unfold check.Column.extend_loop0_loop0
      refine index_loop _ (fun k (z : alloc.vec.Vec T × T) => z.1 = s ∧ R z.2 (∑ b ∈ range k, (f (lo + b)).scale
        (nodeWeight lo (K + 1 - lo) (lo + b) (.of ((K + 1 + j.val : ℕ) : Fq)) 0))) _ _ _ _ (by simp) ⟨rfl, by simpa using ht⟩ ?_ ?_
      · rintro i it it' ⟨s', u⟩ hi e ⟨rfl, g⟩
        have hi : i.val < K + 1 - lo := by simpa [b] using hi
        dsimp only at *
        simp only [check.Column.extend_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
        step with vec_get s' i (by omega) as ⟨t, et⟩
        step with vec_get x.ext j (by omega) as ⟨v1, ev⟩
        step with vec_get v1 i (by rw [ev]; omega) as ⟨c, ec⟩
        have hc : Is c (nodeWeight lo (K + 1 - lo) (lo + i.val) (.of ((K + 1 + j.val : ℕ) : Fq)) 0) := by
          have := r1.get (i := i.val) (by simpa using hi)
          rw [ec, ev]
          simpa using this
        step with hE.scaled (et ▸ g2 _ hi) hc as ⟨t1, h1⟩
        step with hE.plus g h1 as ⟨t2, h2⟩
        exact ⟨_, rfl, rfl, by rwa [sum_range_succ]⟩
      · rintro it it' ⟨s', u⟩ e ⟨rfl, g⟩
        simp only [check.Column.extend_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        exact ⟨_, rfl, rfl, by rw [interp_of]; simpa [b] using g⟩
    simp only [check.Column.extend_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
    refine WP.spec_bind hE.zero fun t ht => ?_
    step with inner t ht as ⟨s', u, es, hu⟩
    subst es
    step as ⟨i, hi⟩
    have hi : i.val = K + 1 - lo + j.val := by simpa [b] using hi
    step with vec_set s' i (by omega) as ⟨u', back, hb⟩
    refine ⟨_, rfl, by simp [hb, g1], fun n hn => ?_, fun n hn => ?_⟩
    · rw [hb, get_set (by omega), if_neg (by omega)]; exact g2 n hn
    · rw [hb, get_set (by omega)]
      split_ifs with d
      · rwa [show lo + n = K + 1 + j.val by omega]
      · exact g3 n (by omega)
  · rintro it it' s e' ⟨g1, -, g3⟩
    simp only [check.Column.extend_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, g1, fun i hi => g3 i (by simp [e]; omega)⟩
theorem at_shown_spec (h : IsFold K lo len x) (sums : alloc.vec.Vec (extension.Ext 16#usize)) (hc : sums.val.length = 2 * K + 1 - 2 * lo)
    {G : ℕ → Ext Fq} (hs : ∀ j < 2 * K + 1 - 2 * lo, lo + j ≠ K → IsCoin sums.val[j]! (G (lo + j))) :
    check.at_shown x sums ⦃ o => Coins o.val ((shownNodes K lo).map G) ⦄ := by
  have := Wide.max
  obtain ⟨h1, h2, h3, h4⟩ := h.range
  have hk := cast32 x.chunks (by rw [h.chunks]; omega)
  rw [h.chunks] at hk
  unfold check.at_shown check.at_shown_loop
  step with nodes_spec h as ⟨nodes, hn⟩
  obtain ⟨n1, n2⟩ := nats_cell hn
  step as ⟨i1, e1⟩
  refine index_loop _ (fun k (z : alloc.vec.Vec _ × alloc.vec.Vec _) => z.1 = sums ∧ z.2.val.length ≤ k ∧
    Coins z.2.val (((List.range' lo k).filter (· ≠ K)).map G)) _ _ _ _ (by simp)
    ⟨rfl, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity, Coins]⟩ ?_ ?_
  · rintro i it it' ⟨s, o⟩ hi e ⟨rfl, g1, g2⟩
    have hi : i.val < 2 * K + 1 - 2 * lo := by simpa [n1] using hi
    dsimp only at *
    simp only [check.at_shown_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, Std.lift]
    step with vec_get nodes i (by omega) as ⟨u, hu⟩
    have eu : u.val = lo + i.val := hu ▸ n2 _ hi
    by_cases c : lo + i.val = K
    · rw [if_neg (by simp [hk, eu, c])]
      exact ⟨_, rfl, rfl, by simp; omega, by simpa [List.range'_concat, List.filter_append, c] using g2⟩
    · rw [if_pos (by simp [hk, eu, c])]
      step with vec_get s i (by omega) as ⟨a, ha⟩
      step as ⟨o', ho⟩
      refine ⟨_, rfl, rfl, by simp [ho]; omega, ?_⟩
      simpa [List.range'_concat, List.filter_append, c, ho] using g2.push (ha ▸ hs _ hi c)
  · rintro it it' ⟨s, o⟩ e ⟨-, -, g⟩
    simp only [check.at_shown_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, by simpa [n1, shownNodes] using g⟩
end Refine.GyreHelpedBatch
