import Refine.SeedEngine.Proof.Check.LargeWhole
import Refine.SeedEngine.Proof.Check.Levels
import Refine.SeedEngine.Proof.LargeTerms.Words
/-! # Rows, products and stars over the large prime -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Big
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof (inverse_eq)
open Refine.SeedEngine.Large
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

open Refine.SeedEngine.Batch.Words (wordAt polys)
open Refine.SeedEngine.Batch.Words.Larges (Ls HasL lane_is take_all evaluate_spec)
variable {P : Plan} {s : store.Store} {x : Mem} {L : Line}

theorem wipe_rows (v : alloc.vec.Vec U64) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  obtain ⟨l, h⟩ := Refine.Mldsa.each_returns _ Refine.Mldsa.u64_returns v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, h]
theorem ringsLarge : Rings checkLarge := ⟨nofun, fun _ => ⟨nofun, nofun⟩, nofun, nofun, ⟨nofun, nofun⟩, nofun, fun _ => rfl⟩
theorem lanesLarge : Lanes checkLarge := fun _ _ _ d v h => by
  obtain ⟨e, -, l⟩ := IsVec.largesOf h
  have full : v.There → (v.larges.map Large.inSix).length = _ := fun t => by rw [List.length_map, ← e, List.length_map, l t]
  refine ⟨?_, full⟩
  by_cases t : v.There
  · exact (full t).le
  · rw [not_not.1 t]; exact Nat.zero_le _
/-- Lane i of a vector, as a residue and in the check ring. -/
def at' (v : Vec) (i : ℕ) : Large.Fp := v.larges.getD i 0
theorem in_lane (v : Vec) (i : ℕ) : Large.inSix (at' v i) = (checkLarge.lanes v).getD i 0 := by
  show _ = (v.larges.map Large.inSix).getD i 0
  rw [← Large.inSix_zero, List.getD_map]; rfl
theorem in_entry (h : L.ring = .Large) (v : Vec) (i : ℕ) : Large.inSix (at' v i) = entry checkLarge L v i := by
  rw [in_lane, entry, if_pos (show L.ring = checkLarge.small from h)]
theorem ls_of {m planes c d v} (h : IsVec m planes .Large c d v) (t : v.There) : Ls c (at' v) (wideOf d) := by
  obtain ⟨a, b, l⟩ := h.largesOf
  refine ⟨l t, fun i hi => ⟨Large.redP_get b i, ?_⟩⟩
  have hi : i < (wideOf d).length := l t ▸ hi
  rw [at', ← a, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, getElem!_pos _ i hi]
/-- The words of a wire and of a public vector. -/
theorem point_lanes {β : Type} (hs : Stands P s x) (w : Wire) {c} (h : IsWire P w.val .Large c) (t : (x.points w.val).There)
    {k : Slice U64 → Result β} {post : β → Prop} (hk : ∀ v : Slice U64, Ls c (at' (x.points w.val)) v.val → k v ⦃ post ⦄) :
    (do let d ← store.Store.point s w; let v ← store.Data.wide d; k v) ⦃ post ⦄ :=
  spec_bind (point_is hs w h.1) fun d e => spec_bind (wide_spec d) fun v ev => hk v (ev ▸ ls_of (h.2.1 ▸ h.2.2 ▸ e) t)
theorem public_lanes {β : Type} (hs : Stands P s x) (w : Public) {c} (h : IsShown P w.val .Large c) (t : (x.publics w.val).There)
    {k : Slice U64 → Result β} {post : β → Prop} (hk : ∀ v : Slice U64, Ls c (at' (x.publics w.val)) v.val → k v ⦃ post ⦄) :
    (do let d ← store.Store.public s w; let v ← store.Data.wide d; k v) ⦃ post ⦄ :=
  spec_bind (public_is hs w h.1 h.2.2.2) fun d e => spec_bind (wide_spec d) fun v ev => hk v (ev ▸ ls_of (h.2.1 ▸ h.2.2.1 ▸ e) t)
theorem wire_words (hs : Stands P s x) {w c : ℕ} (h : IsWire P w .Large c) (t : (x.points w).There) :
    HasL s.points.val w c ∧ wordAt Large.Fp s.points.val w = at' (x.points w) := by
  have lt : w < s.points.val.length := hs.points.1 ▸ h.1
  have v := hs.point h.1
  rw [h.2.1, h.2.2] at v
  have e : Words.words s.points.val w = wideOf s.points.val[w]! := by
    rw [Words.words, getElem!_pos _ w lt, List.getElem?_eq_getElem lt]; cases s.points.val[w] <;> rfl
  obtain ⟨a, b, l⟩ := v.largesOf
  refine ⟨⟨⟨lt, e ▸ l t⟩, e ▸ b⟩, funext fun i => ?_⟩
  rw [Words.Larges.wordAt_eq, e, at', ← a]
  generalize wideOf s.points.val[w]! = u
  show Large.resP u[i]! = _
  by_cases k : i < u.length
  · rw [List.getD_eq_getElem _ _ (by simpa using k), List.getElem_map, getElem!_pos u i k]
  · rw [getD_past (by simpa using k), getElem!_neg u i k]; exact Nat.cast_zero
theorem weight_at (h : L.ring = .Large) (w : List Large.Six) (i : ℕ) : rowWeight checkLarge (L, w) i = w.getD i 0 := by
  rw [rowWeight, if_pos (show L.ring = checkLarge.small from h)]
  show w.getD (i / 1) 0 * 1 ^ (i % 1) = _
  rw [Nat.div_one, one_pow, mul_one]
theorem width_eq (h : L.ring = .Large) : width checkLarge L = L.count.val := by
  rw [width, if_pos (show L.ring = checkLarge.small from h)]
  show 1 * upto _ 1 = _
  rw [one_mul, upto_one]
theorem star_facts (h : Small checkLarge P x L) {a} (c : L.form.star = some a) : L.count.val ≤ 256 ∧ ∃ p ≤ 32,
    (IsWire P a.1.val .Large (256 * p) ∧ (x.points a.1.val).There) ∧ IsWire P a.2.val .Large (256 * p) ∧ (x.points a.2.val).There := by
  obtain ⟨p, w2, ⟨⟨_, z⟩, -⟩ | ⟨-, few, hp, w1⟩⟩ := h.form.1.1 a c
  · cases z
  exact ⟨few, p, hp, ⟨w1, h.star _ (by simp [starWires, c])⟩, w2, h.star _ (by simp [starWires, c])⟩

/-- The value of row i before the wire and the reply are taken away. -/
theorem form_in (hs : Stands P s x) (h : Small checkLarge P x L) (products : Bool) {i : ℕ} (hi : i < L.count.val) :
    Large.inSix ((if products then Words.formAt (wordAt Large.Fp s.points.val) (polys 1 s.points.val) L.form i
      else L.form.linear.elim 0 fun a => wordAt Large.Fp s.points.val a.val i) - L.wire.elim 0 (fun a => at' (x.points a.val) i) -
      L.public.elim 0 fun a => at' (x.publics a.val) i) = if products then row checkLarge x L i else plain checkLarge x L i := by
  have r : L.ring = .Large := h.ring
  have at1 : ∀ a ∈ formWires L.form, Large.inSix (wordAt Large.Fp s.points.val a i) = entry checkLarge L (x.points a) i := fun a m => by
    rw [(wire_words hs (h.form.1.2.2 a m) (h.form.2 a m)).2, in_entry r]
  have lin : Large.inSix (L.form.linear.elim 0 fun a => wordAt Large.Fp s.points.val a.val i) =
      L.form.linear.elim 0 fun a => entry checkLarge L (x.points a.val) i := by
    cases c : L.form.linear with
    | none => exact Large.inSix_zero
    | some a => exact at1 _ (List.mem_append_right _ (by simp [c]))
  have wire : Large.inSix (L.wire.elim 0 fun a => at' (x.points a.val) i) = L.wire.elim 0 fun a => entry checkLarge L (x.points a.val) i := by
    cases L.wire; exacts [Large.inSix_zero, in_entry r ..]
  have shown : Large.inSix (L.public.elim 0 fun a => at' (x.publics a.val) i) = L.public.elim 0 fun a => entry checkLarge L (x.publics a.val) i := by
    cases L.public; exacts [Large.inSix_zero, in_entry r ..]
  rw [Large.inSix_sub, Large.inSix_sub, wire, shown]
  cases products
  · simp only [Bool.false_eq_true, if_false, lin, plain]
  simp only [if_true, Words.formAt, Large.inSix_add, lin, row, plain]
  have prods : Large.inSix (L.form.products.val.map fun a => wordAt Large.Fp s.points.val a.1.val i * wordAt Large.Fp s.points.val a.2.val i).sum =
      (L.form.products.val.map fun p => entry checkLarge L (x.points p.1.val) i * entry checkLarge L (x.points p.2.val) i).sum := by
    rw [Large.inSix, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun p m => ?_)
    rw [← at1 _ (formWires_mem m).1, ← at1 _ (formWires_mem m).2, ← Large.inSix_mul]; rfl
  have star : Large.inSix (L.form.star.elim 0 fun a => starAt (polys 1 s.points.val a) (wordAt Large.Fp s.points.val a.1.val)
      (wordAt Large.Fp s.points.val a.2.val) (i / 256) (i % 256)) = L.form.star.elim 0 fun a =>
      (starOf L.count.val (checkLarge.lanes (x.points a.1.val)) (checkLarge.lanes (x.points a.2.val))).getD i 0 := by
    cases c : L.form.star with
    | none => exact Large.inSix_zero
    | some a =>
      obtain ⟨-, p, -, ⟨w1, t1⟩, w2, t2⟩ := star_facts h c
      have len := (lanesLarge _ _ _ _ _ (w2.2.1 ▸ w2.2.2 ▸ hs.point w2.1)).2 t2
      simp only [Option.elim, starOf, getD_range_map, if_pos hi, len, polys, (wire_words hs w2 t2).1.1.2, (wire_words hs w1 t1).2,
        (wire_words hs w2 t2).2, Nat.div_one, ← in_lane, starAt, Large.inSix, map_sum, map_mul, apply_ite (AdjoinRoot.of _), map_one, map_neg]
  rw [prods, star]; ring

theorem rows_spec (hs : Stands P s x) (h : Small checkLarge P x L) (w : Slice large.Six) {wl} (hw : Sixes w.val wl)
    (hl : L.count.val ≤ w.val.length) (products : Bool) : large.Six.Insts.Seed_engineCheckBig.rows P s L w products ⦃ r => Large.IsSix r
      (∑ i ∈ range L.count.val, wl.getD i 0 * if products then row checkLarge x L i else plain checkLarge x L i) ⦄ := by
  have has : ∀ a ∈ formWires L.form, HasL s.points.val a L.count.val := fun a m => (wire_words hs (h.form.1.2.2 a m) (h.form.2 a m)).1
  unfold large.Six.Insts.Seed_engineCheckBig.rows
  refine spec_bind (evaluate_spec s L.count L.form products (fun a c => has _ (List.mem_append_right _ (by simp [Option.mem_def.1 c])))
    fun _ => ⟨fun a m => ⟨has _ (formWires_mem m).1, has _ (formWires_mem m).2⟩, fun a c => ?_⟩) fun v hv => ?_
  · obtain ⟨few, p, -, ⟨w1, t1⟩, w2, t2⟩ := star_facts h c
    exact ⟨few, p, (wire_words hs w1 t1).1, (wire_words hs w2 t2).1⟩
  generalize hy : (fun i => if products = true then Words.formAt (wordAt Large.Fp s.points.val) (polys 1 s.points.val) L.form i
    else L.form.linear.elim 0 fun a => wordAt Large.Fp s.points.val a.val i) = y at hv
  refine spec_bind Large.defaultSix_spec fun z hz => ?_
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Ls L.count.val (fun i => y i - L.wire.elim 0 fun a => at' (x.points a.val) i) r.val)
    ?_ fun v1 h1 => ?_
  · cases c : L.wire with
    | none => exact (spec_ok _).2 (by simpa using hv)
    | some a =>
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      exact point_lanes hs a (h.wire a c).1 (h.wire a c).2 fun u hu => spec_bind (take_all _ u hv hu) fun r hr => (spec_ok _).2 hr
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Ls L.count.val (fun i => y i - L.wire.elim 0 (fun a => at' (x.points a.val) i) -
    L.public.elim 0 fun a => at' (x.publics a.val) i) r.val) ?_ fun v2 h2 => ?_
  · cases c : L.public with
    | none => exact (spec_ok _).2 (by simpa using h1)
    | some a =>
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      exact public_lanes hs a (h.shown a c).1 (h.shown a c).2 fun u hu => spec_bind (take_all _ u h1 hu) fun r hr => (spec_ok _).2 hr
  refine spec_bind (Pₘ := fun r => Large.IsSix r
    (∑ i ∈ range L.count.val, wl.getD i 0 * if products then row checkLarge x L i else plain checkLarge x L i)) ?_
    fun r hr => spec_bind (wipe_rows v2) fun _ _ => (spec_ok _).2 hr
  have l2 : v2.len.val = L.count.val := by simpa using h2.1
  unfold large.Six.Insts.Seed_engineCheckBig.rows_loop
  refine index_loop _ (fun k r => Large.IsSix r (∑ i ∈ range k, wl.getD i 0 * if products then row checkLarge x L i else plain checkLarge x L i))
    _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro i it it' r hi e hr
    rw [l2] at hi
    simp only [large.Six.Insts.Seed_engineCheckBig.rows_loop.body, e, bind_tc_ok, sum_range_succ, alloc.vec.Vec.index_slice_index]
    refine spec_bind (slice_is hw i (by omega)) fun u hu => spec_bind (cell_spec v2 i (h2.1 ▸ hi)) fun t et => ?_
    have ht := et ▸ h2.2 _ hi
    refine spec_bind (Large.scaleSix u t hu ht) fun p hp => spec_bind (Large.plusSix r p hr hp) fun r' k => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [← hy, form_in hs h products hi] at k
  · intro it it' r e hr
    simp only [large.Six.Insts.Seed_engineCheckBig.rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l2 ▸ hr⟩

theorem products_spec (W : Words64) (w : Slice large.Six) (a b : Slice U64) (u v : alloc.vec.Vec large.Six) {wl c y z} (hw : Sixes w.val wl)
    (hc : w.val.length = c) (ha : Ls c y a.val) (hb : Ls c z b.val) (lu : u.val.length + c < 2 ^ 60) (lv : v.val.length + c < 2 ^ 60) :
    check.large.products w a b u v ⦃ u' v' => Grown u.val u'.val ((List.range c).map fun i => wl.getD i 0 * Large.inSix (y i)) ∧
      Grown v.val v'.val ((List.range c).map fun i => Large.inSix (z i)) ⦄ := by
  have := umax W
  have lw : w.len.val = c := by simpa using hc
  unfold check.large.products check.large.products_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec large.Six × alloc.vec.Vec large.Six) =>
    Grown u.val r.1.val ((List.range k).map fun i => wl.getD i 0 * Large.inSix (y i)) ∧
      Grown v.val r.2.val ((List.range k).map fun i => Large.inSix (z i))) _ _ _ _ (by simp) ⟨grown_self _, grown_self _⟩ ?_ ?_
  · rintro i it it' ⟨p, q⟩ hi e ⟨h1, h2⟩
    rw [lw] at hi
    simp only [check.large.products_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_is hw i (by omega)) fun t ht => spec_bind (lane_is ha i hi) fun k hk => spec_bind (Large.scaleSix t k ht hk) fun t1 h3 => ?_
    refine spec_bind (push_next p t1 h1 h3 (by omega)) fun p' hp => spec_bind (lane_is hb i hi) fun k' hk' => ?_
    exact spec_bind (embed_is hk') fun t2 h4 => spec_bind (push_next q t2 h2 h4 (by omega)) fun q' hq => (spec_ok _).2 ⟨_, rfl, hp, hq⟩
  · rintro it it' ⟨p, q⟩ e k
    simp only [check.large.products_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lw ▸ k⟩
theorem meets_spec (W : Words64) (w : Slice large.Six) (a : Slice U64) (b : Usize) {wl c p y} (hw : Sixes w.val wl) (hc : w.val.length = c)
    (few : c ≤ 256) (hp : p ≤ 32) (ha : Ls (256 * p) y a.val) (hb : b.val < 256 * p) : check.large.meets w a b ⦃ r => Large.IsSix r
      (∑ i ∈ range c, wl.getD i 0 * ((if b.val % 256 + i < 256 then 1 else -1) *
        Large.inSix (y (b.val - b.val % 256 + (b.val % 256 + i) % 256)))) ⦄ := by
  have := umax W
  have lw : w.len.val = c := by simpa using hc
  unfold check.large.meets check.large.meets_loop
  refine spec_bind Large.defaultSix_spec fun z hz => ?_
  refine index_loop _ (fun k r => Large.IsSix r (∑ i ∈ range k, wl.getD i 0 * ((if b.val % 256 + i < 256 then 1 else -1) *
    Large.inSix (y (b.val - b.val % 256 + (b.val % 256 + i) % 256))))) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro i it it' r hi e hr
    rw [lw] at hi
    simp only [check.large.meets_loop.body, e, bind_tc_ok, sum_range_succ]
    refine spec_bind (slice_is hw i (by omega)) fun t ht => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have e5 : i5.val = b.val - b.val % 256 + (b.val % 256 + i.val) % 256 := by omega
    refine spec_bind (lane_is ha i5 (by omega)) fun k hk => spec_bind (Large.scaleSix t k ht hk) fun t1 h1 => ?_
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    rw [e5] at h1
    split <;> rename_i k
    · have k : b.val % 256 + i.val < 256 := by scalar_tac
      exact spec_bind (Large.plusSix r t1 hr h1) fun r' h => (spec_ok _).2 ⟨_, rfl, by rwa [if_pos k, one_mul]⟩
    · have k : ¬ b.val % 256 + i.val < 256 := by scalar_tac
      exact spec_bind (Large.minusSix r t1 hr h1) fun r' h => (spec_ok _).2 ⟨_, rfl, by rwa [if_neg k, neg_one_mul, mul_neg, ← sub_eq_add_neg]⟩
  · intro it it' r e hr
    simp only [check.large.meets_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lw ▸ hr⟩
theorem star_spec (W : Words64) (w : Slice large.Six) (a b : Slice U64) (u v : alloc.vec.Vec large.Six) {wl c p y z} (hw : Sixes w.val wl)
    (hc : w.val.length = c) (few : c ≤ 256) (hp : p ≤ 32) (ha : Ls (256 * p) y a.val) (hb : Ls (256 * p) z b.val)
    (lu : u.val.length < 2 ^ 60) (lv : v.val.length < 2 ^ 60) : check.large.star w a b u v ⦃ u' v' =>
      Grown u.val u'.val ((List.range (256 * p)).map fun k => ∑ i ∈ range c, wl.getD i 0 * ((if k % 256 + i < 256 then 1 else -1) *
        Large.inSix (y (k - k % 256 + (k % 256 + i) % 256)))) ∧ Grown v.val v'.val ((List.range (256 * p)).map fun k => Large.inSix (z k)) ⦄ := by
  have := umax W
  have lb : b.len.val = 256 * p := by simpa using hb.1
  unfold check.large.star check.large.star_loop
  refine index_loop _ (fun n (r : alloc.vec.Vec large.Six × alloc.vec.Vec large.Six) =>
    Grown u.val r.1.val ((List.range n).map fun k => ∑ i ∈ range c, wl.getD i 0 * ((if k % 256 + i < 256 then 1 else -1) *
      Large.inSix (y (k - k % 256 + (k % 256 + i) % 256)))) ∧ Grown v.val r.2.val ((List.range n).map fun k => Large.inSix (z k)))
    _ _ _ _ (by simp) ⟨grown_self _, grown_self _⟩ ?_ ?_
  · rintro i it it' ⟨s, q⟩ hi e ⟨h1, h2⟩
    rw [lb] at hi
    simp only [check.large.star_loop.body, e, bind_tc_ok]
    refine spec_bind (meets_spec W w a i hw hc few hp ha hi) fun t ht => spec_bind (push_next s t h1 ht (by omega)) fun s' hs => ?_
    exact spec_bind (lane_is hb i hi) fun k hk => spec_bind (embed_is hk) fun t2 h4 =>
      spec_bind (push_next q t2 h2 h4 (by omega)) fun q' hq => (spec_ok _).2 ⟨_, rfl, hs, hq⟩
  · rintro it it' ⟨s, q⟩ e k
    simp only [check.large.star_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lb ▸ k⟩

/-- The first count weights. -/
theorem first_weights (w : Slice large.Six) (n : Usize) {wl} (hw : Sixes w.val wl) (hl : w.val.length = n.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice large.Six) w { «end» := n } ⦃ r =>
      Sixes r.val wl ∧ r.val.length = n.val ⦄ := by
  step as ⟨r, er, lr⟩
  have : r.val = w.val := by rw [er, List.slice, List.drop_zero, Nat.sub_zero, ← hl, List.take_length]
  exact this ▸ ⟨hw, hl⟩
theorem joined_spec' (W : Words64) (hs : Stands P s x) (h : Small checkLarge P x L) (w : Slice large.Six) {wl} (hw : Sixes w.val wl)
    (hl : w.val.length = L.count.val) (u v : alloc.vec.Vec large.Six) (lu : u.val.length + L.count.val * L.form.products.val.length < 2 ^ 59)
    (lv : v.val.length + L.count.val * L.form.products.val.length < 2 ^ 59) :
    large.Six.Insts.Seed_engineCheckBig.joined P s L w u v ⦃ r =>
      Grown u.val r.2.1.val (lefts checkLarge x.points (L, wl) ++ starLefts checkLarge x.points (L, wl)) ∧
      Grown v.val r.2.2.val (rights checkLarge x.points (L, wl) ++ starRights checkLarge x.points (L, wl)) ⦄ := by
  have r : L.ring = .Large := h.ring
  unfold large.Six.Insts.Seed_engineCheckBig.joined large.Six.Insts.Seed_engineCheckBig.joined_loop
  refine spec_bind (Pₘ := fun t : alloc.vec.Vec large.Six × alloc.vec.Vec large.Six =>
    Grown u.val t.1.val (lefts checkLarge x.points (L, wl)) ∧ Grown v.val t.2.val (rights checkLarge x.points (L, wl))) ?_ ?_
  · simp only [lefts, rights, width_eq r, weight_at r, ← in_entry r]
    refine index_loop _ (fun k (t : alloc.vec.Vec large.Six × alloc.vec.Vec large.Six) =>
      Grown u.val t.1.val ((L.form.products.val.take k).flatMap fun p => (List.range L.count.val).map fun i =>
        wl.getD i 0 * Large.inSix (at' (x.points p.1.val) i)) ∧
      Grown v.val t.2.val ((L.form.products.val.take k).flatMap fun p => (List.range L.count.val).map fun i => Large.inSix (at' (x.points p.2.val) i)))
      _ _ _ _ (by simp) ⟨grown_self _, grown_self _⟩ ?_ ?_
    · rintro i it it' ⟨p, q⟩ hi e ⟨h1, h2⟩
      have hi : i.val < L.form.products.val.length := by simpa using hi
      have m : (i.val + 1) * L.count.val ≤ L.count.val * L.form.products.val.length := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hi
      have l1 := h1.length
      have l2 := h2.length
      simp only [List.length_map, List.length_range, List.length_flatMap, List.map_const', List.sum_replicate,
        List.length_take, smul_eq_mul, min_eq_left hi.le] at l1 l2
      rw [Nat.succ_mul] at m
      simp only [large.Six.Insts.Seed_engineCheckBig.joined_loop.body, e, bind_tc_ok]
      step as ⟨a, b, ep⟩
      have mem := formWires_mem (F := L.form) (p := (a, b)) (ep ▸ List.getElem_mem hi)
      refine spec_bind (first_weights w _ hw hl) fun w' hw' => point_lanes hs a (h.form.1.2.2 _ mem.1) (h.form.2 _ mem.1) fun s1 k1 =>
        point_lanes hs b (h.form.1.2.2 _ mem.2) (h.form.2 _ mem.2) fun s2 k2 => ?_
      refine spec_bind (products_spec W w' s1 s2 p q hw'.1 hw'.2 k1 k2 (by omega) (by omega)) ?_
      rintro ⟨p', q'⟩ ⟨g1, g2⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton, ← ep]
      exact ⟨h1.trans g1, h2.trans g2⟩
    · rintro it it' ⟨p, q⟩ e k
      simp only [large.Six.Insts.Seed_engineCheckBig.joined_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using k⟩
  rintro ⟨p, q⟩ ⟨h1, h2⟩
  have l1 := h1.length
  have l2 := h2.length
  rw [lefts_length, width_eq r] at l1
  rw [rights_length, width_eq r] at l2
  dsimp only at l1 l2
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun t : alloc.vec.Vec large.Six × alloc.vec.Vec large.Six =>
    Grown p.val t.1.val (starLefts checkLarge x.points (L, wl)) ∧ Grown q.val t.2.val (starRights checkLarge x.points (L, wl))) ?_ ?_
  · unfold starLefts starRights
    cases c : L.form.star with
    | none => exact (spec_ok _).2 ⟨grown_self _, grown_self _⟩
    | some a =>
      obtain ⟨few, n, hn, ⟨w1, t1⟩, w2, t2⟩ := star_facts h c
      have len := (lanesLarge _ _ _ _ _ (w2.2.1 ▸ w2.2.2 ▸ hs.point w2.1)).2 t2
      obtain ⟨a, b⟩ := a
      simp only [uncurry_apply_pair, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, len, weight_at r, ← in_entry r]
      refine spec_bind (first_weights w _ hw hl) fun w' hw' => point_lanes hs a w1 t1 fun s1 k1 => point_lanes hs b w2 t2 fun s2 k2 => ?_
      refine spec_mono (star_spec W w' s1 s2 p q hw'.1 hw'.2 few hn k1 k2 (by omega) (by omega)) ?_
      rintro ⟨p', q'⟩ ⟨g1, g2⟩
      refine ⟨g1, ?_⟩
      rwa [show (List.range _).map _ = checkLarge.lanes (x.points b.val) from
        ext_getD (by simp [len]) fun k hk => by rw [getD_range_map, if_pos (by simpa using hk), in_lane]] at g2
  rintro ⟨p', q'⟩ ⟨g1, g2⟩
  exact spec_bind Large.defaultSix_spec fun _ _ => (spec_ok _).2 ⟨h1.trans g1, h2.trans g2⟩

end Refine.SeedEngine.Batch.Check.Proof.Big
