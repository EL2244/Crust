import Refine.SeedEngineFirm.Proof.Prove.Values
import Refine.SeedEngineFirm.Proof.Slots.Rings
import Refine.SeedEngineFirm.Proof.Slots.Lam
/-! # The levels and the end of an account -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
theorem levels_of (W : Words64) (h : LevelLaws C.toChecks C.good C.el B) (wrap : ∀ v, B.WholeInst.wrap v = ok (C.data v))
    (read : (∀ v, B.WholeInst.of (C.data v) ⦃ r => r.val = v.val ⦄) ∧ B.WholeInst.of .None ⦃ r => r.val = [] ⦄) : Levels C B :=
  ⟨h.whole, ⟨h.pack.1, h.pack.2.1, h.pack.2.2.1⟩, wrap, read, fun x y sums b size hx hy hl h1 h8 l e ls hs => by
    rw [h.pairs]; exact add_pairs_spec W h.whole x y sums b size hx hy hl h8 (by have := upto_le x.val.length h1; omega) ls hs⟩
theorem levelsK (W : Words64) : Levels fieldK k.K.Insts.Seed_engineCheckBig := levels_of W (lawsK W).toLevelLaws (fun _ => rfl)
  (by simp [fieldK, k.K.Insts.Seed_engineCheckWhole.of, store.Data.k, Shared0Slice.Insts.CoreDefaultDefault.default])
theorem levelsF (W : Words64) : Levels fieldF fq.F.Insts.Seed_engineCheckBig := levels_of W (lawsF W).toLevelLaws (fun _ => rfl)
  (by simp [fieldF, fq.F.Insts.Seed_engineCheckWhole.of, store.Data.f, Shared0Slice.Insts.CoreDefaultDefault.default])
theorem levelsP (W : Words64) : Levels fieldP fp.P.Insts.Seed_engineCheckBig := levels_of W (lawsP W).toLevelLaws (fun _ => rfl)
  (by simp [fieldP, fp.P.Insts.Seed_engineCheckWhole.of, store.Data.p, Shared0Slice.Insts.CoreDefaultDefault.default])

variable (W : Words64) (L : Levels C B) {c : check.prove.Pile T} {p : Parts R}
include W L
theorem pile_end (h : IsPile C c p) (hl : p.xw.length < 2 ^ 39) {d x} (hd : Given C d x) (h0 : p.xw ≠ [] → x ≠ []) :
    check.prove.Pile.end B c d ⦃ r => IsPile C r (Book.ended p x) ⦄ := by
  have lx := Are.length h.2.2.1; have ly := Are.length h.2.2.2.1; have := umax W
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  unfold check.prove.Pile.end Book.ended
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, hz]
  split
  · next k => rw [if_pos (List.eq_nil_of_length_eq_zero (by simp at k; simp [← lx, k]))]; exact (spec_ok _).2 h
  next k =>
  have k : p.xw ≠ [] := fun e => k (by simpa [e] using lx)
  obtain ⟨xs, ys, hx, hy, hz, l1, l2⟩ := h
  rw [if_neg k]
  refine spec_bind (given_of L hd) fun s hs => spec_bind (slice_is hs 0#usize (by rw [hs.length]; simpa [List.length_pos_iff] using h0 k)) fun t ht => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v ev => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v1 ev1 => ?_
  refine (spec_ok _).2 ⟨xs, ys, ?_, ?_, hz, by simp [l1], by simp; omega⟩
  · dsimp only; rw [ev]; exact Are.push hx ht
  · dsimp only; rw [ev1]; exact Are.push hy zero
theorem pile_fold (h : IsPile C c p) (h0 : p.xw ≠ []) {b} (h2 : 2 ≤ b) (h8 : b ≤ 8) {kept y st t i z j} (hk : C.Holds kept y) (hl : y.length = 2 * b - 2)
    (g : Gives st t i) (e : C.draw t 1 i = some (z, j)) : check.prove.Pile.fold B c kept st ⦃ r c' st' => Gives st' t j ∧
      if Meets C.nodes (z.getD 0 0) then r = false ∧ c' = c else r = true ∧ IsPile C c' (p.next C.toChecks b false y (z.getD 0 0)) ⦄ := by
  obtain ⟨xs, ys, hx, hy, hz, l1, l2⟩ := h
  have lx := Are.length hx; have ly := Are.length hy; have := umax W
  have I := L.whole
  unfold check.prove.Pile.fold
  refine spec_bind (given_of L (.inl hk)) fun s hs => spec_bind (draw_new L 1#usize (by simp) g e) ?_
  rintro ⟨st', coin⟩ ⟨hc, lc, g'⟩
  have ls := hs.length
  refine spec_bind (Usize.div_spec _ (by simp)) fun i1 e1 => spec_bind (add_ok W i1 1#usize (by simp at e1 ⊢; omega)) fun n en => ?_
  obtain rfl : b = n.val := by simp at e1 en; omega
  have at0 := vec_at hc 0#usize (by simp [lc])
  refine spec_bind at0 fun t0 ht0 => spec_bind (I.is_node t0 ht0.1) fun b1 hb1 => ?_
  rw [ht0.2] at hb1
  change _ ↔ Meets C.nodes (z.getD 0 0) at hb1
  split
  · next k => exact (spec_ok _).2 ⟨g', by rw [if_pos (hb1.1 k)]; exact ⟨rfl, rfl⟩⟩
  next k =>
  refine spec_bind at0 fun t1 ht1 => spec_bind (I.basis n t1 (by omega) ht1.1) fun near hn => ?_
  refine spec_bind (mul_ok W _ n (by simp; omega)) fun i2 e2 => spec_bind (Usize.sub_spec (by simp at e2 ⊢; omega)) fun i3 e3 => ?_
  have e3 : i3.val = 2 * n.val - 1 := by simp at e2 e3; omega
  refine spec_bind at0 fun t2 ht2 => spec_bind (I.basis i3 t2 (by omega) ht2.1) fun far hfar => ?_
  rw [ht1.2] at hn
  rw [ht2.2, e3] at hfar
  change Are C.good C.el near.val (basisAt C.toChecks n.val (z.getD 0 0)) at hn
  change Are C.good C.el far.val (basisAt C.toChecks (2 * n.val - 1) (z.getD 0 0)) at hfar
  have ln : near.val.length = n.val := by simpa [basisAt] using hn.length
  have lf : far.val.length = 2 * n.val - 1 := by simpa [basisAt] using hfar.length
  refine spec_bind (kept_spec W I hs n (by omega) (by omega) hz) fun first hfirst => ?_
  refine spec_bind (vec_at hfar 0#usize (by simp; omega)) fun t3 ht3 => spec_bind (I.times' ht3 hfirst) fun t4 ht4 => ?_
  step as ⟨rest, er⟩
  have hr : Are C.good C.el rest.val ((basisAt C.toChecks (2 * n.val - 1) (z.getD 0 0)).drop 1) := by rw [er]; exact hfar.drop 1
  refine spec_bind (I.dot' hr hs (by rw [er]; simp; omega)) fun t5 ht5 => spec_bind (I.plus' ht4 ht5) fun t6 ht6 => ?_
  have ht6 : Is C.good C.el t6 (nextZ C.toChecks n.val y (z.getD 0 0) p.z) := by
    rw [dot_far _ (by omega), basisAt, getD_range_map, if_pos (by simp; omega)] at ht6; exact ht6
  refine spec_bind (I.wipe _) fun _ _ => spec_bind (core.num.Usize.div_ceil_spec _ n (by omega)) fun size es => ?_
  have es : size.val = upto c.x.val.length n.val := by simpa [upto] using es
  have x1 : 0 < p.xw.length := List.length_pos_iff.2 h0
  have s2 : size.val ≤ c.x.val.length := es ▸ upto_le _ (by omega)
  refine spec_bind (fold_whole_spec W I c.x near.deref size hx.1 (by simpa using hn.1) (List.ne_nil_of_length_pos (by omega)) (by simp; omega)
    (by simp; omega) (by simpa [ln] using es) (by omega)) fun v hv => ?_
  refine spec_bind (fold_whole_spec W I c.y near.deref size hy.1 (by simpa using hn.1) (List.ne_nil_of_length_pos (by omega))
    (by simp; omega) (by simp; omega) (by simpa [ln, ly, ← l1, lx] using es) (by omega)) fun v1 hv1 => ?_
  rw [deref_val, hn.2] at hv hv1
  rw [hx.2] at hv; rw [hy.2] at hv1
  have far' : p.far n.val = size.val := by rw [Parts.far, es, lx]
  have near' : p.near C.toChecks n.val = 0 := by simp [Parts.near, xs, upto_zero (show 0 < n.val by omega)]
  refine (spec_ok _).2 ⟨g', ?_⟩
  rw [if_neg (mt hb1.2 k), next_joined, far', near']
  exact ⟨rfl, rfl, rfl, hv, hv1, ht6, by simp, by simp; omega⟩
omit W in
theorem wrap_one {a x} (ha : Is C.good C.el a x) :
    C.Holds (C.data (alloc.slice.Slice.into_vec (Array.make 1#usize [a] : Array T 1#usize).to_slice)) [x] :=
  ⟨_, rfl, by simpa [alloc.slice.Slice.into_vec] using ha.1, by simpa [alloc.slice.Slice.into_vec] using ha.2⟩
theorem pile_delta (h : IsPile C c p) {d x shadow st t i y j} (hd : Given C d x) (h0 : p.xw ≠ [] → x ≠ []) (g : Gives st t i)
    (e : delta C.toChecks p (x.getD 0 0) shadow t i = some (y, j)) :
    check.prove.Pile.delta B c d shadow st ⦃ r st' => C.Holds r [y] ∧ Gives st' t j ⦄ := by
  obtain ⟨xs, ys, hx, hy, hz, l1, l2⟩ := h
  have lx := Are.length hx; have ly := Are.length hy
  obtain ⟨z, hz', zero⟩ := L.whole.zero
  have I := L.whole
  unfold check.prove.Pile.delta
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, hz', lift, L.wrap]
  refine spec_bind (I.minus' zero hz) fun out ho => ?_
  refine spec_bind (Pₘ := fun r => Is C.good C.el r.2 y ∧ Gives r.1 t j) ?_ fun r hr => (spec_ok _).2 ⟨wrap_one L hr.1, hr.2⟩
  unfold delta at e
  split
  · next k =>
    rw [if_pos (List.eq_nil_of_length_eq_zero (by simp at k; simp [← lx, k]))] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact (spec_ok _).2 ⟨by rwa [zero_sub] at ho, g⟩
  next k =>
  have k : p.xw ≠ [] := fun e => k (by simpa [e] using lx)
  have x1 : 0 < p.xw.length := List.length_pos_iff.2 k
  rw [if_neg k] at e
  obtain ⟨⟨w, j'⟩, ew, k'⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj k'
  refine spec_bind (given_of L hd) fun s hs => spec_bind (slice_is hs 0#usize (by rw [hs.length]; simpa [List.length_pos_iff] using h0 k)) fun a ha => ?_
  refine spec_bind (draw_new L 1#usize (by simp) g ew) ?_
  rintro ⟨st', coin⟩ ⟨hc, lc, g'⟩
  have x0 := vec_at hx 0#usize (by simp; omega)
  refine spec_bind (Pₘ := fun r => Is C.good C.el r (p.xw.getD 0 0 - if shadow then x.getD 0 0 else 0)) ?_ fun u hu => ?_
  · split
    · exact spec_bind x0 fun t1 ht1 => I.minus' ht1 ha
    · rw [sub_zero]; exact x0
  refine spec_bind (vec_at hy 0#usize (by simp; omega)) fun t1 ht1 => spec_bind (I.times' ha ht1) fun t2 ht2 => ?_
  refine spec_bind (I.plus' ho ht2) fun t3 ht3 => spec_bind (vec_at hc 0#usize (by simp [lc])) fun t4 ht4 => ?_
  refine spec_bind (I.times' ht4 hu) fun t5 ht5 => spec_bind (I.plus' ht3 ht5) fun t6 ht6 => (spec_ok _).2 ⟨⟨ht6.1, ht6.2.trans ?_⟩, g'⟩
  simp only [show (0#usize : Usize).val = 0 from rfl]; ring
theorem pile_on (n : Usize) (get : check.prove.Piles → check.prove.Pile T) (set : check.prove.Piles → check.prove.Pile T → check.prove.Piles)
    (hs : ∀ c, set c (get c) = c)
    (e1 : ∀ c, check.prove.Piles.left c n = do
      let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) (get c).x 0#usize
      ok (C.data (alloc.slice.Slice.into_vec (Array.make 1#usize [a] : Array T 1#usize).to_slice)))
    (e2 : ∀ c b, check.prove.Piles.values c n b = check.prove.Pile.values B (get c) b)
    (e3 : ∀ c d st, check.prove.Piles.fold c n d st = do
      let (b, p, st') ← check.prove.Pile.fold B (get c) d st
      ok (b, set c p, st'))
    (e4 : ∀ c d s st, check.prove.Piles.delta c n d s st = check.prove.Pile.delta B (get c) d s st) : PileOn C n get set := by
  refine fun c p h => ⟨fun h0 => ⟨?_, fun b h2 h8 => ⟨e2 c b ▸ pile_values W L h b h2 h8, fun kept y st t i z j hk hl g e => ?_⟩⟩,
    fun d x shadow st t i y j hd h0 g e => e4 c d shadow st ▸ pile_delta W L h hd h0 g e⟩
  · rw [e1]
    exact spec_bind (vec_at h.2.2.1 0#usize (by rw [Are.length h.2.2.1]; exact List.length_pos_iff.2 h0)) fun a ha => (spec_ok _).2 (wrap_one L ha)
  · rw [e3]
    refine spec_bind (pile_fold W L h h0 h2 h8 hk hl g e) ?_
    rintro ⟨r, u, st'⟩ ⟨g', k⟩
    refine (spec_ok _).2 ⟨g', ?_⟩
    split at k
    · next m => rw [if_pos m]; exact ⟨k.1, by rw [show u = get c from k.2]; exact hs c⟩
    · next m => rw [if_neg m]; exact ⟨k.1, u, rfl, k.2⟩
omit W L
theorem _root_.Refine.SeedEngineFirm.Proof.piled_holds : Piled := fun W => by
  refine ⟨pile_on W (levelsK W) _ _ _ ?_ ?_ ?_ ?_ ?_, pile_on W (levelsF W) _ _ _ ?_ ?_ ?_ ?_ ?_, pile_on W (levelsP W) _ _ _ ?_ ?_ ?_ ?_ ?_,
    pile_on W (Slots.levelsL W 2 (by omega) (by omega)) _ _ _ ?_ ?_ ?_ ?_ ?_, pile_on W (Slots.levelsL W 2 (by omega) (by omega)) _ _ _ ?_ ?_ ?_ ?_ ?_,
    pile_on W (Slots.levelsG W) _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> intros <;> first | rfl | (simp only [check.prove.Piles.left, lift, bind_tc_ok]; rfl)
theorem _root_.Refine.SeedEngineFirm.Proof.grows_holds : Grows := fun W =>
  ⟨grows_of W (levelsK W).wipes, grows_of W (levelsF W).wipes, grows_of W (levelsP W).wipes,
  fun _ => grows_of W (Slots.levelsL W 2 (n := 1) (by omega) (by omega)).wipes, grows_of W (Slots.levelsG W).wipes⟩

end Refine.SeedEngineFirm.Prove
