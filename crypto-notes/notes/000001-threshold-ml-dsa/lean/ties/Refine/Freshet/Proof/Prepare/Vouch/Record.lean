import Refine.Freshet.Proof.Prepare.Vouch.Sift
import Refine.Freshet.Proof.Prepare.Shape
import Refine.Freshet.Proof.Puts
/-! # The records of the views -/
noncomputable section
namespace Refine.Freshet.Prepare.Vouch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut pack unpack lagrange points inner subVals)
open Refine.RangeKeys (sidx vidx srange vrange sto vto sfrom vfrom vpush vmut vfill vempty zmut zref znew less times uadd umul
  add_q sub_q fq_get fq_cut fq_drop fq_take fq_length nats_get cut_get rowsOf_row party_loop upto_succ upto_get mem_upto)
variable {O : Oracles} {g : Group} {grp : shape.Group}

open Refine.QuorumLock (Elem elem Reduced)

/-- Places x = k m + j in order run through k first and then j. -/
theorem range_blocks {α : Type} (f : ℕ → ℕ → α) (n : ℕ) {m : ℕ} (h : 0 < m) :
    (List.range (n * m)).map (fun x => f (x / m) (x % m)) = (List.range n).flatMap fun k => (List.range m).map (f k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_map]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    have hj := List.mem_range.1 hj
    simp only [Function.comp]
    rw [Nat.mul_comm n, Nat.mul_add_div h, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]
theorem range_rows {α β : Type} [Inhabited α] (l : List α) (f : α → β) : (List.range l.length).map (fun j => f l[j]!) = l.map f :=
  List.ext_getElem (by simp) fun i h _ => by simp [show i < l.length by simpa using h]
/-- The place of element x / m of the view at place p. -/
theorem place_at (p x m : Usize) (hp : p.val < 16384) (h : x.val < 4 * m.val) : ∃ a i b c : Usize, (36#usize * p : Result Usize) = ok a ∧
    (x / m : Result Usize) = ok i ∧ (9#usize * i : Result Usize) = ok b ∧ (a + b : Result Usize) = ok c ∧
    c.val = 36 * p.val + 9 * (x.val / m.val) ∧ c.val + 9 ≤ 36 * (p.val + 1) ∧
    ∃ j : Usize, (x % m : Result Usize) = ok j ∧ j.val = x.val % m.val ∧ j.val < m.val := by
  have big := usize_big
  have h4 : x.val / m.val < 4 := Nat.div_lt_of_lt_mul (by omega)
  obtain ⟨a, ea, ha⟩ := times 36#usize 36 p (by omega)
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (show (x / m : Result Usize) ⦃ r => r.val = x.val / m.val ⦄ by step as ⟨r, hr⟩; exact hr)
  obtain ⟨b, eb, hb⟩ := times 9#usize 9 i (by omega)
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (uadd a b (by omega))
  obtain ⟨j, ej, hj⟩ := spec_imp_exists (show (x % m : Result Usize) ⦃ r => r.val = x.val % m.val ⦄ by step as ⟨r, hr⟩; exact hr)
  exact ⟨a, i, b, c, ea, ei, eb, ec, by omega, by omega, j, ej, hj, hj ▸ Nat.mod_lt _ (by omega)⟩

variable [Lock]
theorem encs_append (a b : List F) : encs (a ++ b) = encs a ++ encs b := List.flatMap_append
/-- Nine words of a row go out as one element. -/
theorem element_spec {β : Type} (v : alloc.vec.Vec U32) (a : Usize) (el : Elem) (out : alloc.vec.Vec U8) (k : alloc.vec.Vec U8 → Elem → β)
    (hv : Red v.val) (ha : a.val + 9 ≤ v.val.length) (ho : out.val.length + 26 ≤ Usize.max) :
    (do let b ← a + 9#usize
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U32) v ⟨a, b⟩
        let s' ← core.slice.Slice.copy_from_slice core.marker.CopyU32 el.to_slice s
        let out' ← holding.put_elements out (Array.make 1#usize [el.from_slice s']).to_slice
        ok (k out' (el.from_slice s'))) ⦃ r => ∃ o e, r = k o e ∧ o.val.length = out.val.length + 26 ∧
      bytes o.val = bytes out.val ++ encs [ofVals (fq v.val) a.val] ⦄ := by
  have := v.property
  apply spec_bind (uadd a 9#usize (by simp; omega)); intro b hb
  apply spec_bind (vrange v a b 9 hb (by simp at hb; omega)); rintro s ⟨s1, s2⟩
  apply spec_bind (copy_whole _ el s s2); intro t ht
  have e : ∀ j < 9, (el.from_slice t).val[j]! = v.val[a.val + j]! := fun j hj => by rw [ht, s1, cut_get _ _ _ _ hj]
  have one : (Array.make 1#usize [el.from_slice t]).to_slice.val = [el.from_slice t] := by simp [Array.make]
  apply spec_bind (put_elements_spec out _ (by rw [one, List.forall_mem_singleton]; exact fun j hj => by rw [e j hj]; exact hv.get _) (by rw [one]; exact ho))
  rintro o ⟨o1, o2⟩
  rw [one] at o1 o2
  refine (spec_ok _).2 ⟨o, _, rfl, o2, o1.trans ?_⟩
  refine congrArg (fun y => _ ++ encs [y]) (Finset.sum_congr rfl fun j hj => ?_)
  rw [e j (Finset.mem_range.1 hj), fq_get, Refine.RangeKeys.val_cast (hv.get _)]

theorem put_rows_spec (rows : Slice (alloc.vec.Vec U32)) (p e : Usize) (out : alloc.vec.Vec U8) (el : Elem) (hr : AllRed rows.val)
    (hp : p.val < 16384) (he : e.val = 4 * rows.val.length) (h1 : 0 < rows.val.length)
    (hl : ∀ r ∈ rowsOf rows.val, 36 * (p.val + 1) ≤ r.length) (ho : out.val.length + 26 * e.val ≤ Usize.max) :
    party.Opened.put_record_loop0 ⟨0#usize, e⟩ rows p out el ⦃ o _ => o.val.length = out.val.length + 26 * e.val ∧ bytes o.val =
      bytes out.val ++ encs ((List.range 4).flatMap fun k => (rowsOf rows.val).map (ofVals · (36 * p.val + 9 * k))) ⦄ := by
  have lr : (rowsOf rows.val).length = rows.val.length := by simp [rowsOf]
  unfold party.Opened.put_record_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec U8 × Elem) => y.1.val.length = out.val.length + 26 * k ∧ bytes y.1.val = bytes out.val ++
    encs ((List.range k).map fun x => ofVals (rowsOf rows.val)[x % rows.val.length]! (36 * p.val + 9 * (x / rows.val.length))))
    _ _ _ _ (by simp) ⟨by simp, by simp [encs]⟩ ?_ ?_
  · rintro x it it' ⟨o, el⟩ hx e' ⟨o1, o2⟩
    dsimp only at o1 o2
    obtain ⟨a, i, b, c, ea, ei, eb, ec, c1, c2, j, ej, j1, j2⟩ := place_at p x rows.len hp (by simpa [he] using hx)
    simp only [Slice.len_val, Slice.length] at c1 j1 j2
    unfold party.Opened.put_record_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, view_eq, ea, ei, eb, ec, ej, lift, Array.to_slice_mut,
      Refine.RangeKeys.sget rows rfl j2]
    have := hl _ (Refine.QuorumLock.get_mem (lr ▸ j2))
    rw [rowsOf_row, fq_length] at this
    refine spec_mono (element_spec _ c el o (fun o e => cont (it', o, e)) (hr.row _) (by omega) (by omega)) ?_
    rintro _ ⟨u, y, rfl, u1, u2⟩
    exact ⟨_, rfl, by dsimp only; omega, by
      rw [u2, o2, List.range_succ, List.map_append, encs_append, List.append_assoc, List.map_singleton, rowsOf_row, c1, j1]⟩
  · rintro it it' ⟨o, el⟩ e' ⟨o1, o2⟩
    unfold party.Opened.put_record_loop0.body
    simp only [e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, o1, o2.trans ?_⟩
    rw [he, range_blocks (fun k j => ofVals (rowsOf rows.val)[j]! (36 * p.val + 9 * k)) 4 h1, ← lr]
    exact congrArg (fun y => _ ++ encs y) (List.flatMap_congr fun k _ => range_rows _ (ofVals · _))

theorem put_columns_spec (B : alloc.vec.Vec U32) (z : alloc.vec.Vec (alloc.vec.Vec U32)) (p e : Usize) (out : alloc.vec.Vec U8) (el : Elem)
    (hr : AllRed z.val) (hp : p.val < 16384) (he : e.val = 4 * B.val.length) (h1 : 0 < B.val.length)
    (hl : ∀ i ∈ nats B.val, 1 ≤ i ∧ i ≤ z.val.length ∧ 36 * (p.val + 1) ≤ (rowsOf z.val)[i - 1]!.length)
    (ho : out.val.length + 26 * e.val ≤ Usize.max) :
    party.Opened.put_record_loop1 ⟨0#usize, e⟩ B ⟨z⟩ p out el ⦃ o _ => o.val.length = out.val.length + 26 * e.val ∧ bytes o.val =
      bytes out.val ++ encs ((List.range 4).flatMap fun k => (rowsAt (rowsOf z.val) (nats B.val)).map (ofVals · (36 * p.val + 9 * k))) ⦄ := by
  have lr : (nats B.val).length = B.val.length := by simp
  unfold party.Opened.put_record_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec U8 × Elem) => y.1.val.length = out.val.length + 26 * k ∧ bytes y.1.val = bytes out.val ++
    encs ((List.range k).map fun x => ofVals (rowsOf z.val)[(nats B.val)[x % B.val.length]! - 1]! (36 * p.val + 9 * (x / B.val.length))))
    _ _ _ _ (by simp) ⟨by simp, by simp [encs]⟩ ?_ ?_
  · rintro x it it' ⟨o, el⟩ hx e' ⟨o1, o2⟩
    dsimp only at o1 o2
    obtain ⟨a, i, b, c, ea, ei, eb, ec, c1, c2, j, ej, j1, j2⟩ := place_at p x B.len hp (by simpa [he] using hx)
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at c1 j1 j2
    obtain ⟨l1, l2, l3⟩ := hl _ (Refine.QuorumLock.get_mem (lr ▸ j2))
    rw [nats_get] at l1 l2 l3
    rw [rowsOf_row, fq_length] at l3
    obtain ⟨m, em, hm⟩ := less (UScalar.cast .Usize B.val[j.val]!) (k := B.val[j.val]!.val - 1) (by rw [cast_size]; omega)
    unfold party.Opened.put_record_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, view_eq, ea, ei, eb, ec, ej, lift, Array.to_slice_mut, zref, em,
      Refine.RangeKeys.vget B rfl j2, Refine.RangeKeys.vget z hm (by omega)]
    refine spec_mono (element_spec _ c el o (fun o e => cont (it', o, e)) (hr.row _) (by omega) (by omega)) ?_
    rintro _ ⟨u, y, rfl, u1, u2⟩
    exact ⟨_, rfl, by dsimp only; omega, by
      rw [u2, o2, List.range_succ, List.map_append, encs_append, List.append_assoc, List.map_singleton, rowsOf_row, nats_get, c1, j1]⟩
  · rintro it it' ⟨o, el⟩ e' ⟨o1, o2⟩
    unfold party.Opened.put_record_loop1.body
    simp only [e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, o1, o2.trans ?_⟩
    rw [he, range_blocks (fun k j => ofVals (rowsOf z.val)[(nats B.val)[j]! - 1]! (36 * p.val + 9 * k)) 4 h1, ← lr]
    exact congrArg (fun y => _ ++ encs y) (List.flatMap_congr fun k _ =>
      (range_rows _ fun i => ofVals (rowsOf z.val)[i - 1]! _).trans (by rw [rowsAt, List.map_map]; rfl))

theorem put_record_spec (h : GroupIs grp g) (x : party.Opened) (rows : Slice (alloc.vec.Vec U32)) (p : Usize) (c : U32)
    (out : alloc.vec.Vec U8) (hx : OpenedGood g x) (hr : AllRed rows.val)
    (hl : Sized (rowsOf rows.val) (g.s.f + 1) (36 * x.session.shape.views.val)) (hp : p.val < x.session.shape.views.val)
    (hc : c.val = noNonce ∨ c.val < x.nonces.val.val.length) (ho : out.val.length + g.s.recordLen ≤ Usize.max) :
    x.put_record grp rows p c out ⦃ r => r.val.length = out.val.length + g.s.recordLen ∧
      bytes r.val = bytes out.val ++ (openedOf x).record g (rowsOf rows.val) p.val c.val ⦄ := by
  obtain ⟨⟨⟨-, fit⟩, -, -, -, -, -, b1, b2, -, n1, c1, c2, -⟩, -, -, r1, r2, -⟩ := hx
  have hs := h.setting.ok.sizes
  have hv : x.session.shape.views.val ≤ 16384 := (fit.sizes h.setting.ok).2.1
  have lr : rows.val.length = g.s.f + 1 := by simpa [rowsOf] using hl.1
  have lb : x.base.val.length = g.s.t := by simpa [openedOf] using b2
  have lc : x.columns.val.val.length = g.s.n := by simpa [openedOf, rowsOf] using c1
  have rl : g.s.recordLen = 104 * (g.s.n + 1) + 736 * g.s.groups := rfl
  have wl : g.s.width / 256 = g.s.groups := Nat.mul_div_cancel_left _ (by decide)
  obtain ⟨a, ea, ha⟩ := times setting.LOCKS 4 rows.len (by simp; omega) locks_len
  obtain ⟨b, eb, hb⟩ := times setting.LOCKS 4 x.base.len (by simp; omega) locks_len
  simp only [Slice.len_val, Slice.length, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at ha hb
  unfold party.Opened.put_record Opened.record
  simp only [ea, eb, bind_tc_ok, lift, zref]
  apply spec_bind (put_rows_spec rows p a out _ hr (by omega) ha (by omega) (fun r hr => by rw [hl.2 r hr]; omega) (by omega))
  rintro ⟨o, el⟩ ⟨o1, o2⟩
  apply spec_bind (put_columns_spec x.base x.columns.val p b o el r2 (by omega) hb (by omega) (fun i hi =>
    ⟨(b1.2 i hi).1, lc ▸ (b1.2 i hi).2, (Nat.mul_le_mul_left 36 hp).trans (c2 i hi).ge⟩) (by omega))
  rintro ⟨u, el⟩ ⟨u1, u2⟩
  apply spec_bind (Refine.Nilas.wipe_array _ (fun _ => ⟨_, rfl⟩) el); intro _ _
  have last : ∀ v : alloc.vec.Vec U32, Red v.val → v.val.length = g.s.width → holding.put_share u v.deref ⦃ r =>
      r.val.length = out.val.length + g.s.recordLen ∧ bytes r.val = bytes u.val ++ pack (fq v.val) ⦄ := fun v v1 v2 =>
    spec_mono (put_share_spec u v.deref (by simpa using v1) (by rw [deref_val, v2]; exact Dvd.intro _ rfl)
      (by rw [deref_val, v2]; omega)) fun r hr => by rw [deref_val, v2] at hr; exact ⟨by omega, hr.1⟩
  rw [show (openedOf x).columns = rowsOf x.columns.val.val from rfl, show (openedOf x).base = nats x.base.val from rfl,
    show (openedOf x).nonces = rowsOf x.nonces.val.val from rfl, ← List.append_assoc, ← List.append_assoc, ← o2, ← u2]
  by_cases d : c.val = noNonce
  · rw [if_pos (UScalar.eq_of_val_eq (d.trans none_val.symm)), if_pos d]
    apply spec_bind (width_spec h); intro w hw
    apply spec_bind (vfill _ _ w rfl); intro v e
    refine spec_mono (last v (by simp [e, Red]) (by simp [e, hw])) fun r hr => ?_
    rwa [show fq v.val = .replicate g.s.width 0 by simp [e, hw, fq]] at hr
  · rw [if_neg fun e : c = table.NONE => d (e ▸ none_val), if_neg d]
    have lt := hc.resolve_left d
    rw [Refine.RangeKeys.vget x.nonces.val (cast_size c) lt, bind_tc_ok]
    refine spec_mono (last _ (r1.row _) ?_) fun r hr => by rwa [← rowsOf_row] at hr
    rw [← fq_length, ← rowsOf_row]
    exact n1 _ (Refine.QuorumLock.get_mem (by simpa [openedOf, rowsOf] using lt))

/-- A loop that appends the record of each view. -/
theorem records_loop (h : GroupIs grp g) (x : party.Opened) (rows : alloc.vec.Vec (alloc.vec.Vec U32)) {T : table.Table}
    (hT : TableGood T) (hx : OpenedGood g x) (hr : AllRed rows.val)
    (hl : Sized (rowsOf rows.val) (g.s.f + 1) (36 * x.session.shape.views.val)) (hv : T.terms.views.val = x.session.shape.views.val)
    (hc : ∀ v < x.session.shape.views.val, ((tableOf T).entry v).nonce = noNonce ∨ ((tableOf T).entry v).nonce < x.nonces.val.val.length)
    (out : alloc.vec.Vec U8) (ho : out.val.length + g.s.recordLen * x.session.shape.views.val ≤ Usize.max)
    (body : Span × zeroize.Zeroizing (alloc.vec.Vec U8) →
      Result (ControlFlow (Span × zeroize.Zeroizing (alloc.vec.Vec U8)) (zeroize.Zeroizing (alloc.vec.Vec U8))))
    (hs : ∀ it it' v o, nextOf it = ok (some v, it') → body (it, o) =
      (do let c ← T.nonce v; let u ← x.put_record grp rows.deref v c o.val; ok (cont (it', ⟨u⟩))))
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) = ok (done o)) :
    loop body (⟨0#usize, x.session.shape.views⟩, ⟨out⟩) ⦃ r => bytes r.val.val = bytes out.val ++
      (List.range x.session.shape.views.val).flatMap fun v => (openedOf x).record g (rowsOf rows.val) v ((tableOf T).entry v).nonce ⦄ := by
  refine index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => o.val.val.length = out.val.length + g.s.recordLen * k ∧
    bytes o.val.val = bytes out.val ++ (List.range k).flatMap fun v =>
      (openedOf x).record g (rowsOf rows.val) v ((tableOf T).entry v).nonce) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro v it it' o hv' e ⟨o1, o2⟩
    have : g.s.recordLen * (v.val + 1) ≤ g.s.recordLen * x.session.shape.views.val := Nat.mul_le_mul_left _ hv'
    rw [Nat.mul_succ] at this
    rw [hs _ _ _ _ e]
    apply spec_bind (nonce_spec hT v (by omega)); intro c ec
    apply spec_bind (put_record_spec h x rows.deref v c o.val hx (by simpa using hr) (by simpa using hl) hv' (ec ▸ hc _ hv') (by omega))
    rintro u ⟨u1, u2⟩
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [Nat.mul_succ]; omega, ?_⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ← o2, ← ec, ← deref_val rows]
    exact u2
  · rintro it it' o e ⟨-, o2⟩
    rw [hd _ _ _ e]
    exact (spec_ok _).2 ⟨o, rfl, o2⟩
omit [Lock] in
theorem exist_spec (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32))) {T : table.Table} (hT : TableGood T) (n : Usize)
    (hv : T.terms.views.val = n.val) : party.Opened.vouch_loop0 ⟨0#usize, n⟩ z T true ⦃ b => b = true ↔
      ∀ v < n.val, ((tableOf T).entry v).nonce = noNonce ∨ ((tableOf T).entry v).nonce < z.val.val.length ⦄ := by
  unfold party.Opened.vouch_loop0
  refine spec_mono (all_loop _ (fun v => ((tableOf T).entry v).nonce = noNonce ∨ ((tableOf T).entry v).nonce < z.val.val.length)
    _ _ _ (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro v it it' b _ hj e
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (nonce_spec hT v (by omega))
    unfold party.Opened.vouch_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, ec, lift, zref, ← hc]
    rcases b with _ | _
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    rw [if_pos rfl]
    by_cases d : c.val = noNonce
    · rw [if_pos (UScalar.eq_of_val_eq (d.trans none_val.symm))]
      exact (spec_ok _).2 ⟨_, rfl, by simp [d]⟩
    · rw [if_neg fun e : c = table.NONE => d (e ▸ none_val)]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [decide_eq_true_eq, UScalar.lt_equiv, cast_size]
      simp [d]
  · intro it it' b e
    unfold party.Opened.vouch_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.Freshet.Prepare.Vouch
