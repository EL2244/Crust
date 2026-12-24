import Refine.GlazeKeygen.Proof.Store.Keys
/-! # Keys for all requests -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_need run_map run_pure run_orElse run_take run_done run_num run_within branch_ok branch_err residual_err)
open ControlFlow
open Glaze.Play (Keeps)
open Glaze.Start (reciprocal root)
open List (Forall₂)
namespace Sto
local instance : Inhabited glaze.params.Row := ⟨by repeat' first | exact default | constructor⟩
local instance : Inhabited glaze.params.Derived := ⟨by repeat' first | exact default | constructor⟩
variable [pingo.Keys] (hw : Words64) {s : store.Store} {st : Store}
include hw
theorem each_does (h : IsStore s st) (asked : Slice (U8 × Vec Usize))
    (hl : asked.length ≤ 2 ^ 30) {ys} (ad : Forall₂ (Admitted st) (owned asked.val) ys) (rows : Slice glaze.params.Row) (hr : rows.val = ys.map (·.1))
    (masks : Slice U32) (hm : nats masks.val = (owned asked.val).map fun a => word a.2.toFinset) (made : Option rests.Direct)
    (hd : match made with
      | some d => st.c.sets = [] ∧ IsDirect d st.held (((owned asked.val).map (·.2)).map (·.toFinset)) | none => st.c.sets ≠ [])
    (pairs : Slice U8) (hp : bytes pairs.val = st.body.take (32 * (st.c.N - 1))) (body : Slice U8) (hb : bytes body.val = st.tail) :
    Doing (fun K y => Forall₂ (Full reciprocal root st) K.val y) (s.each_key asked rows masks made pairs body (alloc.vec.Vec.new _))
      ((ys.zip (owned asked.val)).mapM fun y => st.key y.1 y.2.2) := by
  intro m
  have := usize_big
  have lo : (owned asked.val).length = asked.val.length := by simp [owned]
  have ly : ys.length = asked.val.length := ad.length_eq ▸ lo
  have ln : (ys.zip (owned asked.val)).length = asked.len.val := by simp [lo, ly]
  unfold store.Store.each_key
  refine Glaze.Runs.step (spec_mono (h.record.setup.cls.own_sets s.i (h.i.1 ▸ h.i.2)) fun own eo => ?_)
  rw [h.i.1] at eo
  refine Glaze.Runs.step (spec_mono (public_more hw h.record) fun p ep => Glaze.Runs.step (spec_mono (name_spec ep) fun g eg => ?_))
  unfold store.Store.each_key_loop
  rw [Pingo.Kg.mapM_range, ln]
  refine Pingo.mapM_loop _ _ (fun zs t (x : Vec glaze.session.Key) => t = m ∧ Forall₂ (Full reciprocal root st) x.val zs) _ _ _ m ⟨rfl, .nil⟩ ?_ ?_
  · rintro k it it' out zs t hk e lk ⟨rfl, q⟩
    have hk : k.val < asked.val.length := by simpa using hk
    have l1 : out.val.length = k.val := q.length_eq.trans lk
    obtain ⟨⟨x, v⟩, ix, ex⟩ := spec_imp_exists (Slice.index_usize_spec asked k hk)
    have eo' : (owned asked.val)[k.val]'(by omega) = (x.val, nats v.deref.val) := by simp [owned, ← ex]
    have a := (List.forall₂_iff_get.1 ad).2 k.val (by omega) (by omega)
    simp only [List.get_eq_getElem, eo'] at a
    rw [getElem!_pos _ k.val (by omega), List.getElem_zip, eo']
    simp only [store.Store.each_key_loop.body, e, ix, bind_tc_ok, uncurry_apply_pair]
    have lm : masks.val.length = asked.val.length := by rw [← nats_length, hm, List.length_map, lo]
    refine Glaze.Runs.step ?_; step as ⟨w, ew⟩
    have ew : w.val = word (nats v.deref.val).toFinset := by
      rw [ew, Pingo.Kg.nats_get hm _ (by omega), getElem!_pos _ k.val (by simp; omega), List.getElem_map, eo']
    have held : s.held made own.deref k w body ⦃ r => ∃ z, r = .Ok z ∧ Has2 st (nats v.deref.val) z ⦄ := by
      unfold store.Store.held
      cases made with
      | none => exact entry_spec hw h hd own.deref (by rwa [deref_val]) a w ew body hb
      | some d =>
        have eL : ((owned asked.val).map (·.2))[k.val]'(by simp; omega) = nats v.deref.val := by rw [List.getElem_map, eo']
        refine spec_bind (packed_spec hw h hd.1 hd.2 (by simpa [lo] using hl) k (by simp; omega) (eL ▸ a)) fun z hz => (spec_ok _).2 ⟨z, rfl, eL ▸ hz⟩
    refine Glaze.Runs.step (spec_mono held ?_)
    rintro _ ⟨z, rfl, hz⟩
    simp only [branch_ok, bind_tc_ok]
    have lr : rows.val.length = asked.val.length := by rw [hr, List.length_map, ly]
    refine Glaze.Runs.step ?_; step as ⟨row, er⟩
    obtain rfl : row = (ys[k.val]'(by omega)).1 := by simp [er, hr]
    rw [← Option.map_id' (x := (st.key _ _ t).run)]
    refine Glaze.Runs.map (key_does hw h v.deref a z hz pairs hp g eg t) ?_
    rintro (K | e) (e' | y) - hy
    · exact hy.elim
    · simp only [branch_ok, bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.push_spec out K (by simp at hl; omega)) fun o eo => (spec_ok _).2 ⟨_, rfl, hy.2, ?_⟩
      rw [eo]; exact List.rel_append q (.cons hy.1 .nil)
    · cases (show e = e' from hy)
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨_, rfl, rfl⟩
    · exact hy.elim
  · rintro it it' out zs t e lk ⟨rfl, q⟩
    simp only [store.Store.each_key_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q, rfl⟩
theorem derive_does (h : IsStore s st) (asked : Slice (U8 × Vec Usize))
    (hl : asked.length ≤ 2 ^ 30) {W} {I : Workers W} {w} (hI : Returns I w) :
    Doing (fun K y => Forall₂ (Full reciprocal root st) K.val y) (s.derive I asked w) (st.keys (owned asked.val)) := by
  intro m
  have cl := h.record.setup.cls
  have f := cl.facts
  have N : 5 < st.c.N ∧ st.c.N ≤ 25 := by have := f.sizes; exact ⟨by show _ < st.x.s.c.N; omega, this.2.2.1⟩
  unfold store.Store.derive Store.keys
  rw [run_bind]
  refine Pingo.An.doing_bind (admit_all_does h.record h.i.1 asked hl) m (fun ⟨rows, masks⟩ ys ⟨h1, h2, h3⟩ => ?_) fun e => by
    simp only [branch_err, bind_tc_ok, residual_err]; exact refuse e
  dsimp only at h1 h2
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Glaze.Runs.step (spec_mono (body_spec hw h.record _ _ _ h.kept.1 rfl (Pingo.Kg.hashed_length ..)) fun r hr => ?_)
  rw [if_pos ⟨rfl, by rw [h.i.1]⟩] at hr
  obtain ⟨a, b, y, rfl, ea, eb, ey⟩ := hr
  have ly : 32 * (st.c.N - 1) ≤ y.val.length := by rw [← bytes_length, ey, h.kept.2, Class.body]; omega
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  obtain ⟨n, en, hn⟩ := spec_imp_exists cl.n
  have hn : n.val = st.c.N := hn
  simp only [en, bind_tc_ok]
  refine Glaze.Runs.step ?_; step as ⟨i1, e1⟩
  refine Glaze.Runs.step ?_; step as ⟨i2, e2⟩
  refine Glaze.Runs.step ?_; step as ⟨pairs, ep, _⟩
  refine Glaze.Runs.step ?_; step as ⟨i4, e4⟩
  refine Glaze.Runs.step ?_; step as ⟨i5, e5⟩
  refine Glaze.Runs.step ?_; step as ⟨body, et, _⟩
  have ep : bytes pairs.val = st.body.take (32 * (st.c.N - 1)) := by
    rw [ep]; simp only [List.slice, List.drop_zero, Nat.sub_zero, bytes_take, ey, e2, e1, hn]
  have et : bytes body.val = st.tail := by rw [et, bytes_drop, ey, e5, e4, hn]; rfl
  have em : s.record.s.class.list.sets.val = [] ↔ st.c.sets = [] := by rw [← cl.names.2]; exact List.map_eq_nil_iff.symm
  simp only [space_eq, branch_ok, glaze.list.List.impl.sets, bind_tc_ok]
  refine Glaze.Runs.step ?_; step as ⟨c, ec⟩
  by_cases he : st.c.sets = []
  swap
  · rw [if_neg (by simpa [ec] using em.not.2 he), if_pos fun z => (he z).elim]
    refine (each_does hw h asked hl h3 rows.deref (by rwa [deref_val]) masks.deref (by rwa [deref_val]) none he pairs ep body et m).mono ?_
    rintro (u | e) (e' | y) - hy <;> exact hy
  rw [if_pos (by simpa [ec] using em.2 he)]
  refine Glaze.Runs.step (spec_mono (redraw_spec hw h he a b ea eb body et masks.deref (((owned asked.val).map (·.2)).map (·.toFinset))
    (by rw [deref_val, h2]; simp) (by simpa [owned] using hl) (fun S hS => ?_) hI) fun r hr => ?_)
  · obtain ⟨_, m1, rfl⟩ := List.mem_map.1 hS
    obtain ⟨x, m2, rfl⟩ := List.mem_map.1 m1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m2
    have a := (List.forall₂_iff_get.1 h3).2 i hi (h3.length_eq ▸ hi)
    exact ⟨a.set.2.2.2.1, List.mem_toFinset.2 a.set.2.1, a.card ▸ (f.rows _ a.row.1).2.2.2.2.2.2⟩
  by_cases g : st.held.Good ∧ st.held.drawn = st.tail.drop (st.tail.length - 32)
  swap
  · rw [if_neg g] at hr
    subst hr
    rw [if_neg fun z => g (z he)]
    simp only [branch_err, bind_tc_ok, residual_err]; exact refuse _
  rw [if_pos g] at hr
  obtain ⟨d, rfl, hd⟩ := hr
  rw [if_pos fun _ => g]
  simp only [branch_ok, bind_tc_ok]
  refine (each_does hw h asked hl h3 rows.deref (by rwa [deref_val]) masks.deref (by rwa [deref_val]) (some d) ⟨he, hd⟩ pairs ep body et m).mono ?_
  rintro (u | e) (e' | y) - hy <;> exact hy
omit hw in
theorem copied (asked : Slice (U8 × Slice Usize)) (hl : asked.length ≤ 2 ^ 30) : ∃ v : Slice (U8 × Vec Usize), owned v.val = asks asked.val ∧
    v.length ≤ 2 ^ 30 ∧ ∀ (s : store.Store) W (I : Workers W) w, s.keys I asked w = s.derive I v w := by
  obtain ⟨v, e, hv⟩ := spec_imp_exists (copy_spec asked asked.length 0#usize asked.len (alloc.vec.Vec.new _) (by simp) (by simp)
    (by simp at hl ⊢; omega))
  have hv : owned v.val = asks asked.val := by rw [hv]; simp [owned, asks]
  refine ⟨v.deref, by rwa [deref_val], ?_, fun s W I w => by simp only [store.Store.keys, space_eq, branch_ok, e, bind_tc_ok]⟩
  have := congrArg List.length hv
  simp [owned, asks] at this hl ⊢; omega
theorem keys_full (h : IsStore s st) (asked : Slice (U8 × Slice Usize)) {W} {I : Workers W} {w}
    (hl : asked.length ≤ 2 ^ 30) (hI : Returns I w) :
    Does (s.keys I asked w) (st.keys (asks asked.val)) [] fun K y => Forall₂ (Full reciprocal root st) K.val y := by
  obtain ⟨v, e1, e2, e3⟩ := copied asked hl
  rw [Does, e3, ← e1]
  refine (derive_does hw h v e2 hI []).mono ?_
  rintro (u | e) (e' | y) - hy <;> first | exact hy | exact hy.1
theorem keys_changed (h : IsStore s st) (asked : Slice (U8 × Slice Usize)) {W} (I : Workers W) (w) (hl : asked.length ≤ 2 ^ 30)
    (record body tag rows) (b : Vec U8) (e : text b = record ++ body ++ tag) (l1 : record.length = st.x.bytes.length) (l3 : tag.length = 32)
    (bad : ¬ (kidOf record = st.x.kid ∧ tag = tagOf st.x.kid st.i body)) (ad : ((asks asked.val).mapM st.admit []).run = some (.ok rows)) :
    store.Store.keys I { s with kept := ⟨b⟩ } asked w = ok (.Err .Test) := by
  obtain ⟨v, e1, e2, e3⟩ := copied asked hl
  have a := admit_all_does (s := { s with kept := ⟨b⟩ }) h.record h.i.1 v e2 []
  rw [e1, ad] at a
  obtain ⟨r, er, hr⟩ := spec_imp_exists a
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (body_spec hw (s := { s with kept := ⟨b⟩ }) h.record _ _ _ e l1 l3)
  rw [if_neg (h.i.1 ▸ bad)] at hz
  subst hz
  cases r with
  | Err _ => exact hr.elim
  | Ok r => obtain ⟨a, b⟩ := r; rw [e3, store.Store.derive, er]; simp only [branch_ok, branch_err, bind_tc_ok, uncurry_apply_pair, ez, residual_err]
end Sto

end Refine.GlazeKeygen
