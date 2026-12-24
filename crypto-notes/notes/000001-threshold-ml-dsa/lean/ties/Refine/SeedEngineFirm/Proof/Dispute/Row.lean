import Refine.SeedEngineFirm.Proof.Dispute.RowCalls
/-! # Step 3 of the search at one row -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}

theorem false_terms_spec (h : OnTest C I u v) (ha : Idle C a v W) {n0 n1 n2 n3 n4 : Usize} (en : a.ask.n.val = [n0, n1, n2, n3, n4])
    (ho : (Slots.order v.t)[n2.val]? = some n0.val) (hk : n0.val < v.P.lines.val.length) (hr : classOf (line v.P n0.val).ring = C.cls)
    (hi : n1.val < (line v.P n0.val).count.val) {r} (hd : IsReads v.P (line v.P n0.val) n1.val r) {c : Slice (alloc.vec.Vec (sums.Value T))} {z}
    (hc : AreClaims C ((reads v.P (line v.P n0.val) n1.val).map fun _ => IsWhole (line v.P n0.val).ring) c.val z) (hz : ByRank v.P z)
    {l : Slice T} {before} (hl : C.Are l.val before) (hb : ByRank v.P before) :
    walk.row.Walk.false_terms I a u (line v.P n0.val, n1) r c l ⦃ s => s.val = names (preparers v.P) fun j =>
      (lines C v)[n2.val]?.elim 0 (factor C · n1.val) * rowTerm C v (line v.P n0.val) n1.val (z.getD j []) (W.factors.getD j []) ≠ before.getD j 0 ⦄ := by
  have few := h.few
  have lc := hc.length_eq
  have fa : AllAre C a.factors W.factors := ha.1.2.2.2.1
  have lf := fa.length_eq
  obtain ⟨f1, f2⟩ := ha.2.factors
  unfold ByRank at hz hb f1
  dsimp only at f1 f2
  unfold walk.row.Walk.false_terms walk.row.Walk.false_terms_loop
  refine spec_bind (walk_factor h ha en ho hi) fun t ht => names_loop _ _ _ _ (by simp; omega) ?_
    fun it it' s e => by simp [walk.row.Walk.false_terms_loop.body, e]
  intro j it it' s hj e hs
  obtain ⟨h1, h2⟩ := claims_at hc (j := j.val) (by omega)
  have jf : j.val < W.factors.length := by omega
  simp only [walk.row.Walk.false_terms_loop.body, e, bind_tc_ok, lift]
  step as ⟨q, eq⟩
  subst eq
  step as ⟨f, ef⟩
  have hf : C.Are f.deref.val (W.factors.getD j.val []) := by
    rw [List.getD_eq_getElem _ _ jf, deref_val, ef]; exact (List.forall₂_iff_get.1 fa).2 _ (by omega) jf
  refine spec_bind (row_term_spec h.toOn hk hr hi hd h1 h2 hf (by rw [List.getD_eq_getElem _ _ jf]; exact f2 _ (List.getElem_mem jf))) fun t1 g1 => ?_
  refine spec_bind (h.laws.whole.times' g1 ht) fun t2 g2 => spec_bind (slice_is hl j (by rw [Are.length hl]; omega)) fun t3 g3 => ?_
  refine spec_bind (h.laws.same _ _ g2.1 g3.1) fun g hg => ?_
  exact mark_rank ha.all j hj g (by rw [hg, g2.2, g3.2, not_not, mul_comm]) s hs it'
theorem false_parts_spec (h : OnTest C I u v) (ha : Idle C a v W) {base} (hb : IsBase C v.P base) {k} (hk : k < v.P.lines.val.length)
    (hn : C.narrow (line v.P k).ring) {f : Slice (alloc.vec.Vec (sums.Value T))} {g : ℕ → ℕ → R} (lf : ByRank v.P f.val)
    (hf : ∀ j (hj : j < f.val.length), BySlot C v.P (IsWhole (line v.P k).ring) f.val[j].val (g j)) {p : Slice (Array U64 8#usize)} {before}
    (hp : List.Forall₂ C.IsPt p.val before) (lb : ByRank v.P before) : walk.row.Walk.false_parts I a base (line v.P k) f p ⦃ s =>
      s.val = names (preparers v.P) fun j => ¬ C.Agree (bitsOf (line v.P k).ring) (g j ((line v.P k).slot.elim 0 (·.val))) (before.getD j 0) ⦄ := by
  have few := h.few
  have lp := hp.length_eq
  obtain ⟨ok, fr, -⟩ := h.facts.lines k hk
  have sl := (slot_lt h.valid ok).1
  have es := slot_of (line v.P k)
  have S := h.laws.smalls h.valid _ hb
  unfold ByRank at lf lb
  unfold walk.row.Walk.false_parts walk.row.Walk.false_parts_loop
  simp only [lift, bind_tc_ok]
  refine names_loop _ _ _ _ (by simp; omega) ?_ fun it it' s e => by simp [walk.row.Walk.false_parts_loop.body, e]
  intro j it it' s hj e hs
  have hq := hf j.val (by omega)
  have lq := hq.length
  simp only [walk.row.Walk.false_parts_loop.body, e, bind_tc_ok, lift]
  step as ⟨q, eq⟩
  subst eq
  step as ⟨t, et⟩
  step as ⟨w, ew⟩
  have h1 : C.IsPt t.small (g j.val ((line v.P k).slot.elim 0 (·.val))) := by
    simpa [(h.laws.narrow _ hn).1, ← es, ← et] using (hq.at (s := (core.option.Option.unwrap_or (line v.P k).slot 0#usize).val) (by omega)).2
  have h2 : C.IsPt w (before.getD j.val 0) := by
    rw [List.getD_eq_getElem _ _ (by omega), ew]; exact (List.forall₂_iff_get.1 hp).2 _ (by omega) (by omega)
  refine spec_bind (bits_spec _) fun n en => spec_bind (agree_spec h.laws h.valid hb (S.near _ _ h1) (S.near _ _ h2) n
    (en ▸ bits_le fr h.facts.wires.1)) fun b hb' => ?_
  exact mark_rank ha.all j hj b (by rw [hb', en, not_not]) s hs it'
theorem unfit_lane_spec (h : OnTest C I u v) (ha : Idle C a v W) (r : rows.Reads) {lanes : List (ℕ × ℕ)}
    (hr : r.lanes.val.map (fun a => (a.1.val, a.2.val)) = lanes) (hn : ∀ p ∈ lanes, Named C v.toSeen (.lane p.1 p.2)) {forms}
    {c : Slice (alloc.vec.Vec (sums.Value T))} {z} (hc : AreClaims C forms c.val z) (hz : ByRank v.P z) (lf : forms.length = lanes.length) :
    walk.row.Walk.unfit_lane I a v.P r c ⦃ s => s.map (·.val) = firstOf lanes.length fun k =>
      ¬ FitsAt C v (.lane (lanes.getD k (0, 0)).1 (lanes.getD k (0, 0)).2) (column z k) ⦄ := by
  have ll : lanes.length = r.lanes.len.val := by simp [← hr]
  unfold walk.row.Walk.unfit_lane walk.row.Walk.unfit_lane_loop
  rw [ll]
  refine first_scan _ _ _ (fun k it it' hk e => ?_) fun it it' e => by simp [walk.row.Walk.unfit_lane_loop.body, e]
  simp only [walk.row.Walk.unfit_lane_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  refine spec_bind (alloc.vec.Vec.index_usize_spec _ k (by simpa using hk)) ?_
  rintro ⟨w, i⟩ ew
  have eq : lanes.getD k.val (0, 0) = (w.val, i.val) := by rw [List.getD_eq_getElem _ _ (by omega)]; simp [← hr, ← ew]
  have nm := hn _ (eq ▸ List.getD_eq_getElem lanes (0, 0) (show k.val < _ by omega) ▸ List.getElem_mem _)
  refine spec_bind (column_spec hc k (by omega)) fun q hq => spec_bind (fit_spec h ha (some w) (.lane w.val i.val) (fun _ _ _ => nm) rfl
    (x := q.deref) (by simpa using hq) (by simpa [ByRank, column_length] using hz)) fun g hg => ?_
  rw [eq]
  split
  · next p => exact (spec_ok _).2 (.inr ⟨rfl, not_not.2 (hg.1 p)⟩)
  · next p => exact (spec_ok _).2 (.inl ⟨rfl, mt hg.2 p⟩)

theorem row_step [X : Ext] {aes} (A : Aes X aes) (h : Turn C I d v a W cache x y) (ho : IsOuter J o v.toSeen) {before} {l : Slice T}
    {p : Slice (Array U64 8#usize)} (term : Bool)
    (hw : if term then W.wait = .term before ∧ C.Are l.val before else W.wait = .part before ∧ List.Forall₂ C.IsPt p.val before) :
    walk.row.Walk.row I J a d.v cache o (l, p, term) x ⦃ r a' c => Moves C v (onRow C v W term before y) (either r) a' c ⦄ := by
  have H := h.toOnTest
  have ha := h.idle
  have hc := h.cache
  have L := h.laws
  obtain ⟨hx, hy⟩ := h.answers
  obtain ⟨n0, n1, n2, n3, n4, en, eW, -⟩ := ha.numbers
  have ok := h.ok.wait
  have T := h.test.test.2.1
  obtain ⟨all, hb, hk, hr, hi, h1, h2⟩ : W.asked = preparers v.P ∧ ByRank v.P before ∧ n0.val < v.P.lines.val.length ∧
      classOf (line v.P n0.val).ring = C.cls ∧ n1.val < (line v.P n0.val).count.val ∧ (term = true → (Slots.order v.t)[n2.val]? = some n0.val) ∧
      (term = false → C.narrow (line v.P n0.val).ring) := by
    cases term
    · simp only [hw.1, eW, List.getElem!_cons_zero, List.getElem!_cons_succ] at ok
      exact ⟨ok.1, ok.2.1, ok.2.2.1, (L.narrow _ ok.2.2.2.1).2, ok.2.2.2.2, nofun, fun _ => ok.2.2.2.1⟩
    · simp only [hw.1, eW, List.getElem!_cons_zero, List.getElem!_cons_succ] at ok
      rcases List.mem_append.1 (List.mem_of_getElem? ok.2.2.1) with m | m
      · exact ⟨ok.1, ok.2.1, (T.small _ m).1, (L.narrow _ (T.small _ m).2.1).2, ok.2.2.2, fun _ => ok.2.2.1, nofun⟩
      · exact ⟨ok.1, ok.2.1, (T.whole _ m).1, congrArg classOf (T.whole _ m).2.1, ok.2.2.2, fun _ => ok.2.2.1, nofun⟩
  unfold walk.row.Walk.row onRow
  simp only [uncurry_apply_pair, L.rings.1, bind_tc_ok, eW, List.getElem!_cons_zero, List.getElem!_cons_succ]
  refine spec_bind h.base fun base hbase => ?_
  step as ⟨m0, e0⟩
  step as ⟨m1, e1⟩
  obtain ⟨rfl, rfl⟩ : n0 = m0 ∧ n1 = m1 := by simp [e0, e1, en]
  simp only [h.plan]
  refine spec_bind (line_at n0 hk) ?_
  rintro _ rfl
  refine spec_bind (reads_spec h.words h.facts hk n1 hi) fun r ⟨hd, _, hl⟩ => spec_bind (ring_whole _) fun g hg => ?_
  have lr : r.lanes.val.length = (reads v.P (line v.P n0.val) n1.val).length := by rw [← hd.1]; simp
  refine spec_bind (fromElem_spec _ _ rfl _) fun f ef => read_step H ha hc hbase hx hy _ (by simp [ef, List.forall₂_iff_get, lr, hg]) _
    (fun e => by simp only [from_err, bind_tc_ok]) fun c z hz lz => ?_
  have rz : ByRank v.P z := by rw [ByRank, lz, hy, all]
  have hz' := (deref_val c).symm ▸ hz
  refine spec_bind (row_forms H.toOn hk hr hi hd hz' hc (rz ▸ members_le _) n0 rfl) fun forms ⟨lf, hf⟩ => ?_
  have lf' : ByRank v.P forms.deref.val := by rw [ByRank, deref_val, lf]; exact rz
  have hf' : ∀ j (hj : j < forms.deref.val.length), BySlot C v.P (IsWhole (line v.P n0.val).ring) forms.deref.val[j].val
    (formOf C v (line v.P n0.val) n1.val (z.getD j [])) := by simpa using hf
  refine spec_bind (Pₘ := fun s : U32 => s.val = names (preparers v.P) fun j => if term = true then
      (lines C v)[n2.val]?.elim 0 (factor C · n1.val) * rowTerm C v (line v.P n0.val) n1.val (z.getD j []) (W.factors.getD j []) ≠ before.getD j 0
    else ¬ C.Agree (bitsOf (line v.P n0.val).ring) (formOf C v (line v.P n0.val) n1.val (z.getD j []) ((line v.P n0.val).slot.elim 0 (·.val)))
      (before.getD j 0)) ?_ fun bad eb => named_step ha hc bad eb _ (fun e => by simp only [from_err, bind_tc_ok]) ?_
  · cases term
    · simpa using false_parts_spec H ha hbase hk (h2 rfl) lf' hf' hw.2 hb
    · simpa using false_terms_spec H ha en (h1 rfl) hk hr hi hd hz' rz hw.2 hb
  have nm : ∀ q ∈ reads v.P (line v.P n0.val) n1.val, Named C v.toSeen (.lane q.1 q.2) := fun q m => ⟨(hl q m).1, (hl q m).2.2, (hl q m).2.1 ▸ hr⟩
  refine spec_bind (unfit_lane_spec H ha r hd.1 nm hz' rz (by simp)) fun s hs => ?_
  simp only [find_zip (reads v.P (line v.P n0.val) n1.val) (0, 0), decide_eq_true_eq, ← hs]
  cases s with
  | some k =>
    have lk : k.val < (reads v.P (line v.P n0.val) n1.val).length := (firstOf_some.1 hs.symm).1
    simp only [Option.map_some, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ k (lk.trans_eq lr.symm)) ?_
    rintro ⟨w, i⟩ ew
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ k (lk.trans_eq lr.symm)) ?_
    rintro _ rfl
    have eq : (reads v.P (line v.P n0.val) n1.val).getD k.val (0, 0) = (w.val, i.val) := by
      rw [List.getD_eq_getElem _ _ lk]; simp [← hd.1, ← ew]
    have m : (w.val, i.val) ∈ reads v.P (line v.P n0.val) n1.val := eq ▸ List.getD_eq_getElem _ (0, 0) lk ▸ List.getElem_mem _
    rw [← ew, eq]
    refine spec_bind (descend_move A H ha hc ho (.Lane w i) (nm _ m) hz' rz k (by simpa using lk) ?_) fun ⟨_, _, _⟩ hm => (spec_ok _).2 hm
    rw [List.getD_eq_getElem _ _ (by simpa using lk), List.getElem_map]
    exact (hl _ m).2.1 ▸ Iff.rfl
  | none =>
    simp only [Option.map_none]
    refine spec_bind (owner_spec h.facts n0) fun U eU => named_step ha hc U eU _ (fun e => by simp only [from_err, bind_tc_ok]) ?_
    cases term
    · cases placeOf v.P n0.val <;> exact (spec_ok _).2 (ha.stuck hc)
    have lc : cache.places.val.length = v.P.lines.val.length := by simpa using congrArg List.length hc.2.2.1
    simp only [if_true]
    step as ⟨q, eq⟩
    have eq : q.map (·.val) = placeOf v.P n0.val := by
      have := congrArg (·[n0.val]?) hc.2.2.1
      simpa [eq, List.getElem?_eq_getElem (lc ▸ hk), hk] using this
    rw [← eq]
    cases q with
    | none => exact spec_bind (Pₘ := fun r => r = (walk.STUCK, a)) ((spec_ok _).2 rfl) fun _ e => e ▸ (spec_ok _).2 (ha.stuck hc)
    | some q => exact spec_bind (after_row_spec H ha hc en hk hr hi q eq.symm lf' hf') fun ⟨_, _⟩ hm => (spec_ok _).2 hm

end Refine.SeedEngineFirm.Dispute
