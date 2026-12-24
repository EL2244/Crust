import Refine.Gyre.Proof.LeadDealing
/-! # coordinator.rs: the loops on dealings -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

/-- The first `k` strings have grown by `P`. -/
def Grown (own x : List Str) (P : ℕ → Bytes) (k : ℕ) : Prop :=
  x.length = own.length ∧ ∀ j (h : j < own.length) (h' : j < x.length), bytes x[j].val = bytes own[j].val ++ if j < k then P j else []
theorem Grown.zero (own : List Str) (P) : Grown own own P 0 := ⟨rfl, fun _ _ _ => by simp⟩
theorem Grown.here {own x : List Str} {P k} (h : Grown own x P k) (hk : k < own.length) (hk' : k < x.length) : x[k].val = own[k].val := by
  have := h.2 k hk hk'; rwa [if_neg (lt_irrefl _), List.append_nil, bytes_inj] at this
theorem Grown.step {own x : List Str} {P k} (h : Grown own x P k) (hk : k < own.length) {v : Str}
    (hv : bytes v.val = bytes own[k].val ++ P k) : Grown own (x.set k v) P (k + 1) := by
  refine ⟨by rw [List.length_set, h.1], fun j h1 h2 => ?_⟩
  rw [List.getElem_set]
  split
  · subst j; rw [if_pos (Nat.lt_succ_self _), hv]
  · rw [h.2 j h1 (h.1 ▸ h1)]; congr 1; exact if_congr (by omega) rfl rfl
theorem Grown.done {own x : List Str} {P} {α : Type} (h : Grown own x P own.length) {g : List α} {F G : α → Bytes}
    (ho : own.map (bytes ·.val) = g.map F) (hP : ∀ j (hj : j < g.length), P j = G g[j]) : x.map (bytes ·.val) = g.map fun l => F l ++ G l := by
  have l : own.length = g.length := by simpa using congrArg List.length ho
  refine List.ext_getElem (by simp [h.1, l]) fun j h1 h2 => ?_
  have hj : j < g.length := by simpa using h2
  have := congrArg (·[j]?) ho
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (l ▸ hj : j < own.length), Option.map_some,
    Option.some.injEq] at this
  simp only [List.getElem_map]
  rw [h.2 j (l ▸ hj) (by simpa using h1), if_pos (l ▸ hj), this, hP j hj]
theorem spread_spec (hw : Words64) (hs : BatchIs c.shape d.batch) (hB : Sane d.batch) (i : ℕ) (dealers : alloc.vec.Vec U32) (n : Usize)
    (hn : n.val = dealers.val.length) (hin : ∀ l ∈ nats dealers.val, l ∈ d.batch.listed) (own : alloc.vec.Vec Str)
    (ho : own.val.length = n.val) (hz : ∀ v ∈ own.val, v.val.length ≤ 2 ^ 40) (b : Str) (st : alloc.vec.Vec Usize) (hp : Places d i st.val)
    (hl : b.val.length = d.parcelAt i d.batch.listed.length) :
    Coordinator.dealt_loop1_loop0 ⟨0#usize, n⟩ c.shape.listed dealers own b st ⦃ x =>
      Grown own.val x.val (fun j => d.parcel i (bytes b.val) ((nats dealers.val).getD j 0)) own.val.length ⦄ := by
  unfold Coordinator.dealt_loop1_loop0
  have hmax := links_max hw
  have hfew := hB.few
  refine index_loop _ (fun k (x : alloc.vec.Vec Str) => Grown own.val x.val (fun j => d.parcel i (bytes b.val) ((nats dealers.val).getD j 0)) k) _ _ _ _ (by simp) (Grown.zero ..) ?_ ?_
  · intro k it it' x hk e h
    simp only [Coordinator.dealt_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨l, el⟩
    have g1 : (nats dealers.val).getD k.val 0 = l.val := by simp [nats, List.getD_eq_getElem?_getD, el, show k.val < dealers.val.length by omega]
    have g2 : l.val ∈ d.batch.listed := hin _ (List.mem_map.2 ⟨l, el ▸ List.getElem_mem _, rfl⟩)
    refine spec_bind (place_spec _ l (by rw [deref_val, hs.listed]; exact hB.nodup)) fun p ep => ?_
    rw [deref_val, hs.listed] at ep
    have pl : p.val < d.batch.listed.length := ep ▸ List.idxOf_lt_length_of_mem g2
    have gp : d.batch.listed.getD p.val 0 = l.val := ep ▸ lead_getD_place g2
    have := h.1
    have := hp.1
    step as ⟨v, back, ev, eb⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have e2' : i2.val = d.parcelAt i p.val := by rw [e2]; exact hp.2 _ _
    have e4' : i4.val = d.parcelAt i (p.val + 1) := by rw [e4, ← e3]; exact hp.2 _ _
    have := leadAt_succ d i pl
    have := leadAt_mono d i (show p.val + 1 ≤ d.batch.listed.length by omega) le_rfl
    have := hB.parcelLen i (d.batch.listed.getD p.val 0)
    step as ⟨s, es, ls⟩
    have ev' : v.val = own.val[k.val].val := by rw [ev]; exact h.here (by omega) _
    have := hz _ (List.getElem_mem (show k.val < own.val.length by omega))
    have ls : s.val.length ≤ 2 ^ 26 := by rw [es]; simp [List.slice]; omega
    refine spec_bind (Rust.extend_spec v s (by rw [ev']; omega)) fun v2 e2 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    exact h.step (by omega) (by rw [e2, bytes_append, ev', es, e2', e4', lead_parcel_cut hB _ _ pl, gp, g1])
  · intro it it' x e h
    simp only [Coordinator.dealt_loop1_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, ho ▸ h⟩
theorem requests_spec (hw : Words64) {r : links.Request} {m : Party.Request} (hr : RequestIs r m) (hm : m.active.length ≤ 128 ∧ m.blocks.length ≤ 128)
    (n : Usize) (own : alloc.vec.Vec Str) (ho : own.val.length = n.val) (hz : ∀ v ∈ own.val, v.val.length ≤ 2 ^ 40) :
    Coordinator.dealt_loop2 ⟨0#usize, n⟩ r.active r.blocks own ⦃ x => Grown own.val x.val (fun _ => m.bytes) own.val.length ⦄ := by
  unfold Coordinator.dealt_loop2
  have hmax := links_max hw
  refine index_loop _ (fun k (x : alloc.vec.Vec Str) => Grown own.val x.val (fun _ => m.bytes) k) _ _ _ _ (by simp) (Grown.zero ..) ?_ ?_
  · intro k it it' x hk e h
    simp only [Coordinator.dealt_loop2.body, e, bind_tc_ok]
    have := h.1
    step as ⟨v, back, ev, eb⟩
    have ev' : v.val = own.val[k.val].val := by rw [ev]; exact h.here (by omega) _
    have := hz _ (List.getElem_mem (show k.val < own.val.length by omega))
    refine spec_bind (request_put_spec _ m hr v (by rw [ev']; omega)) fun v2 e2 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    exact h.step (by omega) (by rw [e2, ev', List.append_assoc]; rfl)
  · intro it it' x e h
    simp only [Coordinator.dealt_loop2.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, ho ▸ h⟩
/-- The places of the answers `g` among all answers. -/
def KeptAt (a : List (U32 × Str)) (dealers : List U32) (places : List Usize) (g : Party.Answers) : Prop :=
  nats dealers = g.map (·.1) ∧ places.map (fun p => (said a).getD p.val (0, [])) = g ∧ ∀ p ∈ places, p.val < a.length
theorem said_at {a : List (U32 × Str)} {k : ℕ} (hk : k < a.length) : (said a).getD k (0, []) = (a[k].1.val, bytes a[k].2.val) := by
  simp [said, List.getD_eq_getElem?_getD, hk]
theorem said_grow {a : List (U32 × Str)} {k : ℕ} (hk : k < a.length) : (said a).take (k + 1) = (said a).take k ++ [(a[k].1.val, bytes a[k].2.val)] := by
  rw [List.take_add_one]; simp [said, hk]
theorem sort_dealers (hw : Words64) (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (a : Slice (U32 × Str)) (ha : Ans d (said a.val)) :
    Coordinator.dealt_loop0 ⟨0#usize, Slice.len a⟩ c a (alloc.vec.Vec.new U32) (alloc.vec.Vec.new Usize) ⦃ c' dealers places =>
      Mirrors c' (d.name (((said a.val).filter fun x => ¬ d.Dealt O x.1 x.2).map (·.1))) ∧ Keeps c c' ∧
      KeptAt a.val dealers.val places.val ((said a.val).filter fun x => d.Dealt O x.1 x.2) ⦄ := by
  unfold Coordinator.dealt_loop0
  have hmax := links_max hw
  have few : a.val.length ≤ 128 := by have := ha.1.length_le; have := hf.small; simp [said] at *; omega
  refine index_loop _ (fun k (x : Coordinator × alloc.vec.Vec U32 × alloc.vec.Vec Usize) =>
    Mirrors x.1 (d.name ((((said a.val).take k).filter fun x => ¬ d.Dealt O x.1 x.2).map (·.1))) ∧ Keeps c x.1 ∧
    KeptAt a.val x.2.1.val x.2.2.val (((said a.val).take k).filter fun x => d.Dealt O x.1 x.2) ∧ x.2.1.val.length ≤ k ∧ x.2.2.val.length ≤ k)
    _ _ _ _ (by simp) ⟨hi, .refl _, ⟨rfl, rfl, nofun⟩, le_rfl, le_rfl⟩ ?_ ?_
  · rintro k it it' ⟨x, ds, ps⟩ hk e ⟨h1, h2, h3, h4, h5⟩
    have hk : k.val < a.val.length := by simpa using hk
    dsimp only at h1 h2 h3 h4 h5
    simp only [Coordinator.dealt_loop0.body, e, bind_tc_ok]
    have rd : Slice.index_usize a k = ok a.val[k.val] := by
      obtain ⟨y, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec a k hk); rw [e1, e2]
    have mem : (a.val[k.val].1.val, bytes a.val[k.val].2.val) ∈ said a.val := List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩
    have m1 := hf.members.2 _ (ha.1.2 _ (List.mem_map_of_mem mem))
    have m2 := (ha.2 _ mem).1
    rw [said_grow hk]
    show (Slice.index_usize a k >>= _) ⦃ _ ⦄
    simp only [rd, bind_tc_ok]
    generalize ey : a.val[k.val] = y at *
    obtain ⟨i, v⟩ := y
    refine spec_bind (lead_holds_spec hw hA h1 (hf.name _) i m1 v.deref (by rw [deref_val]; rintro q; simp [q] at m2)) fun t ht => ?_
    rw [deref_val] at ht
    have ht : t = true ↔ d.Dealt O i.val (bytes v.val) := ht
    split
    · rename_i q
      step as ⟨ds', e1⟩
      step as ⟨ps', e2⟩
      refine ⟨_, rfl, ?_, h2, ⟨?_, ?_, fun p hp => ?_⟩, by simp [e1]; omega, by simp [e2]; omega⟩
      · simpa [List.filter_append, ht.1 q] using h1
      · dsimp only; rw [e1, nats_append, h3.1]; simp [List.filter_append, ht.1 q, nats]
      · simp only [e2, List.map_append, h3.2.1, List.filter_append, List.map_cons, List.map_nil, said_at hk, ey]; simp [ht.1 q]
      · rcases List.mem_append.1 (e2 ▸ hp) with hp | hp
        exacts [h3.2.2 p hp, List.mem_singleton.1 hp ▸ hk]
    · rename_i q
      have q : ¬ d.Dealt O i.val (bytes v.val) := fun h => q (ht.2 h)
      refine spec_bind (name_spec h1 (hf.name _) i m1) fun x' ⟨n1, n2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, h2.trans n2, ?_, h4.trans (Nat.le_succ _), h5.trans (Nat.le_succ _)⟩
      · rw [name_append] at n1; simpa [List.filter_append, q] using n1
      · simpa [List.filter_append, q] using h3
  · rintro it it' ⟨x, ds, ps⟩ e ⟨h1, h2, h3, -⟩
    simp only [Coordinator.dealt_loop0.body, e, bind_tc_ok]
    have : (said a.val).take (Slice.len a).val = said a.val := List.take_of_length_le (by simp [said])
    rw [this] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3⟩
theorem lead_gather_spec (hw : Words64) (hA : Answers O) (hs : BatchIs c.shape d.batch) (hB : Sane d.batch) (a : Slice (U32 × Str))
    (dealers : alloc.vec.Vec U32) (places : alloc.vec.Vec Usize) {g : Party.Answers} (hk : KeptAt a.val dealers.val places.val g)
    (hg : ∀ x ∈ g, x.1 ∈ d.batch.listed ∧ x.2.length = d.parcelAt x.1 d.batch.listed.length) (few : g.length ≤ 128)
    (n : Usize) (hn : n.val = g.length) (h0 : c.headers.val = []) (h1 : c.seals.val = []) (common : Str) (hc : common.val.length ≤ 256)
    (own : alloc.vec.Vec Str) (ho : own.val = List.replicate n.val (alloc.vec.Vec.new U8)) :
    Coordinator.dealt_loop1 ⟨0#usize, n⟩ c.task.kind c.task.committee.f c.task.committee.t c.task.committee.label c.task.committee.origin c.task.committee.parent
      c.task.committee.keys c.task.committee.links c.task.sharing c.task.attempts c.task.at_once c.task.form c.task.target c.book c.stage
      c.shape.session c.shape.listed c.shape.spare c.shape.objections c.shape.f c.shape.len c.newcomers c.members c.headers c.seals
      c.objections c.log c.seen c.sent c.away c.behind c.view c.idle_view c.side c.lacking c.held c.vouched c.shadow c.live c.left
      c.sums c.request c.d c.first c.tried c.mu c.challenges c.psi c.doubts c.rho c.made c.givers c.gifts a dealers places n common own
    ⦃ hd se co ow => strings hd = g.map (Party.cut ·.2 1 d.batch.headerLen) ∧
      strings se = g.map (fun x => d.batch.listed.flatMap fun l =>
        if l = x.1 then Party.zeros Party.sealBytes else (d.parcel x.1 x.2 l).take Party.sealBytes) ∧
      bytes co.val = bytes common.val ++ g.flatMap (fun x => Party.cut x.2 1 (d.batch.headerLen + Party.sigBytes)) ∧
      co.val.length = common.val.length + g.length * (d.batch.headerLen + 4627) ∧
      strings ow = g.map (fun l => g.flatMap fun x => d.parcel x.1 x.2 l.1) ∧ ∀ v ∈ ow.val, v.val.length ≤ 2 ^ 40 ⦄ := by
  unfold Coordinator.dealt_loop1
  have hmax := links_max hw
  have hh := hB.headerLen
  have ld : dealers.val.length = g.length := by simpa using congrArg List.length hk.1
  have lp : places.val.length = g.length := by simpa using congrArg List.length hk.2.1
  refine index_loop _ (fun k (x : alloc.vec.Vec Str × alloc.vec.Vec Str × Str × alloc.vec.Vec Str) =>
    strings x.1 = (g.take k).map (Party.cut ·.2 1 d.batch.headerLen) ∧
      strings x.2.1 = (g.take k).map (fun x => d.batch.listed.flatMap fun l =>
        if l = x.1 then Party.zeros Party.sealBytes else (d.parcel x.1 x.2 l).take Party.sealBytes) ∧
      bytes x.2.2.1.val = bytes common.val ++ (g.take k).flatMap (fun x => Party.cut x.2 1 (d.batch.headerLen + Party.sigBytes)) ∧
      x.2.2.1.val.length = common.val.length + k * (d.batch.headerLen + 4627) ∧
      strings x.2.2.2 = g.map (fun l => (g.take k).flatMap fun x => d.parcel x.1 x.2 l.1) ∧ ∀ v ∈ x.2.2.2.val, v.val.length ≤ k * 2 ^ 26)
    _ _ _ _ (by simp) ⟨by simp [strings, h0], by simp [strings, h1], by simp, by simp, ?_, ?_⟩ ?_ ?_
  · simp [strings, ho, hn, List.map_const']
  · intro v hv; rw [ho] at hv; simp [List.eq_of_mem_replicate hv]
  · rintro k it it' ⟨hd, se, co, ow⟩ hlt e ⟨i1, i2, i3, i4, i5, i6⟩
    dsimp only at i1 i2 i3 i4 i5 i6
    have kg : k.val < g.length := hn ▸ hlt
    have l1 : hd.val.length = k.val := by have := congrArg List.length i1; simp [strings] at this; omega
    have l2 : se.val.length = k.val := by have := congrArg List.length i2; simp [strings] at this; omega
    have l5 : ow.val.length = g.length := by simpa [strings] using congrArg List.length i5
    simp only [Coordinator.dealt_loop1.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    have pl : p.val < a.val.length := hk.2.2 p (ep ▸ List.getElem_mem _)
    have rd : Slice.index_usize a p = ok a.val[p.val] := by
      obtain ⟨y, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec a p pl); rw [e1, e2]
    have eg : g[k.val] = (a.val[p.val].1.val, bytes a.val[p.val].2.val) := by
      rw [← said_at pl, ep]; simp [← hk.2.1]
    simp only [rd, bind_tc_ok]
    generalize a.val[p.val] = y at *
    obtain ⟨j, b⟩ := y
    dsimp only at eg ⊢
    step as ⟨i, ei⟩
    have ei' : i.val = g[k.val].1 := by
      have := congrArg (·[k.val]?) hk.1
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem kg, List.getElem?_eq_getElem (ld ▸ kg : k.val < dealers.val.length)] at this
      rw [ei]; simpa using this
    obtain ⟨g1, g2⟩ := hg _ (List.getElem_mem kg)
    rw [← ei'] at g1 g2
    have eb : g[k.val].2 = bytes b.val := by rw [eg]
    rw [eb, bytes_length] at g2
    refine spec_bind (lead_parcels_spec (d := d) hw hA (by exact hs) hB i g1) fun st hp => ?_
    have := hp.1
    have m0 := leadAt_mono d i.val (Nat.zero_le _) le_rfl
    rw [leadAt_zero] at m0
    step as ⟨i13, e13⟩
    have e13' : i13.val = 1 + d.batch.headerLen + 4627 := by rw [e13, hp.2, leadAt_zero]
    step as ⟨s2, es2, _⟩
    have ls2 : s2.val.length = d.batch.headerLen + 4627 := by rw [es2]; simp [List.slice]; omega
    have bk := Nat.mul_le_mul (show k.val ≤ 128 by omega) (show d.batch.headerLen + 4627 ≤ 21011 by omega)
    refine spec_bind (Rust.extend_spec co s2 (by omega)) fun co' ec => ?_
    refine spec_bind (header_len_spec _ _ (by exact hs) hB) fun i14 e14 => ?_
    step as ⟨i15, e15⟩
    step as ⟨s3, es3, _⟩
    step as ⟨v24, e24⟩
    step as ⟨hd', ehd⟩
    step as ⟨i', ei2⟩
    obtain rfl : i' = i := ei2.trans ei.symm
    refine spec_bind (lead_seals_spec (d := d) hw hA (by exact hs) hB i' b.deref st.deref (by rwa [deref_val]) (by rwa [deref_val]))
      fun v26 e26 => ?_
    step as ⟨se', ese⟩
    refine spec_bind (spread_spec hw hs hB i'.val dealers n (by omega) (fun l hl => ?_) ow (by omega) (fun v hv => ?_) b st hp g2) fun ow' eo => ?_
    · rw [hk.1] at hl; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl; exact (hg x hx).1
    · have := i6 v hv; omega
    have tk : g.take (k.val + 1) = g.take k.val ++ [(i'.val, bytes b.val)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem kg, ei', ← eb]; rfl
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, fun v hv => ?_⟩ <;> try dsimp only
    · rw [tk, List.map_append, ← i1, strings, strings, ehd, List.map_append, List.map_singleton, List.map_singleton, e24, es3,
        slice_cut _ _ _ d.batch.headerLen (by omega)]
    · rw [tk, List.map_append, ← i2, strings, strings, ese, List.map_append, List.map_singleton, List.map_singleton, e26, deref_val]
    · rw [tk, ec, bytes_append, i3, List.flatMap_append, List.flatMap_singleton, List.append_assoc, es2,
        slice_cut _ _ _ (d.batch.headerLen + Party.sigBytes) (e13'.trans (Nat.add_assoc ..))]
    · rw [ec, List.length_append, i4, ls2]; ring
    · rw [tk]
      simp only [List.flatMap_append, List.flatMap_singleton]
      exact eo.done i5 fun j hj => by rw [hk.1]; simp [List.getD_eq_getElem?_getD, hj]
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
      have h' : j < ow.val.length := eo.1 ▸ hj
      have := congrArg List.length (eo.2 j h' hj)
      have := i6 _ (List.getElem_mem h')
      have := hB.parcelLen i'.val ((nats dealers.val).getD j 0)
      simp only [bytes_length, List.length_append, if_pos h', Party.Lead.parcel, Party.cut, List.length_take] at *
      omega
  · rintro it it' ⟨hd, se, co, ow⟩ e ⟨i1, i2, i3, i4, i5, i6⟩
    simp only [Coordinator.dealt_loop1.body, e, bind_tc_ok]
    rw [hn, List.take_length] at i1 i2 i3 i5
    rw [hn] at i4 i6
    exact (spec_ok _).2 ⟨_, rfl, i1, i2, i3, i4, i5, fun v hv => by have := i6 v hv; omega⟩
theorem loop3_eq : @Coordinator.dealt_loop3 = @Coordinator.dealt_loop1 := rfl
theorem loop4_eq : @Coordinator.dealt_loop4 = @Coordinator.dealt_loop2 := rfl
end Refine.Gyre
