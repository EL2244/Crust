import Refine.ChainDesk.Proof.Lookups
/-! # Announced blocks -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard.Spec (Calls)
open Refine.ChainBoard.Proof (deref ret)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

theorem length_le_of_keys {V : Type} {m : List (ℕ × V)} (h : Rises m) {b : ℕ} (hb : ∀ x ∈ m, x.1 ≤ b) : m.length ≤ b + 1 := by
  have nd : (m.map (·.1)).Nodup := List.pairwise_map.2 (h.imp ne_of_lt)
  have := (List.subperm_of_subset nd (l₂ := List.range (b + 1)) fun k hk => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    exact List.mem_range.2 (Nat.lt_succ_of_le (hb x hx))).length_le
  simpa using this
theorem length_le_sum {T : Type} (q : ℕ → T → Bool) (n : ℕ) (l : List T) (h : ∀ x ∈ l, ∃ k < n, q k x) :
    l.length ≤ ∑ k ∈ Finset.range n, l.countP (q k) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨k, hk, e⟩ := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    have one : 1 ≤ ∑ j ∈ Finset.range n, if q j x then 1 else 0 :=
      le_trans (by simp [e]) (Finset.single_le_sum (f := fun j => if q j x then 1 else 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hk))
    simp only [List.countP_cons, Finset.sum_add_distrib, List.length_cons]
    omega
theorem map_len {K V : Type} (m : BTreeMap K V Global) (h : m.items.length < 2 ^ 32) :
    ∃ n : Usize, BTreeMap.len core.core.clone.CloneGlobal m = ok n ∧ n.val = m.items.length :=
  ⟨_, rfl, Rust.usize_mk_val _ (by have := Rust.usize_big; omega)⟩

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {n : ℕ}

theorem seen_le {h : Heard P} (g : h.Good n) : h.seen.length ≤ 64 * (n + 1) := by
  refine (length_le_sum (fun k x => (look x.2.voters k).isSome) (n + 1) h.seen fun x hx => ?_).trans ?_
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (g.voters x hx).2.1
    exact ⟨y.1, Nat.lt_succ_of_le ((g.voters x hx).2.2 y hy).2.1, look_isSome.2 ⟨y, hy, rfl⟩⟩
  · refine (Finset.sum_le_card_nsmul _ _ 64 fun k _ => ?_).trans (by simp [Nat.mul_comm])
    have := (g.few k).1
    rwa [Heard.own, ← List.countP_eq_length_filter] at this

variable {h : desk.heard.Heard P}

theorem mem_seen {x} (hx : x ∈ h.seen.items) : (toKey x.1, toSeen x.2) ∈ (toHeard h).seen := List.mem_map.2 ⟨x, hx, rfl⟩

theorem r_seen (g : Rises (toHeard h).seen) : Rises (ChainStreams.read toKey toSeen h.seen) := g
theorem r_told (g : (toHeard h).Good n) : Rises (ChainStreams.read (fun k : U16 => k.val) (fun v : U64 => v.val) h.told) :=
  g.maps.2.1
theorem r_early (g : (toHeard h).Good n) : Rises (ChainStreams.read id
  (fun v : alloc.vec.Vec ((U64 × U64 × Digest) × U32) => v.val.map fun x => (toKey x.1, x.2.val)) h.early) := g.maps.2.2
theorem r_voters {z : desk.heard.Seen} (g : Rises (toSeen z).voters) :
    Rises (ChainStreams.read (fun k : U16 => k.val) (fun v : U32 => v.val) z.voters) := g

theorem heard_wait (hP : Peers c o) (g : (toHeard h).Good n) (p : P) (x size) : desk.heard.Heard.wait c o h p x size ⦃ r =>
    toHeard r = { toHeard h with early := put (toHeard h).early p (if ((look (toHeard h).early p).getD []).length < 64
      then (look (toHeard h).early p).getD [] ++ [(toKey x, size.val)] else (look (toHeard h).early p).getD []) } ⦄ := by
  have := Rust.usize_big
  unfold desk.heard.Heard.wait
  obtain ⟨m, e, hm⟩ := remove_eq core.core.clone.CloneGlobal o hP.peer (r_early g) p
  have lk : look (toHeard h).early p = (found id h.early p).map fun v => v.val.map fun x => (toKey x.1, x.2.val) :=
    look_read (f := id) (m := h.early) (g := fun v : alloc.vec.Vec ((U64 × U64 × Digest) × U32) =>
      v.val.map fun x : (U64 × U64 × Digest) × U32 => (toKey x.1, x.2.val)) p
  have r' := hm ▸ (r_early g).erase (id p)
  simp only [e, bind_tc_ok, uncurry_apply_pair, hP.clone]
  have fin : ∀ v : alloc.vec.Vec ((U64 × U64 × Digest) × U32),
      v.val.map (fun x => (toKey x.1, x.2.val)) = (look (toHeard h).early p).getD [] →
      (do let early1 ← if alloc.vec.Vec.len v < desk.RECENT then alloc.vec.Vec.push v (x, size) else ok v
          let (_, bm1) ← BTreeMap.insert core.core.clone.CloneGlobal o m p early1
          ok ({ h with early := bm1 } : desk.heard.Heard P)) ⦃ r =>
        toHeard r = { toHeard h with early := put (toHeard h).early p (if ((look (toHeard h).early p).getD []).length < 64
          then (look (toHeard h).early p).getD [] ++ [(toKey x, size.val)] else (look (toHeard h).early p).getD []) } ⦄ := by
    intro v hv
    have e64 : alloc.vec.Vec.len v < desk.RECENT ↔ v.val.length < 64 := by rw [UScalar.lt_equiv, recent]; simp
    rw [← hv, List.length_map]
    simp only [e64]
    have last : ∀ w : alloc.vec.Vec ((U64 × U64 × Digest) × U32),
        (do let (_, bm1) ← BTreeMap.insert core.core.clone.CloneGlobal o m p w
            ok ({ h with early := bm1 } : desk.heard.Heard P)) ⦃ r =>
          toHeard r = { toHeard h with early := put (toHeard h).early p (w.val.map fun x => (toKey x.1, x.2.val)) } ⦄ := by
      intro w
      obtain ⟨old, m', e', hm'⟩ := insert_eq core.core.clone.CloneGlobal hP.peer r' p w
      simp only [e', bind_tc_ok, uncurry_apply_pair]
      refine ret ?_
      simp only [toHeard, hm', hm, put_erase, id]
    split_ifs with q
    · step as ⟨w, hw⟩
      exact spec_mono (last w) fun r hr => by simpa [hw] using hr
    · rw [bind_tc_ok]; exact last v
  cases hf : found id h.early p with
  | none => rw [bind_tc_ok]; exact fin (alloc.vec.Vec.new _) (by simp [lk, hf])
  | some v => rw [bind_tc_ok]; exact fin v (by simp [lk, hf])

theorem heard_own (g : (toHeard h).Good n) (hn : n ≤ 128) (k : U16) : desk.heard.Heard.own c o h k ⦃ v =>
    v.val.map toKey = ((toHeard h).own k.val).map (·.1) ⦄ := by
  have big := Rust.usize_big
  have len : h.seen.items.length ≤ 64 * (n + 1) := by simpa [toHeard] using seen_le g
  unfold desk.heard.Heard.own desk.heard.Heard.own_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine iter_fold _ (fun v : alloc.vec.Vec (U64 × U64 × Digest) => v.val.map toKey)
    (fun a y => if (look (toSeen y.2).voters k.val).isSome then a ++ [toKey y.1] else a) (fun i v => v.val.length ≤ i) _ _ _
    (by simp) ?_ ?_
  · rintro ⟨a, b⟩ l x i hy hi hx
    simp only [desk.heard.Heard.own_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair]
    rw [contains_eq _ _ reads_u16 (r_voters (g.voters _ (mem_seen hy)).1), bind_tc_ok]
    split_ifs with q q' q'
    · step as ⟨w, hw⟩
      exact ⟨_, rfl, by simp [hw], by simp [hw]; omega⟩
    · exact absurd q q'
    · exact absurd q' q
    · exact ret ⟨_, rfl, rfl, by omega⟩
  · intro x hx _
    simp only [desk.heard.Heard.own_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
    refine ret ⟨_, rfl, ?_⟩
    have : ∀ (l : List ((U64 × U64 × Digest) × desk.heard.Seen)) (a : List Told),
        l.foldl (fun a y => if (look (toSeen y.2).voters k.val).isSome then a ++ [toKey y.1] else a) a =
          a ++ ((l.map fun x => (toKey x.1, toSeen x.2)).filter fun x => (look x.2.voters k.val).isSome).map (·.1) := by
      intro l
      induction l with
      | nil => simp
      | cons y l ih => intro a; rw [List.foldl_cons, ih]; split_ifs with q <;> simp [q]
    rw [hx, this]; rfl

theorem make_room_spec (g : (toHeard h).Good n) (hn : n ≤ 128) (told) (k : U16) :
    desk.heard.Heard.make_room c o { h with told } k ⦃ r =>
      toHeard r = { toHeard { h with told } with seen := (toHeard h).makeRoom k.val } ⦄ := by
  unfold desk.heard.Heard.make_room
  refine spec_bind (heard_own (c := c) (o := o) g hn k) fun v hv => ?_
  have hl : v.val.length = ((toHeard h).own k.val).length := by simpa using congrArg List.length hv
  have e64 : alloc.vec.Vec.len v ≥ desk.RECENT ↔ ¬ ((toHeard h).own k.val).length < 64 := by
    rw [ge_iff_le, UScalar.le_equiv, recent, ← hl]; simp
  simp only [e64]
  unfold Heard.makeRoom
  by_cases q : ((toHeard h).own k.val).length < 64
  · rw [if_neg (not_not.2 q)]
    refine ret ?_
    split
    · rw [if_pos q]; rfl
    · rfl
  · rw [if_pos q]
    rcases eo : (toHeard h).own k.val with _ | ⟨⟨x, s⟩, rest⟩
    · simp [eo] at q
    have hm : (x, s) ∈ (toHeard h).seen := (List.mem_filter.1 (show (x, s) ∈ (toHeard h).own k.val by simp [eo])).1
    rw [eo] at hv q
    have h0 : 0 < v.val.length := by rw [hl, eo]; simp
    step as ⟨y, hy⟩
    have ey : toKey y = x := by
      have := congrArg (·[0]?) hv
      simpa [hy, List.getElem?_eq_getElem h0] using this
    obtain ⟨m, e, hm'⟩ := remove_eq core.core.clone.CloneGlobal (keyOrd core.cmp.OrdU64) reads_told (r_seen g.maps.1) y
    have lk := look_read (f := toKey) (g := toSeen) (m := h.seen) y
    rw [ey, show look (ChainStreams.read toKey toSeen h.seen) x = some s from look_of_mem g.maps.1 hm] at lk
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 lk.symm
    simp only [e, hz, bind_tc_ok, uncurry_apply_pair, if_neg q]
    obtain ⟨u, e', hu⟩ := remove_eq core.core.clone.CloneGlobal core.cmp.OrdU16 reads_u16 (r_voters (g.voters _ hm).1) k
    simp only [e', bind_tc_ok, uncurry_apply_pair, BTreeMap.is_empty]
    have emp : u.items.isEmpty = true ↔ erase (toSeen z).voters k.val = [] := by
      rw [show erase (toSeen z).voters k.val = _ from hu.symm, read_eq_nil]; simp
    by_cases q' : erase (toSeen z).voters k.val = []
    · rw [if_pos (emp.2 q'), if_pos q']
      exact ret (by simp only [toHeard, hm', ey])
    · rw [if_neg fun z => q' (emp.1 z), if_neg q']
      step as ⟨y', hy'⟩
      obtain ⟨old, m', e'', hm''⟩ := insert_eq core.core.clone.CloneGlobal reads_told (hm' ▸ (r_seen g.maps.1).erase _) y'
        ({ z with voters := u } : desk.heard.Seen)
      simp only [e'', bind_tc_ok, uncurry_apply_pair]
      refine ret ?_
      simp only [toHeard, hm'', hm', hy', ← hy, ey, put_erase]
      simp only [toSeen, hu]

theorem faults_spec (k : Usize) (h1 : 1 ≤ k.val) :
    chain_core.committee.faults k ⦃ x => x.val = _root_.Consensus.Receipts.faults k.val ⦄ := by
  unfold chain_core.committee.faults _root_.Consensus.Receipts.faults
  step as ⟨y, hy⟩
  step as ⟨x, hx⟩
  rw [hx, hy]

theorem note_spec (g : (toHeard h).Good n) (hn : n ≤ 128) (m : Usize) (h1 : 1 ≤ m.val) (k : U16) (x size) :
    let s := (look ((toHeard h).makeRoom k.val) (toKey x)).getD {}
    let voters := put s.voters k.val size.val
    let ask : Bool := _root_.Consensus.Receipts.faults m.val < voters.length ∧ s.asked = false
    desk.heard.Heard.note c o h m k x size ⦃ r => (toHeard r.2, r.1) =
      ({ toHeard h with told := put (toHeard h).told k.val (Told.view (toKey x))
                        seen := put ((toHeard h).makeRoom k.val) (toKey x) { s with voters, asked := s.asked || ask } },
        decide (s.lacks = some true), ask) ⦄ := by
  intro s voters ask
  obtain ⟨view, rest⟩ := x
  obtain ⟨rm, sub, -⟩ := Heard.makeRoom_spec g k.val
  unfold desk.heard.Heard.note
  obtain ⟨old, t, e, ht⟩ := insert_eq core.core.clone.CloneGlobal reads_u16 (r_told g) k view
  simp only [uncurry_apply_pair, e, bind_tc_ok]
  refine spec_bind (make_room_spec g hn t k) fun h1 e1 => ?_
  have s1 : ChainStreams.read toKey toSeen h1.seen = (toHeard h).makeRoom k.val := congrArg Heard.seen e1
  obtain ⟨u, eu, hu⟩ := remove_eq core.core.clone.CloneGlobal (keyOrd core.cmp.OrdU64) reads_told (s1 ▸ rm) (view, rest)
  simp only [eu, bind_tc_ok, uncurry_apply_pair]
  have fin : ∀ z : desk.heard.Seen, toSeen z = s → Rises s.voters → s.voters.length ≤ 129 →
      (do let (_, bm2) ← BTreeMap.insert core.core.clone.CloneGlobal core.cmp.OrdU16 z.voters k size
          let news ← desk.heard.Seen.lacked { z with voters := bm2 }
          let i1 ← BTreeMap.len core.core.clone.CloneGlobal bm2
          let i2 ← chain_core.committee.faults m
          let ask ← if i1 > i2 then ok (¬ z.asked : Bool) else ok false
          let ask1 ← if z.asked then ok true else ok ask
          let (_, bm3) ← BTreeMap.insert core.core.clone.CloneGlobal (keyOrd core.cmp.OrdU64) u (view, rest)
            { z with voters := bm2, asked := ask1 }
          ok ((news, ask), ({ h1 with seen := bm3 } : desk.heard.Heard P))) ⦃ r => (toHeard r.2, r.1) =
      ({ toHeard h with told := put (toHeard h).told k.val (Told.view (toKey (view, rest)))
                        seen := put ((toHeard h).makeRoom k.val) (toKey (view, rest))
                          { s with voters, asked := s.asked || ask } }, decide (s.lacks = some true), ask) ⦄ := by
    intro z hz rv lv
    have ez : ChainStreams.read (fun k : U16 => k.val) (fun v : U32 => v.val) z.voters = s.voters := congrArg Seen.voters hz
    obtain ⟨old', v, ev, hv⟩ := insert_eq core.core.clone.CloneGlobal reads_u16 (r_voters (hz ▸ rv)) k size
    rw [ez] at hv
    have lv' : v.items.length = voters.length := by
      rw [← length_read (f := fun k : U16 => k.val) (g := fun v : U32 => v.val), hv]
    have := length_put_le rv k.val size.val
    obtain ⟨i1, ei, hi⟩ := map_len v (by rw [lv']; show (put _ _ _).length < _; omega)
    have nw : desk.heard.Seen.lacked { z with voters := v } = ok (decide (s.lacks = some true)) := by
      rw [← hz]; unfold desk.heard.Seen.lacked toSeen; rcases z.lacks with _ | _ | _ <;> rfl
    simp only [ev, bind_tc_ok, uncurry_apply_pair, nw, ei]
    refine spec_bind (faults_spec m ‹_›) fun f hf => ?_
    have ea : (if i1 > f then ok (¬ z.asked : Bool) else ok false) = (ok ask : Result Bool) := by
      have za : z.asked = s.asked := congrArg Seen.asked hz
      simp only [gt_iff_lt, UScalar.lt_equiv, hi, hf, lv', ask, za]
      split_ifs with q <;> simp [q]
    have eb : (if z.asked then ok true else ok ask) = (ok (s.asked || ask) : Result Bool) := by
      rw [show z.asked = s.asked from congrArg Seen.asked hz]; cases s.asked <;> rfl
    simp only [ea, eb, bind_tc_ok]
    obtain ⟨old'', y, ey, hy⟩ := insert_eq core.core.clone.CloneGlobal reads_told (hu ▸ (s1 ▸ rm : Rises _).erase _) (view, rest)
      ({ z with voters := v, asked := s.asked || ask } : desk.heard.Seen)
    simp only [ey, bind_tc_ok, uncurry_apply_pair]
    refine ret (Prod.ext ?_ rfl)
    have e2 : toHeard { h1 with seen := y } = { toHeard h1 with seen := ChainStreams.read toKey toSeen y } := rfl
    simp only [e2, e1, hy, hu, s1, put_erase]
    have zl : z.lacks = s.lacks := congrArg Seen.lacks hz
    simp only [toSeen, hv, zl]
    simp only [toHeard, ht]
    rfl
  have lk := look_read (f := toKey) (g := toSeen) (m := h1.seen) (view, rest)
  rw [s1] at lk
  cases hf : found toKey h1.seen (view, rest) with
  | none =>
    have es : s = {} := by simp only [s, lk, hf]; rfl
    simp only [BTreeMapKVGlobal.new, bind_tc_ok]
    exact fin ⟨⟨[]⟩, none, false⟩ (by rw [es]; rfl) (by rw [es]; exact List.Pairwise.nil) (by rw [es]; simp)
  | some z =>
    have es : s = toSeen z := by simp only [s, lk, hf]; rfl
    have hm : (toKey (view, rest), s) ∈ (toHeard h).makeRoom k.val := mem_of_look (by rw [lk, hf, es]; rfl)
    obtain ⟨b, hb, -, r1, -, r2, -⟩ := sub _ hm
    rw [bind_tc_ok]
    exact fin z es.symm r1 (length_le_of_keys (b := 128) r1 fun y hy => (((g.voters b hb).2.2 y (r2 y hy)).2.1).trans hn)

theorem have_spec (hP : Peers c o) (g : (toHeard h).Good n) (hn : n ≤ 128) {ch : desk.Chain P} (hk : Known ch) (p x size) :
    desk.heard.Heard.have c o h ch p x size ⦃ r =>
      (toHeard r.2, r.1) = (toHeard h).have (toChain H ch) p (toKey x) size.val ⦄ := by
  obtain ⟨view, height, d⟩ := x
  have l0 : h.length.val ≠ 0 := ne_of_gt g.length
  have hh := hk.height
  have dv : (ch.height.val + 1) / h.length.val ≤ ch.height.val + 1 := Nat.div_le_self ..
  have ahead : desk.heard.Heard.ahead c o h ch p height ⦃ b => b = true ↔
      height.val / h.length.val = (ch.height.val + 1) / h.length.val + 1 ∧ p ∈ ch.names.val.val ⦄ := by
    unfold desk.heard.Heard.ahead
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have e : i = i3 ↔ height.val / h.length.val = (ch.height.val + 1) / h.length.val + 1 := by
      rw [UScalar.eq_equiv, hi, h3, h2, h1]
    simp only [e, deref, bind_tc_ok]
    split_ifs with q
    · refine spec_bind (place_spec hP _ p (by simpa using hk.lists.1)) fun j hj => ret ?_
      have : j.isSome ↔ p ∈ ch.names.val.val := by
        rw [← place_isSome, show place ch.names.val.val p = _ from by simpa using hj.symm]; simp
      simp [q, this]
    · simp [q]
  have counts : ∀ k : U16, desk.heard.Heard.counts c o h ch k (view, height, d) size ⦃ b => b = true ↔
      ch.height.val < height.val ∧ 4 ≤ ch.voters.val.val.length ∧
        height.val / h.length.val = (ch.height.val + 1) / h.length.val ∧ size.val ≤ h.largest.val ∧
          ∀ last ∈ look (toHeard h).told k.val, last < view.val ⦄ := by
    intro k
    unfold desk.heard.Heard.counts
    have e4 : alloc.vec.Vec.len ch.voters.val ≥ 4#usize ↔ 4 ≤ ch.voters.val.val.length := by
      rw [ge_iff_le, UScalar.le_equiv]; simp
    simp only [uncurry_apply_pair, gt_iff_lt, UScalar.lt_equiv, deref, bind_tc_ok, e4]
    split_ifs with q1 q2
    · step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      have e : i3 = i5 ↔ height.val / h.length.val = (ch.height.val + 1) / h.length.val := by
        rw [UScalar.eq_equiv, h3, h5, h4]
      have es : UScalar.cast .Usize size ≤ h.largest ↔ size.val ≤ h.largest.val := by
        rw [UScalar.le_equiv]; simp
      simp only [e, lift, bind_tc_ok, es]
      split_ifs with q3 q4
      · unfold desk.heard.Heard.rises
        rw [get_eq _ _ reads_u16 (r_told g), show look (toHeard h).told k.val = (found (·.val) h.told k).map (·.val) from
          look_read (f := fun k : U16 => k.val) (m := h.told) k]
        cases found (·.val) h.told k <;> simp [q1, q2, q3, q4]
      · simp [q4]
      · simp [q3]
    · simp [q2]
    · simp [q1]
  unfold desk.heard.Heard.have Heard.have
  simp only [uncurry_apply_pair]
  refine spec_bind ahead fun b hb => ?_
  by_cases q : height.val / h.length.val = (ch.height.val + 1) / h.length.val + 1 ∧ p ∈ ch.names.val.val
  · rw [if_pos (hb.2 q), if_pos (show Told.height (toKey (view, height, d)) / (toHeard h).length =
      ((toChain H ch).height + 1) / (toHeard h).length + 1 ∧ p ∈ (toChain H ch).names from q)]
    exact spec_bind (heard_wait hP g p _ size) fun r hr => ret (by rw [hr])
  · rw [if_neg fun z => q (hb.1 z), if_neg (show ¬ (Told.height (toKey (view, height, d)) / (toHeard h).length =
      ((toChain H ch).height + 1) / (toHeard h).length + 1 ∧ p ∈ (toChain H ch).names) from q)]
    simp only [deref, bind_tc_ok]
    refine spec_bind (place_spec hP _ p (by simpa using hk.lists.2)) fun j hj => ?_
    rw [show place (toChain H ch).voters p = j.map (·.val) from by simpa [toChain] using hj.symm]
    cases j with
    | none => exact ret rfl
    | some k =>
      refine spec_bind (counts k) fun b hb => ?_
      cases b
      · have : ¬ _ := fun z => Bool.false_ne_true (hb.2 z)
        simp only [Option.map_some, Bool.false_eq_true, if_false]
        exact ret (by rw [if_neg]; exact this)
      · simp only [Option.map_some, if_true]
        refine spec_mono (note_spec g hn _ (by have := (hb.1 rfl).2.1; simp; omega) k _ size) fun r hr => ?_
        rw [hr, if_pos (by exact hb.1 rfl)]
        rfl

theorem seen_change (g : Rises (toHeard h).seen) (x) : ∃ back,
    BTreeMap.get_mut core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket _) (keyOrd core.cmp.OrdU64) (keyOrd core.cmp.OrdU64)
      h.seen x = ok (found toKey h.seen x, back) ∧ back none = h.seen ∧
      look (toHeard h).seen (toKey x) = (found toKey h.seen x).map toSeen ∧
      ∀ z ∈ found toKey h.seen x, ∀ z' f, toSeen z' = f (toSeen z) →
        toHeard { h with seen := back (some z') } = (toHeard h).change (toKey x) f := by
  obtain ⟨back, e, h1, h2, h3⟩ := change_eq reads_told (r_seen g) x
  refine ⟨back, e, h1, h2.symm, fun z hz z' f hf => ?_⟩
  have lk : look (toHeard h).seen (toKey x) = some (toSeen z) := by rw [show look (toHeard h).seen _ = _ from h2.symm, hz]; rfl
  simp only [Heard.change, lk, Option.map_some, Option.getD_some, ← hf]
  simp only [toHeard, h3 z' (by rw [hz]; rfl)]

theorem replay_spec (hP : Peers c o) (hn : n ≤ 128) {ch : desk.Chain P} (hk : Known ch) (hv : ch.voters.val.length ≤ n) (p : P)
    (told : Slice ((U64 × U64 × Digest) × U32)) (g : (toHeard h).Good n) (asks : alloc.vec.Vec (U64 × U64 × Digest))
    (ha : asks.val.length + told.val.length ≤ Usize.max) (news : Bool) :
    desk.heard.Heard.replay c o h ch p told asks ⦃ r => (toHeard r.2.1, news || r.1, r.2.2.val.map toKey) =
      (told.val.map fun x => (p, toKey x.1, x.2.val)).foldl (fun r y => let z := r.1.have (toChain H ch) y.1 y.2.1 y.2.2
        (z.1, r.2.1 || z.2.1, if z.2.2 then r.2.2 ++ [y.2.1] else r.2.2)) (toHeard h, news, asks.val.map toKey) ∧
      (toHeard r.2.1).Good n ∧ r.2.2.val.length ≤ asks.val.length + told.val.length ⦄ := by
  unfold desk.heard.Heard.replay desk.heard.Heard.replay_loop
  refine index_fold _ (fun x : desk.heard.Heard P × alloc.vec.Vec (U64 × U64 × Digest) × Bool =>
      (toHeard x.1, news || x.2.2, x.2.1.val.map toKey))
    (fun r y => let z := r.1.have (toChain H ch) p (toKey y.1.1) y.1.2.val
      (z.1, r.2.1 || z.2.1, if z.2.2 then r.2.2 ++ [toKey y.1.1] else r.2.2))
    (fun i x => (toHeard x.1).Good n ∧ x.2.1.val.length ≤ asks.val.length + i) _ told.val _ (by simp) _ ⟨g, by simp⟩ ?_ ?_
  · rintro i it it' ⟨h', a, nw⟩ hi e ⟨g', hl⟩
    dsimp only at g' hl
    have ix : Slice.index_usize told i = ok told.val[i.val] := by
      obtain ⟨y, ey, hy⟩ := spec_imp_exists (Slice.index_usize_spec told i hi)
      rw [ey, hy]
    generalize told.val[i.val] = y at ix ⊢
    obtain ⟨key, size⟩ := y
    simp only [desk.heard.Heard.replay_loop.body, e, ix, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (have_spec (H := H) hP g' hn hk p key size) ?_
    rintro ⟨⟨new, ask⟩, h2⟩ e2
    have g2 : (toHeard h2).Good n := by
      have := Heard.have_good g' (toChain H ch) hv p (toKey key) size.val
      rwa [← e2] at this
    simp only [uncurry_apply_pair, ← e2]
    have en : (if nw then ok true else ok new) = (ok (nw || new) : Result Bool) := by cases nw <;> rfl
    simp only [en, bind_tc_ok]
    cases ask
    · exact ret ⟨_, rfl, by simp [Bool.or_assoc], g2, by dsimp only; omega⟩
    · simp only [if_true]
      refine spec_bind (alloc.vec.Vec.push_spec a key (by omega)) fun v hv' => ?_
      exact ret ⟨_, rfl, by simp [Bool.or_assoc, hv'], g2, by simp [hv']; omega⟩
  · rintro it it' ⟨h', a, nw⟩ e hx ⟨g', hl⟩
    simp only [desk.heard.Heard.replay_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine ret ⟨_, rfl, ?_, g', hl⟩
    rw [List.foldl_map, ← foldl_zipIdx]
    simpa using hx

theorem begin_spec (w : Words64) (hP : Peers c o) {ch : desk.Chain P} (hk : Known ch) (g : (toHeard h).Good ch.voters.val.length)
    (hs : (toHeard h).Small) (e0 : (toHeard h).seen = []) : desk.heard.Heard.begin c o h ch ⦃ r =>
      (toHeard r.2, r.1.1, r.1.2.val.map toKey) = (toHeard h).begin (toChain H ch) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have len : h.early.items.length < 2 ^ 50 := by have : (toHeard h).early.length < 2 ^ 50 := lt_of_le_of_lt (Nat.le_add_left ..) hs
                                                 simpa [toHeard] using this
  unfold desk.heard.Heard.begin desk.heard.Heard.begin_loop
  simp only [BTreeMap.clear, core.mem.take, BTreeMapKVGlobal.Insts.CoreDefaultDefault.default, BTreeMap.iter, bind_tc_ok,
    uncurry_apply_pair]
  refine spec_bind (iter_fold _ (fun x : desk.heard.Heard P × Bool × alloc.vec.Vec (U64 × U64 × Digest) =>
      (toHeard x.1, x.2.1, x.2.2.val.map toKey))
    (fun r y => (y.2.val.map fun x => (y.1, toKey x.1, x.2.val)).foldl (fun r y => let z := r.1.have (toChain H ch) y.1 y.2.1 y.2.2
        (z.1, r.2.1 || z.2.1, if z.2.2 then r.2.2 ++ [y.2.1] else r.2.2)) r)
    (fun i x => (toHeard x.1).Good ch.voters.val.length ∧ x.2.2.val.length ≤ 64 * i)
    (fun x => (toHeard x.1, x.2.1, x.2.2.val.map toKey) = (toHeard h).begin (toChain H ch)) _ _
    ⟨Heard.cleared_good g e0, by simp⟩ ?_ ?_) ?_
  · rintro ⟨p, told⟩ l ⟨h', nw, a⟩ i hy hi ⟨g', hl⟩
    dsimp only at g' hl
    have t64 : told.val.length ≤ 64 := by simpa using g.early _ (List.mem_map.2 ⟨_, hy, rfl⟩)
    simp only [desk.heard.Heard.begin_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (replay_spec (H := H) hP hk.lists.2 hk le_rfl p _ g' a (by simp; omega) nw) ?_
    rintro ⟨new, h2, a2⟩ ⟨e2, g2, l2⟩
    simp only [uncurry_apply_pair]
    have l2 : a2.val.length ≤ 64 * (i + 1) := by simp at l2; omega
    cases nw
    · exact ret ⟨_, rfl, by simpa using e2, g2, l2⟩
    · exact ret ⟨_, rfl, by simpa using e2, g2, l2⟩
  · rintro ⟨h', nw, a⟩ hx -
    simp only [desk.heard.Heard.begin_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
    refine ret ⟨_, rfl, ?_⟩
    rw [hx, Heard.begin, List.foldl_flatMap]
    simp only [toHeard, ChainStreams.read, List.foldl_map, List.map_map, id]
    rfl
  · rintro ⟨h', nw, a⟩ hx
    exact ret hx

theorem finalized_heard (g : (toHeard h).Good n) (hn : n ≤ 128) (height : U64) :
    desk.heard.Heard.finalized c o h height ⦃ r => toHeard r = (toHeard h).finalized height.val ⦄ := by
  have big := Rust.usize_big
  have len : h.seen.items.length ≤ 64 * (n + 1) := by simpa [toHeard] using seen_le g
  unfold desk.heard.Heard.finalized desk.heard.Heard.finalized_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine spec_bind (iter_fold _ (fun v : alloc.vec.Vec (U64 × U64 × Digest) => v.val.map toKey)
    (fun a y => if y.1.2.1.val ≤ height.val then a ++ [toKey y.1] else a) (fun i v => v.val.length ≤ i)
    (fun v => v.val.map toKey = ((toHeard h).seen.filter fun x => !decide (height.val < x.1.height)).map (·.1)) _ _
    (by simp) ?_ ?_) fun v hv => ?_
  · rintro ⟨⟨a, b, d⟩, s⟩ l x i hy hi hx
    simp only [desk.heard.Heard.finalized_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, UScalar.le_equiv]
    split_ifs with q
    · step as ⟨u, hu⟩
      exact ⟨_, rfl, by simp [hu], by simp [hu]; omega⟩
    · exact ret ⟨_, rfl, rfl, by omega⟩
  · intro x hx _
    simp only [desk.heard.Heard.finalized_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
    refine ret ⟨_, rfl, ?_⟩
    have : ∀ (l : List ((U64 × U64 × Digest) × desk.heard.Seen)) (a : List Told),
        l.foldl (fun a y => if y.1.2.1.val ≤ height.val then a ++ [toKey y.1] else a) a =
          a ++ ((l.map fun x => (toKey x.1, toSeen x.2)).filter fun x => !decide (height.val < Told.height x.1)).map (·.1) := by
      intro l
      induction l with
      | nil => simp
      | cons y l ih =>
        intro a
        have : Told.height (toKey y.1) = y.1.2.1.val := rfl
        rw [List.foldl_cons, ih]; split_ifs with q <;> simp [q, this, not_le.1]
    rw [hx, this]; rfl
  · refine spec_bind (remove_all_spec reads_told (r_seen g.maps.1) _) fun m hm => ret ?_
    rw [show (alloc.vec.Vec.deref v).val = v.val by simp, hv] at hm
    simp only [toHeard, Heard.finalized, hm]
    congr 1
    exact erase_failing g.maps.1 _

theorem heards (w : Words64) (hP : Peers c o) : Heards H c o := by
  refine ⟨fun length largest => by simp [desk.heard.Heard.new, BTreeMapKVGlobal.new, toHeard], fun h ch hk g hs =>
    ⟨have_spec hP g hk.lists.2 hk, fun x => ?_, fun x => ?_, fun x b => ?_, finalized_heard g hk.lists.2, begin_spec w hP hk g hs⟩⟩
  all_goals obtain ⟨back, e, h1, h2, h3⟩ := seen_change g.maps.1 x
  · unfold desk.heard.Heard.voted
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    cases hf : found toKey h.seen x with
    | none => exact ret (by simp [h1, Heard.voted, Heard.change, h2, hf])
    | some z => exact ret (h3 z hf _ _ rfl)
  · unfold desk.heard.Heard.taken Heard.taken
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    cases hf : found toKey h.seen x with
    | none => exact ret (by simp [h1, Heard.change, h2, hf])
    | some z => exact ret (Prod.ext (h3 z hf _ _ rfl) (by simp [h2, hf]))
  · unfold desk.heard.Heard.held Heard.held
    simp only [e, bind_tc_ok, uncurry_apply_pair, h2]
    cases hf : found toKey h.seen x with
    | none => exact ret (by simp [h1])
    | some z =>
      have same : toHeard { h with seen := back (some z) } = toHeard h := by
        refine (h3 z hf z id rfl).trans ?_
        simp only [Heard.change, h2, hf, Option.map_some, Option.getD_some, id]
        rw [put_same g.maps.1 (by rw [h2, hf]; rfl)]
      by_cases q : z.asked = true ∧ z.lacks = none
      · rw [if_pos ⟨toSeen z, rfl, q⟩]
        simp only [q.1, q.2, core.option.Option.is_none, Option.isNone_none, if_true]
        exact ret (Prod.ext (h3 z hf _ _ (by simp [toSeen, q.1])) (by simp))
      · rw [if_neg (by simpa [toSeen] using q)]
        dsimp only
        split_ifs with a b
        · exact absurd ⟨a, by simpa using b⟩ q
        all_goals exact ret (Prod.ext same rfl)
end Refine.ChainDesk
