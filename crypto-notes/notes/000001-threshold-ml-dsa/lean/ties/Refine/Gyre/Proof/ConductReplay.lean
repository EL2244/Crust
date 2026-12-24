import Gyre.Party.Proof.Lists
import Refine.Gyre.Proof.ConductSign
/-! # conduct.rs: the replay of a disclosed batch -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre _root_.Gyre.Engine
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [gyre.Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead} {a : Slice (U32 × Str)}

theorem Room.frame (h : Room d) (k i : ℕ) : (d.frame k i).length < 2 ^ 60 := by
  unfold Party.Lead.frame
  cases e : d.log[k]? with
  | none => simp
  | some x =>
    have := List.single_le_sum (l := d.log.map fun e => 8 + e.common.length + (e.own.map List.length).sum) (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (List.mem_of_getElem? e))
    have h2 : (x.own.getD (d.members.idxOf i) []).length ≤ (x.own.map List.length).sum := by
      rw [List.getD_eq_getElem?_getD]
      cases e' : x.own[d.members.idxOf i]? with
      | none => simp
      | some b => exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_of_getElem? e'))
    have := h.1
    simp only [Option.elim_some, List.length_append, Party.word, List.length_map, List.length_range]
    omega
/-- The recorded digest of the reply of a listed party to message number k. -/
theorem recorded (hi : Mirrors c d) (hf : Firm O d) {k i : Usize} (hk : k.val < d.log.length) {p : ℕ} (hp : p ∈ d.batch.listed) (e : i.val = d.place p)
    {β : Type} {f : Option (Array U8 64#usize) → Result β} {Q : β → Prop}
    (h : ∀ x o, d.log[k.val]? = some x → x.replies.getD (d.place p) none = o.map (bytes ·.val) → f o ⦃ Q ⦄) {x : coordinator.Entry}
    (hx : x = c.log.val[k.val]'(hi.length ▸ hk)) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option (Array U8 64#usize))) x.replies i >>= f) ⦃ Q ⦄ := by
  have e1 : d.log[k.val]? = some (entry x) := by rw [← hi.log, List.getElem?_map, List.getElem?_eq_getElem (hi.length ▸ hk), hx]; rfl
  have l : i.val < x.replies.val.length := by
    have := (hf.log _ (List.mem_of_getElem? e1)).2.2
    simp only [entry, List.length_map] at this
    rw [this, e]; exact hf.place hp
  refine spec_bind (vec_get _ _ l) fun o ho => h _ o e1 ?_
  rw [← e, entry, List.getD_eq_getElem _ _ (by simpa using l), List.getElem_map, ho]
theorem faithful_spec (hW : Words64) (hA : Answers O) {R} (hS : Simulates O R) (hi : Mirrors c d) (hf : Firm O d) (hr : ∀ k i, (d.frame k i).length < 2 ^ 60) (h3 : 3 ≤ d.log.length)
    {x y} (hx : R false x y) (p : U32) (hp : p.val ∈ d.members) (hy : y.me = p.val) :
    conduct.Coordinator.faithful c x p ⦃ b => b = true ↔ d.Faithful O H E Ends y ⦄ := by
  unfold conduct.Coordinator.faithful conduct.Coordinator.faithful_loop Party.Lead.Faithful
  have big := words_max hW
  have ll := hi.length
  have hp' := hf.members.2 _ hp
  refine spec_bind (place_listed hi.batch hf p) fun i ei => ?_
  step as ⟨n, en⟩
  rw [hy]
  generalize eF : (fun (s : Prop × Party.Member) k => _) = F
  refine index_loop _ (fun k (s : member.Member × Bool) => 1 ≤ k ∧ R false s.1 ((List.range' 1 (k - 1)).foldl F (True, y)).2 ∧
    (s.2 = true ↔ ((List.range' 1 (k - 1)).foldl F (True, y)).1)) _ _ _ _ (by simp at en ⊢; omega) ⟨le_rfl, hx, by simp⟩ ?_ ?_
  · rintro k it it' ⟨m, b⟩ hk e ⟨h1, h2, h4⟩
    have hk : k.val < d.log.length := by simp at en; omega
    rw [show k.val + 1 - 1 = k.val - 1 + 1 by omega, List.range'_concat, List.foldl_concat, show 1 + 1 * (k.val - 1) = k.val by omega]
    generalize List.foldl F _ _ = s at h2 h4
    subst eF
    simp only [conduct.Coordinator.faithful_loop.body, e, bind_tc_ok]
    refine spec_bind (lead_frame_spec hi hf _ k hk p hp (by have := hr k.val p.val; simp; omega)) fun m' hm => spec_bind (hS.step false m _ none _ h2
      fun _ => rfl) ?_
    rw [deref_val, hm]
    rintro ⟨r, m2⟩ ⟨q1, q2⟩
    simp only [alloc.vec.Vec.new, bytes_nil, List.nil_append, Option.map_none, alloc.vec.Vec.from_val, Party.stepOwn_none] at q1 q2
    refine spec_bind (vec_get _ _ (ll ▸ hk)) fun en' he => recorded hi hf hk hp' ei (fun z o e1 e2 => ?_) he
    simp only [e1, Option.mem_def, Option.some.injEq, forall_eq', e2, ← q1]
    obtain _ | rc := o
    · exact (spec_ok _).2 ⟨_, rfl, by omega, q2, by simpa using h4⟩
    obtain bs | er := r
    · dsimp only
      split
      · refine spec_bind (hA.digest _ _) fun dg hd => ?_
        rw [array_eq, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, by omega, q2, ?_⟩
        rw [of_reply_val, deref_val] at hd
        simp [outcome, h4.1 ‹_›, ← hd, Array.eq_iff]
      · exact (spec_ok _).2 ⟨_, rfl, by omega, q2, by simp [← h4, *]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega, q2, by simp [outcome]⟩
  · rintro it it' ⟨m, b⟩ e ⟨-, -, h4⟩
    simp only [conduct.Coordinator.faithful_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show n.val - 1 = d.log.length - 3 by simp at en; omega] at h4⟩
theorem answered_truly_spec (hW : Words64) (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (h3 : 3 ≤ d.log.length) (p : U32)
    (hp : p.val ∈ d.members) (seed : Array U8 32#usize) : conduct.Coordinator.answered_truly c p seed ⦃ b => b = true ↔
      (d.objections ≠ [] → ∀ e ∈ d.log[2]?, ∀ y ∈ e.replies.getD (d.place p.val) none, O.digest 24 (12 :: (d.objections.filter (·.2 = p.val)).flatMap
        fun z => d.batch.fresh O (bytes seed.val) p.val z.1) = y) ⦄ := by
  unfold conduct.Coordinator.answered_truly
  have big := words_max hW
  have lo : c.objections.val.length = d.objections.length := by rw [← nats_length, hi.objections, List.length_map]
  have low : ∀ y ∈ d.objections, y.1 ∈ d.batch.listed ∧ y.1 ≤ 128 ∧ y.2 ≤ 128 := fun y hy =>
    have := hf.objections.2 y hy
    ⟨hf.members.2 _ this.1, (hf.entry (hf.members.2 _ this.1)).2.2, (hf.entry (hf.members.2 _ this.2)).2.2⟩
  have few : d.objections.length ≤ 2 ^ 16 := by
    have := (List.Nodup.subperm (hf.objections.1.imp Nat.ne_of_lt) (l₂ := List.range (2 ^ 16)) fun i hi => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
      have := low y hy
      exact List.mem_range.2 (by unfold codeOf; omega)).length_le
    rwa [List.length_map, List.length_range] at this
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  split
  · rename_i z
    exact (spec_ok _).2 ⟨fun _ n => absurd (List.length_eq_zero_iff.1 (by rw [← lo]; simpa using z)) n, fun _ => rfl⟩
  rename_i z
  have ne : d.objections ≠ [] := fun e => z (by rw [e] at lo; simpa using lo)
  refine spec_bind (lone_byte _) fun y hy => spec_bind (put_answers_spec _ _ _ hi.batch hf.sane p seed _ d.objections (by rw [deref_val]; exact hi.objections)
    (fun y hy => ⟨(low y hy).1, by have := low y hy; omega⟩) (by rw [hy, deref_val]; simp; omega) hA) fun v hv => ?_
  rw [hy, show bytes (Array.make 1#usize [message.ANSWER] : Array U8 1#usize).val = [12] by unfold message.ANSWER; rfl] at hv
  refine spec_bind (vec_get _ 2#usize (by rw [hi.length]; simp; omega)) fun x hx => spec_bind (place_listed hi.batch hf p) fun i ei =>
    recorded hi hf (k := 2#usize) (by simp; omega) (hf.members.2 _ hp) ei (fun z o e1 e2 => ?_) hx
  simp only [show d.log[2]? = some z from e1, Option.mem_def, Option.some.injEq, forall_eq', e2]
  obtain _ | rc := o
  · exact (spec_ok _).2 (by simp)
  refine spec_bind (hA.digest _ _) fun dg hd => ?_
  rw [of_reply_val, deref_val, hv, List.singleton_append] at hd
  rw [array_eq, spec_ok]
  simp [ne, ← hd, Array.eq_iff]
/-- A dealing of party i made again, with its seed. -/
def Again (O : Party.Oracles) (B : Party.Batch) (i : ℕ) (x : deal.Dealing × Array U8 32#usize) (y : Bytes × Party.Dealing) : Prop :=
  bytes x.2.val = y.1 ∧ bytes x.1.header.val = y.2.header ∧ Holds x.1.own.val y.2.own ∧ y.2.own.length = B.len ∧
  x.1.links.val.map (bytes ·.val) = B.listed.map (O.dealtKey y.1 B.sid i)
theorem dealt_again_spec (hW : Words64) (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (ht : Tested' d) (h3 : 3 ≤ d.log.length)
    (ha : Ans d (said a.val)) (k : Usize) (hk : k.val < d.members.length) : conduct.Coordinator.dealt_again c k a ⦃ r =>
      Option.Rel (Again O d.batch (d.members.getD k.val 0)) r (d.dealtAgain O (said a.val) k.val) ⦄ := by
  unfold conduct.Coordinator.dealt_again conduct.Coordinator.dealt_again_loop Party.Lead.dealtAgain
  have hk' : k.val < c.members.val.length := hi.count ▸ hk
  have em : d.members.getD k.val 0 = c.members.val[k.val].val := by rw [← hi.members, nats_at _ hk']
  rw [em]
  dsimp only
  generalize eP : (fun x : ℕ × Bytes => decide (x.1 = c.members.val[k.val].val ∧ x.2.head? = some 6 ∧ x.2.length = 33)) = P
  have hP (x) : P x = true ↔ x.1 = c.members.val[k.val].val ∧ x.2.head? = some 6 ∧ x.2.length = 33 := by subst eP; simp
  refine spec_bind (index_loop _ (fun j (o : Option (Array U8 32#usize)) => o.map (bytes ·.val) = (((said a.val).take j).find? P).map (·.2.tail))
    (fun s : Coordinator × Option (Array U8 32#usize) => s.1 = c ∧ s.2.map (bytes ·.val) = ((said a.val).find? P).map (·.2.tail)) _ _ _
    (by simp) rfl ?_ ?_) ?_
  · intro j it it' o hj e h
    have hj : j.val < a.val.length := by simpa using hj
    have ne := (ha.2 _ (said_mem a.val hj)).1
    simp only [conduct.Coordinator.dealt_again_loop.body, e, bind_tc_ok]
    have tk := said_take _ hj
    rw [tk, List.find?_append]
    have skip (n : ¬ P (a.val[j.val].1.val, bytes a.val[j.val].2.val) = true) : (ok (cont (it', o)) : Result (ControlFlow _ (Coordinator × Option (Array U8 32#usize)))) ⦃ r =>
        ∃ s', r = cont (it', s') ∧ s'.map (bytes ·.val) = ((((said a.val).take j.val).find? P).or
          ([(a.val[j.val].1.val, bytes a.val[j.val].2.val)].find? P)).map (·.2.tail) ⦄ :=
      (spec_ok _).2 ⟨_, rfl, by rw [List.find?_cons_of_neg n, List.find?_nil, Option.or_none, h]⟩
    obtain ⟨x, ex, hx⟩ := spec_imp_exists (slice_get a j hj)
    rw [← hx] at ne skip tk ⊢
    obtain ⟨i, b⟩ := x
    simp only [ex, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vec_get _ _ hk') fun m hm => ?_
    subst hm
    have l0 : 0 < b.val.length := by rw [← bytes_length]; exact List.length_pos_iff.2 ne
    have hd : (bytes b.val).head? = some (byte b.val[0]) := by rw [List.head?_eq_getElem?, bytes, List.getElem?_map, List.getElem?_eq_getElem l0]; rfl
    split
    swap
    · exact skip fun q => ‹¬ _› (UScalar.eq_of_val_eq ((hP _).1 q).1)
    rename_i e1
    refine spec_bind (vec_get _ 0#usize l0) fun y hy => ?_
    have six : byte message.SEED = 6 := by unfold message.SEED; rfl
    split
    swap
    · exact skip fun q => ‹¬ _› (byte_injective (by rw [hy, six]; exact Option.some.inj (hd.symm.trans ((hP _).1 q).2.1)))
    rename_i e2
    split
    swap
    · exact skip fun q => ‹¬ _› (UScalar.eq_of_val_eq (by simpa using ((hP _).1 q).2.2))
    rename_i e3
    have l33 : b.val.length = 33 := by simpa using congrArg UScalar.val e3
    refine spec_bind (seed_at_spec _ _ (by rw [deref_val]; simp; omega)) fun s hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have yes : P (i.val, bytes b.val) = true := (hP _).2 ⟨congrArg UScalar.val e1, by rw [hd, ← six, ← e2, hy]; rfl, by simpa using l33⟩
    have none : ((said a.val).take j.val).find? P = none := List.find?_eq_none.2 fun z hz q => by
      have nd := (ha.1.nodup.sublist ((List.take_sublist (j.val + 1) _).map _))
      rw [tk, List.map_append, List.nodup_append] at nd
      exact nd.2.2 _ (List.mem_map_of_mem hz) _ (List.mem_singleton.2 rfl) (((hP _).1 q).1.trans ((hP _).1 yes).1.symm)
    rw [none, List.find?_cons_of_pos yes, Option.none_or, Option.map_some, Option.map_some, hs, deref_val, Party.cut,
      List.take_of_length_le (by simp; omega)]
    simp
  · intro it it' o e h
    simp only [conduct.Coordinator.dealt_again_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [said])] at h⟩
  rintro ⟨c', o⟩ ⟨ec, h⟩
  obtain rfl : c = c' := ec.symm
  generalize (said a.val).find? P = z at h
  obtain _ | seed := o <;> obtain _ | z := z
  · exact try_none rfl ((spec_ok _).2 .none)
  · cases h
  · cases h
  have h : bytes seed.val = z.2.tail := Option.some.inj h
  refine try_some (spec_bind (vec_get _ _ hk') fun p hp => ?_)
  subst hp
  have mem := hi.member hk'
  have lst := hf.members.2 _ mem
  have ls : k.val < c.seals.val.length := by have := ht.2.2.1; rw [← hi.seals, strings, List.length_map] at this; omega
  have lh : k.val < c.headers.val.length := by have := ht.2.1; rw [← hi.headers, strings, List.length_map] at this; omega
  have es : d.seals.getD k.val [] = bytes c.seals.val[k.val].val := by rw [← hi.seals, strings, List.getD_eq_getElem _ _ (by simpa using ls), List.getElem_map]
  have eh : d.headers.getD k.val [] = bytes c.headers.val[k.val].val := by
    rw [← hi.headers, strings, List.getD_eq_getElem _ _ (by simpa using lh), List.getElem_map]
  have l16 : c.seals.val[k.val].val.length = d.batch.listed.length * 1600 := by
    rw [← bytes_length]; exact ht.2.2.2 _ (by rw [← hi.seals]; exact List.mem_map_of_mem (List.getElem_mem ls))
  refine spec_bind (vec_get _ _ ls) fun v hv => spec_bind (seals_again_spec _ _ hi.batch hf.sane _ (by have := hf.entry lst; omega) seed _
    (by rw [deref_val, hv, l16]) hA) fun s hs => ?_
  refine spec_bind (deal_spec _ _ hi.batch hf.sane _ lst seed _ _ ((congrArg bytes (deref_val s)).trans hs)
      ⟨List.length_mapIdx, fun x hx => ?_⟩ hW hA) fun dl hdl => spec_bind (vec_get _ _ lh) fun w hw => ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj : j < d.batch.listed.length := by simpa using hj
    rw [List.getElem_mapIdx]
    split
    · have hl : j < c.shape.listed.val.length := by rw [← nats_length, hi.batch.listed]; exact hj
      have el : c.shape.listed.val[j].val = d.batch.listed[j] := by simp [← hi.batch.listed, nats]
      obtain ⟨o, -, o1, o2⟩ := spec_imp_exists (put_fresh_spec (alloc.vec.Vec.new U8) _ _ hi.batch hf.sane c.members.val[k.val] c.shape.listed.val[j]
        (el ▸ List.getElem_mem hj) seed (by have := @usize_big; simp; omega) hA)
      rw [← el]
      simpa [o2] using (congrArg List.length o1).symm
    · rw [Party.cut, List.length_take, List.length_drop, bytes_length, deref_val, hv, l16]; omega
  obtain ⟨d1, -, d3, d4, -, -, d7⟩ := hdl
  simp only [deref_val, hv, h, ← es] at d1 d3 d4 d7
  rw [vec_eq, bind_tc_ok]
  simp only [Option.bind_eq_bind, Option.bind_some, eh]
  split
  swap
  · rename_i n
    rw [if_neg fun q => n (by rw [decide_eq_true_iff, ← bytes_inj, d1, hw]; exact q.1)]
    exact (spec_ok _).2 .none
  rename_i y
  refine spec_bind (answered_truly_spec hW hA hi hf h3 _ mem seed) fun b hb => ?_
  rw [h] at hb
  split
  · rw [if_pos ⟨by rw [← hw, ← of_decide_eq_true y]; exact d1.symm, hb.1 ‹_›⟩]
    exact (spec_ok _).2 (.some ⟨h, d1, d3, d7, d4⟩)
  · rw [if_neg fun q => ‹¬ _› (hb.2 q.2)]
    exact (spec_ok _).2 .none
theorem Vec_members {c' d'} (h' : Mirrors c' d') (h : Mirrors c d) (e : d'.members = d.members) : c'.members = c.members :=
  alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (h'.members.trans (e.trans h.members.symm)))
/-- The first k members are read: the book is that of d', and if none has failed, their dealings and seeds are kept. -/
def Replayed (O : Party.Oracles) (c : Coordinator) (d : Party.Lead) (l : List (Option (Bytes × Party.Dealing))) (d' : Party.Lead) (k : ℕ)
    (s : Coordinator × alloc.vec.Vec deal.Dealing × alloc.vec.Vec (Array U8 32#usize)) : Prop :=
  Mirrors s.1 d' ∧ Firm O d' ∧ (∃ b, d' = { d with book := b }) ∧ s.1.members = c.members ∧ s.2.2.val.length = s.2.1.val.length ∧
  s.2.1.val.length ≤ k ∧ (s.2.1.val.length = k → none ∉ l.take k ∧ ∀ (j : ℕ) x, (s.2.1.val.zip s.2.2.val)[j]? = some x →
    ∃ y, l[j]? = some (some y) ∧ Again O d.batch (d.members.getD j 0) x y) ∧ (none ∉ l.take k → s.2.1.val.length = k)
theorem marks_get (l : List ℕ) (b : List Bool) (i : ℕ) : (l.foldl (fun b i => b.set (i - 1) true) b)[i]? =
    if ∃ j ∈ l, j - 1 = i then b[i]?.map fun _ => true else b[i]? := by
  induction l generalizing b with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, ih, List.getElem?_set]
    by_cases e : j - 1 = i <;> by_cases q : ∃ j ∈ l, j - 1 = i <;> by_cases r : i < b.length <;> simp [e, q, r]
theorem name_congr {L L' : List ℕ} (h : ∀ i, i ∈ L ↔ i ∈ L') : d.name L = d.name L' := by
  unfold Party.Lead.name
  rw [show L.foldl (fun b i => b.set (i - 1) true) d.book.lied = L'.foldl (fun b i => b.set (i - 1) true) d.book.lied from
    List.ext_getElem? fun i => by simp only [marks_get, h]]
theorem links_loop (ds : alloc.vec.Vec deal.Dealing) (n : Usize) (hn : n.val = ds.val.length) :
    conduct.Coordinator.replay_loop1 ⟨0#usize, n⟩ ds (alloc.vec.Vec.new _) ⦃ ls => ls.val = ds.val.map (·.links) ⦄ := by
  unfold conduct.Coordinator.replay_loop1
  refine index_loop _ (fun j (r : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize))) => r.val = (ds.val.take j).map (·.links)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e h
    have := ds.property
    simp only [conduct.Coordinator.replay_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_get _ _ (hn ▸ hj)) fun x hx => ?_
    rw [vec_clone' _ (fun x => array_clone x), bind_tc_ok]
    have : r.val.length ≤ j.val := by rw [h]; simp
    step as ⟨r', hr⟩
    exact ⟨_, rfl, by rw [hr, h, take_succ_getElem _ (hn ▸ hj), hx, List.map_append]; rfl⟩
  · intro it it' r e h
    simp only [conduct.Coordinator.replay_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn, List.take_length] at h⟩
theorem received_loop (hb : BatchIs c.shape d.batch) (hf : Firm O d) (p : U32) (hp : p.val ∈ d.batch.listed)
    (ls : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize))) (got : List Bytes) (n : Usize) (hn : n.val = got.length) (hl : ls.val.length = got.length)
    (few : got.length ≤ 128) (h : ∀ j (hj : j < ls.val.length), ∃ f : ℕ → Bytes, ls.val[j].val.map (bytes ·.val) = d.batch.listed.map f ∧
      got[j]? = some (f p.val)) :
    conduct.Coordinator.replay_loop2_loop0 ⟨0#usize, n⟩ c ls p (alloc.vec.Vec.new _) ⦃ r => r.1 = c ∧ r.2.val.map (bytes ·.val) = got ⦄ := by
  unfold conduct.Coordinator.replay_loop2_loop0
  have big := @usize_big
  refine index_loop _ (fun j (r : alloc.vec.Vec (Array U8 32#usize)) => r.val.map (bytes ·.val) = got.take j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e hr
    obtain ⟨f, e1, e2⟩ := h j.val (by omega)
    have pl := hf.place hp
    have l1 : ls.val[j.val].val.length = d.batch.listed.length := by simpa using congrArg List.length e1
    have : r.val.length ≤ j.val := by simpa using (congrArg List.length hr).le.trans (List.length_take_le _ _)
    simp only [conduct.Coordinator.replay_loop2_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_get _ _ (by omega)) fun v hv => spec_bind (place_listed hb hf p) fun i hi =>
      spec_bind (vec_get _ _ (by rw [hv]; omega)) fun x hx => ?_
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    have := congrArg (·[i.val]?) e1
    simp only [List.getElem?_map, ← hv, List.getElem?_eq_getElem (show i.val < v.val.length by rw [hv]; omega), ← hx, Option.map_some] at this
    rw [hi, Party.Lead.place, List.getElem?_idxOf hp] at this
    rw [hr', List.map_append, hr, List.take_add_one, e2, List.map_singleton, Option.some.inj this]; rfl
  · intro it it' r e h
    simp only [conduct.Coordinator.replay_loop2_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [hn, List.take_length] at h⟩
theorem replay_done (hW : Words64) (hA : Answers O) {R} (hS : Simulates O R) (h : Takes O c d a) (hs : c.stage = .Seeds) :
    conduct.Coordinator.replay c a ⦃ e c' => Done O (d.replay O H E Ends (said a.val)) e c' ⦄ := by
  have hi := h.is; have hf := h.starts.toFirm
  have ht := h.starts.tested (by rw [← hi.mode, hs]; nofun)
  have h3 := h.starts.locked (by simp [Past, hs])
  have big := @usize_big
  have few := hf.small
  have lm := hi.count
  unfold conduct.Coordinator.replay conduct.Coordinator.replay_loop0 Party.Lead.replay
  rw [clone32, bind_tc_ok]
  dsimp only
  generalize el : (List.range d.members.length).map (d.dealtAgain O (said a.val)) = l
  have ll : l.length = d.members.length := by simp [← el]
  have lk {k : ℕ} (hk : k < d.members.length) : l[k]'(ll ▸ hk) = d.dealtAgain O (said a.val) k := by simp [← el]
  generalize eF : (fun (x : Party.Lead) (y : ℕ × Option (Bytes × Party.Dealing)) => if y.2.isSome = true then x else x.missed (said a.val) y.1) = F
  refine spec_bind (index_loop _ (fun k (s : Coordinator × alloc.vec.Vec deal.Dealing × alloc.vec.Vec (Array U8 32#usize)) =>
    Replayed O c d l (((d.members.zip l).take k).foldl F d) k s) (Replayed O c d l ((d.members.zip l).foldl F d) d.members.length) _ _ _
    (by simp) ⟨hi, hf, ⟨_, rfl⟩, rfl, rfl, le_rfl, fun _ => ⟨by simp, nofun⟩, fun _ => rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨c1, ds, ss⟩ hk e ⟨i1, f1, ⟨b, eb⟩, em, l1, l2, hall, hno⟩
    have hk : k.val < d.members.length := by simpa [lm] using hk
    have hz : k.val < (d.members.zip l).length := by simp [ll, hk]
    dsimp only at i1 em l1 l2 hall hno
    rw [take_succ_getElem _ hz, List.foldl_concat, List.getElem_zip, lk hk]
    generalize List.foldl F d _ = d1 at i1 f1 eb
    subst eb eF
    simp only [conduct.Coordinator.replay_loop0.body, e, bind_tc_ok]
    refine spec_bind (dealt_again_spec hW hA i1 f1 ht h3 h.starts.ans k hk) fun r hr => ?_
    replace hr : Option.Rel (Again O d.batch (d.members.getD k.val 0)) r (d.dealtAgain O (said a.val) k.val) := hr
    rw [← lk hk] at hr ⊢
    generalize ez : l[k.val] = z at hr
    obtain ⟨hr⟩ | _ := hr
    · rename_i x y
      obtain ⟨dl, sd⟩ := x
      step as ⟨ds', e1⟩; step as ⟨ss', e2⟩
      refine ⟨_, rfl, i1, f1, ⟨_, rfl⟩, em, by simp [e1, e2, l1], by simp [e1]; omega, fun q => ?_,
        fun q => by rw [take_succ_getElem _ (ll ▸ hk), List.mem_append, not_or] at q; simp [e1, hno q.1]⟩
      have q : ds.val.length = k.val := by simpa [e1] using q
      obtain ⟨n1, n2⟩ := hall q
      refine ⟨by rw [take_succ_getElem _ (ll ▸ hk), ez]; simpa using n1, ?_⟩
      dsimp only
      rw [e1, e2, List.zip_append l1.symm]
      exact pushed n2 ⟨y, by rw [List.length_zip, l1, min_self, q, List.getElem?_eq_getElem (ll ▸ hk), ez], by rwa [List.length_zip, l1, min_self, q]⟩
    · refine spec_bind (vec_get _ _ (lm ▸ hk)) fun p hp => ?_
      have ep : p.val = d.members[k.val] := by simp [hp, ← hi.members, nats]
      have lst : p.val ∈ d.batch.listed := hf.members.2 _ (ep ▸ List.getElem_mem hk)
      refine spec_bind (missed_spec i1 f1 p lst a) fun c2 ⟨i2, _⟩ => (spec_ok _).2 ⟨_, rfl, ep ▸ i2, f1.missed _ _, ?_,
        Vec_members i2 hi (by unfold Party.Lead.missed; split_ifs <;> rfl), l1, by dsimp only; omega, fun q => by dsimp only at q; omega,
        fun q => by rw [take_succ_getElem _ (ll ▸ hk), ez] at q; simp at q⟩
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, Party.Lead.missed]
      split_ifs <;> exact ⟨_, rfl⟩
  · rintro it it' ⟨c1, ds, ss⟩ e hr
    simp only [conduct.Coordinator.replay_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show (alloc.vec.Vec.len c.members).val = d.members.length by simp [lm], List.take_of_length_le (by simp [ll])] at hr
  rintro ⟨c1, ds, ss⟩ ⟨i1, f1, ⟨b, eb⟩, em, l1, l2, hall, hno⟩
  generalize List.foldl F d _ = d1 at i1 f1 eb
  subst eb
  dsimp only at i1 em l1 l2 hall hno ⊢
  simp only [Std.uncurry_apply_pair]
  by_cases y : alloc.vec.Vec.len ds = alloc.vec.Vec.len c.members
  swap
  · rw [if_neg y, if_pos (by_contra fun q => y (UScalar.eq_of_val_eq (by simpa [lm] using hno fun m => q (List.mem_of_mem_take m))))]
    exact fail_done i1 f1
  rw [if_pos y]
  have ld : ds.val.length = d.members.length := by simpa [lm] using congrArg UScalar.val y
  obtain ⟨n1, hall⟩ := hall ld
  rw [List.take_of_length_le ll.le] at n1
  rw [if_neg n1]
  have at' (j : ℕ) (hj : j < d.members.length) := hall j (ds.val[j], ss.val[j]) (List.getElem?_zip_eq_some.2
    ⟨List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩)
  refine spec_bind (links_loop ds _ (by simp [lm, ld])) fun ls hls => ?_
  generalize eB : (fun x : ℕ × Option (Bytes × Party.Dealing) => decide (∃ y ∈ x.2, ¬ d.Faithful O H E Ends
    (Party.replayed d.task x.1 d.batch y.1 y.2 ((d.members.zip l).map fun z => z.2.elim [] fun y => O.dealtKey y.1 d.batch.sid z.1 x.1)))) = bad
  have hB (x) : bad x = true ↔ ∃ y ∈ x.2, ¬ d.Faithful O H E Ends (Party.replayed d.task x.1 d.batch y.1 y.2 ((d.members.zip l).map fun z =>
      z.2.elim [] fun y => O.dealtKey y.1 d.batch.sid z.1 x.1)) := by subst eB; simp
  refine spec_bind (Pₘ := fun c2 => Mirrors c2 (Party.Lead.name { d with book := b } (((d.members.zip l).filter bad).map (·.1)))) ?_
    fun c2 i2 => fail_done i2 (f1.name _)
  unfold conduct.Coordinator.replay_loop2
  refine loop.spec_decr_nat (fun s : alloc.vec.Vec deal.Dealing × Coordinator => s.1.val.length) (fun s => ∃ n L, n ≤ d.members.length ∧
    s.1.val = ds.val.take n ∧ Mirrors s.2 (Party.Lead.name { d with book := b } L) ∧
    ∀ i, i ∈ L ↔ i ∈ (((d.members.zip l).drop n).filter bad).map (·.1)) _ _ _ ?_
    ⟨_, [], le_rfl, by rw [List.take_of_length_le ld.le], i1, by simp [List.drop_of_length_le, ll]⟩
  rintro ⟨v, c2⟩ ⟨n, L, hn, ev, i2, hL⟩
  dsimp only at ev i2
  simp only [conduct.Coordinator.replay_loop2.body]
  refine spec_bind (alloc.vec.Vec.pop_spec _ _) ?_
  rintro ⟨o, v'⟩ ⟨eo, ev'⟩
  dsimp only at eo ev'
  obtain _ | n := n
  · obtain rfl : o = none := by simp [eo, ev]
    exact (spec_ok _).2 (name_congr hL ▸ i2)
  have hn : n < d.members.length := hn
  rw [ev, take_succ_getElem _ (ld ▸ hn)] at eo ev'
  rw [List.getLast?_concat] at eo
  rw [List.dropLast_concat] at ev'
  subst eo
  have lv : (alloc.vec.Vec.len v').val = n := by simp [ev']; omega
  obtain ⟨y, ey, hy⟩ := at' n hn
  have f2 := f1.name L
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (vec_get _ _ (by omega)) fun p hp => ?_
  have ep : p.val = d.members[n] := by simp [hp, ← hi.members, nats, lv]
  have mem : p.val ∈ d.members := ep ▸ List.getElem_mem hn
  have lst := hf.members.2 _ mem
  refine spec_bind (received_loop i2.batch f2 p lst ls ((d.members.zip l).map fun z => z.2.elim [] fun y => O.dealtKey y.1 d.batch.sid z.1 p.val) _
    (by simp [lm, ll]) (by simp [hls, ld, ll]) (by simp [ll]; omega) fun j hj => ?_) ?_
  · have hj : j < d.members.length := by simpa [hls, ld] using hj
    obtain ⟨z, ez, hz⟩ := at' j hj
    refine ⟨O.dealtKey z.1 d.batch.sid d.members[j], ?_, ?_⟩
    · simp only [hls, List.getElem_map]
      rw [← List.getD_eq_getElem _ 0 hj]; exact hz.2.2.2.2
    · rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (d.members[j], some z))).2 ⟨List.getElem?_eq_getElem hj, ez⟩]; rfl
  rintro ⟨c3, got⟩ ⟨e3, hg⟩
  obtain rfl : c2 = c3 := e3.symm
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (vec_get _ _ (by omega)) fun sd hsd => ?_
  rw [task_clone, shape_clone, bind_tc_ok, bind_tc_ok]
  obtain ⟨y1, y2, y3, y4, y5⟩ := hy
  simp only [← lv, ← hsd] at y1
  rw [List.getD_eq_getElem _ _ hn, ← ep, ← y1] at y5
  refine spec_bind (hS.replay _ _ p _ _ sd _ y.2 got i2.task hf.valid i2.batch hf.made lst y2 y3 y4
    (by rw [← List.length_map (bytes ·.val), hg]; simp [ll]; omega) y5) fun x hx => spec_bind (faithful_spec hW hA hS i2 f2 h.room.frame h3 hx p mem rfl)
      fun ok hok => ?_
  have hz : n < (d.members.zip l).length := by simp [ll, hn]
  have ez : (d.members.zip l)[n] = (p.val, some y) := by
    rw [List.getElem_zip, ← ep, Option.some.inj ((List.getElem?_eq_getElem (ll ▸ hn)).symm.trans ey)]
  have iff : bad (p.val, some y) = true ↔ ¬ ok = true := by
    rw [hB, hok, hg, y1]; simp; rfl
  have lv' : v'.val.length < v.val.length := by rw [ev', ev]; simp; omega
  split
  · refine (spec_ok _).2 ⟨⟨n, L, hn.le, ev', i2, fun i => ?_⟩, lv'⟩
    rw [List.drop_eq_getElem_cons hz, ez, List.filter_cons_of_neg (fun q => iff.1 q ‹_›)]
    exact hL i
  · refine spec_bind (name_spec i2 f2 p lst) fun c3 ⟨i3, _⟩ => (spec_ok _).2 ⟨⟨n, L ++ [p.val], hn.le, ev', name_append _ _ _ ▸ i3, fun i => ?_⟩, lv'⟩
    rw [List.drop_eq_getElem_cons hz, ez, List.filter_cons_of_pos (iff.2 ‹_›), List.map_cons, List.mem_cons, List.mem_append, List.mem_singleton, hL,
      or_comm]
end Refine.Gyre
