import Refine.Yedoma.Proof.Party.Below
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]

omit X in
theorem tagOf_bytes (a : Tag) : tagOf (bytes a.val) = a := by
  have h : (tagOf (bytes a.val)).val = a.val :=
    bytes_injective ((bytes_arr 64#usize (fix 64 (bytes a.val))).trans (ofFn_fix 64 _ (by simp)))
  exact Std.Array.ext _ _ h
omit X in
theorem tag_eq {a : Tag} {b : Common.Bytes} (h : bytes a.val = b) : a = tagOf b := by rw [← h, tagOf_bytes]

omit X in
theorem labels_spec : rule.LABELS ⦃ _ => True ⦄ := by unfold rule.LABELS; step
omit X in
theorem macsRule_spec : rule.MACS ⦃ _ => True ⦄ := by unfold rule.MACS; step
omit X in
theorem passed_on (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
omit X in
theorem ok_bind {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
omit X in
theorem error_bind {α β : Type} (e : Abort) (f : α → Except Abort β) : (Except.error e >>= f) = .error e := rfl
omit X in
/-- A result of the code, read against a value of the specification. -/
theorem matches_cases {α β : Type} {rel : α → β → Prop} {r : core.result.Result α Abort} {y : Except Abort β} (h : Matches rel r y) :
    (∃ e, r = .Err e ∧ y = .error e) ∨ ∃ a b, r = .Ok a ∧ y = .ok b ∧ rel a b := by
  cases r <;> cases y <;> simp_all [Matches]

theorem streams_spec (B : Below) (x : party.Party) (l : Slice sign.Facts) :
    party.Party.streams x l ⦃ r => r.val = l.val.map fun y => (Facts.of y).streams ⦄ := by
  unfold party.Party.streams party.Party.streams_loop
  have hl := l.property
  refine index_loop _ (fun k (v : alloc.vec.Vec (Array U8 64#usize)) => v.val = (l.val.take k).map fun y => (Facts.of y).streams) _
    0#usize (Slice.len l) _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < l.val.length := by simpa using hi
    simp only [party.Party.streams_loop.body, e, bind_tc_ok]
    step with labels_spec as ⟨r⟩
    step with (B.sets B.words).1 as ⟨b, hb⟩
    subst hb
    simp only [if_true]
    step as ⟨f, hf⟩
    step as ⟨index, hx⟩
    step as ⟨f', hf'⟩
    step as ⟨c, hc⟩
    step as ⟨a, ha⟩
    have hlen : v.val.length < Usize.max := by rw [hv]; simp; omega
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv', hv, List.take_add_one, List.map_append, List.getElem?_eq_getElem hi]
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
    refine tag_eq (ha.trans ?_)
    have : le 2 c.val = le 2 index.val := by rw [hc, UScalar.cast_val_eq]; exact SeedEngine.Proof.Naming.le_mod_pow 2 _
    rw [this, hf', hx, hf]
    simp [Facts.of, nats]
  · intro it it' v e hv
    simp only [party.Party.streams_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩

omit X in
theorem drawSalt_eq (k : keys.Keys) (kid fresh : Tag) : seed_engine.name.Salt.draw k kid fresh ⦃ s => s = drawSalt k kid fresh ⦄ :=
  plainSalt_spec k kid fresh

omit X in
theorem readRequest_spec (B : Below) (b : Slice U8) :
    seed_engine.name.Request.decode b ⦃ r => Matches Eq r (readRequest (bytes b.val)) ⦄ := by
  refine spec_mono (SeedEngine.Proof.decodeRequest_spec b) ?_
  rintro (r | e) h
  · have ex : ∃ r, SeedEngine.Formed r ∧ SeedEngine.requestBytes r = bytes b.val := ⟨r, h⟩
    rw [readRequest, dif_pos ex]
    have c := ex.choose_spec
    exact ((SeedEngine.Proof.requests_holds B.words).2.2.2 r _ [] [] h.1 c.1 (by rw [SeedEngine.nameInput, SeedEngine.nameInput, h.2, c.2])).1
  · rw [readRequest, dif_neg h.2]; exact h.1

theorem news_spec (x : party.Party) (places : Slice Usize) (h : ∀ i ∈ places.val, i.val < x.pool.parts.val.length) :
    party.Party.news x places ⦃ r => r.val.map New.of = ((Pool.of x.pool).at (nats places.val)).map (·.new) ⦄ := by
  unfold party.Party.news party.Party.news_loop
  have hl := places.property
  refine index_loop _ (fun k (v : alloc.vec.Vec items.New) => v.val.length = k ∧
    v.val.map New.of = ((Pool.of x.pool).at (nats (places.val.take k))).map (·.new)) _
    0#usize (Slice.len places) _ (by simp) (by simp [alloc.vec.Vec.with_capacity, Pool.at, nats]) ?_ ?_
  · intro i it it' v hi e ⟨hn, hv⟩
    have hi : i.val < places.val.length := by simpa using hi
    simp only [party.Party.news_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have hjl : j.val < x.pool.parts.val.length := h j (hj ▸ List.getElem_mem hi)
    step as ⟨y, hy⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', hn], ?_⟩
    rw [hv', List.map_append, hv, List.take_add_one, List.getElem?_eq_getElem hi, ← hj]
    simp [Pool.at, nats, Pool.of, List.getElem?_eq_getElem hjl, hy, Pool.Held.of, Part.of]
  · intro it it' v e ⟨_, hv⟩
    simp only [party.Party.news_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩

omit X in
theorem decode_ok {p U b o} (h : Order.decode p U b = .ok o) : o.Formed ∧ Order.Sets p U o.online := by
  unfold Order.decode at h
  split at h
  · next ex =>
    split at h
    · next s => cases h; exact ⟨ex.choose_spec.1, s⟩
    · cases h
  · cases h
omit X in
theorem formed_small {o : Order} (h : o.Formed) : o.Small := by
  obtain ⟨a, b, c, -⟩ := h.counts
  simp only [Order.Small, lanes]; omega
omit X in
theorem lastWith_lt {α : Type} {p : α → Prop} {l : List α} {i : ℕ} (h : lastWith p l = some i) : i < l.length := by
  have := List.mem_of_getLast? h
  exact List.mem_range.1 (List.mem_filter.1 this).1
omit X in
theorem admits_lt {P : Pool} {o U places} (h : P.admits o U = .ok places) : ∀ i ∈ places, i < P.parts.length := by
  unfold Pool.admits at h
  split at h
  · cases h
    intro i hi
    obtain ⟨c, -, e⟩ := List.mem_filterMap.1 hi
    exact lastWith_lt e
  · cases h

theorem guarded_spec (B : Below) (x : party.Party) (O U : U32) : party.Party.guarded x O U ⦃ b =>
    (b = true ↔ Guarded (.of x.share.group.profile) x.guards.val (guardsOf O U)) ⦄ := by
  unfold party.Party.guarded
  rw [show (if O = 0#u32 then ok U else ok O : Result U32) = ok (guardsOf O U) by unfold guardsOf; split <;> rfl]
  simp only [profile_sealed, bind_tc_ok, decide_eq_true_eq, Guarded]
  split
  · next s =>
    step with ((B.sets B.words).2.2 (guardsOf O U)).2.1 as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have key : j = x.share.group.profile.n ↔ card (guardsOf O U) = (Profile.of x.share.group.profile).n := by
      rw [UScalar.eq_equiv, hj, ← hi]; simp [Profile.of]
    split
    · next e => exact (spec_ok _).2 ⟨fun _ _ => .inl (key.1 e), fun _ => rfl⟩
    · next e =>
      rw [contains_eq core.cmp.PartialEqU32 fun a b => by simp [core.cmp.impls.PartialEqU32.eq], spec_ok]
      simp only [decide_eq_true_eq, deref_val]
      exact ⟨fun m _ => .inr m, fun g => (g s).resolve_left (mt key.2 e)⟩
  · next s => exact (spec_ok _).2 ⟨fun _ t => absurd t s, fun _ => rfl⟩

theorem full_eq (x : party.Party) : party.Party.full x = ok (decide (¬ (Pool.of x.pool).size < 4096)) := by
  have sat (a b : Usize) : (core.num.Usize.saturating_add a b).val = min (a.val + b.val) Usize.max := by
    have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by simp [Usize.max, Usize.numBits]
    simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalar.max_USize_eq]
    rw [Nat.min_comm]; exact Nat.mod_eq_of_lt (by omega)
  have big := @usize_big
  have held : party.MOST_HELD.val = 4096 := by simp [party.MOST_HELD]
  simp only [party.Party.full, lift, bind_tc_ok, ge_iff_le, UScalar.le_equiv, sat, held, Pool.size, Pool.of, List.length_map, alloc.vec.Vec.len_val,
    alloc.vec.Vec.length, ok.injEq, decide_eq_decide]
  omega

theorem admit_spec (B : Below) (x : party.Party) (b : Slice U8) (salt : name.Salt) (fit : Either x.keys)
    (valid : (Profile.of x.share.group.profile).Valid) (hs : x.salt = some salt) (hw : x.work = none) :
    party.Party.admit x b ⦃ o => Matches (fun a y => a.1 = y.1 ∧ Order.of a.2.1 = y.2.1 ∧ nats a.2.2.val = y.2.2) o
      (admit (.of x.share.group.profile) x.keys x.guards.val salt (.of x.pool) (bytes b.val)) ⦄ := by
  unfold party.Party.admit admit
  simp only [hs, hw, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, full_eq, bind_tc_ok, decide_eq_true_eq]
  split
  · rw [unless', if_neg ‹_›]; exact (spec_ok _).2 rfl
  rw [unless', if_pos (not_not.1 ‹_›), ok_bind]
  step with readRequest_spec B b as ⟨r, hr⟩
  obtain ⟨e, rfl, h1⟩ | ⟨q, _, rfl, h1, rfl⟩ := matches_cases hr <;> rw [h1] <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, ok_bind, error_bind]
  · exact (spec_ok _).2 rfl
  step with (SeedEngine.Proof.admission_holds q x.keys salt fit).2 as ⟨r1, h2⟩
  by_cases c : SeedEngine.Admits q x.keys salt
  swap
  · simp [h2, orOrder, c, unless', passed_on, error_bind, Matches]
  simp only [h2, orOrder, c, if_true, bind_tc_ok, unless', true_and]
  by_cases d : q.outsiders = 0#u32
  swap
  · simp [d, error_bind, Matches]
  simp only [d, bne_self_eq_false, Bool.false_eq_true, if_false, if_true, ok_bind]
  step with (B.orders B.words).1 x.share.group.profile q.preparers q.body.deref as ⟨r2, h3⟩
  rw [deref_val] at h3
  obtain ⟨e, rfl, h3'⟩ | ⟨o, _, rfl, h3', rfl⟩ := matches_cases h3 <;> rw [h3'] <;> simp only [bind_tc_ok, passed_on, ok_bind, error_bind]
  · exact (spec_ok _).2 rfl
  step with guarded_spec B x o.online q.preparers as ⟨g, hg⟩
  by_cases gd : Guarded (.of x.share.group.profile) x.guards.val (guardsOf (Order.of o).online q.preparers)
  swap
  · rw [if_neg (mt hg.1 gd), if_neg gd]; exact (spec_ok _).2 rfl
  rw [if_pos (hg.2 gd), if_pos gd, ok_bind]
  have small := formed_small (decode_ok h3').1
  step with ((B.reads B.words).2.2.2 x.pool).2.2.1 x.limits o q.preparers small as ⟨r3, h4⟩
  obtain ⟨e, rfl, h4'⟩ | ⟨l, _, rfl, h4', rfl⟩ := matches_cases h4 <;> rw [h4'] <;> simp only [bind_tc_ok, passed_on, ok_bind, error_bind]
  · exact (spec_ok _).2 rfl
  step with news_spec x l.deref (fun i hi => by
    simpa [Pool.of] using admits_lt h4' i.val (List.mem_map_of_mem (f := fun (a : Usize) => a.val) (deref_val l ▸ hi))) as ⟨v, hv⟩
  step with (((B.orders B.words).2.2 o) small).2.2.2.2.2.1 x.share.group.profile v.deref valid as ⟨r4, h5⟩
  rw [deref_val, hv, deref_val] at h5
  by_cases f : (Order.of o).Fits (.of x.share.group.profile) (((Pool.of x.pool).at (nats l.val)).map (·.new)) <;>
    simp [h5, orOrder, f, passed_on, ok_bind, error_bind, Matches, Pure.pure, Except.pure]

omit X in
/-- What a request that passes gives. -/
theorem admit_all {p k G salt P b q o places} (h : admit p k G salt P b = .ok (q, o, places)) :
    (readRequest b = .ok q ∧ Order.decode p q.preparers (bytes q.body.val) = .ok o ∧ Guarded p G (guardsOf o.online q.preparers)) ∧
    SeedEngine.Formed q ∧ SeedEngine.Admits q k salt ∧ q.outsiders = 0#u32 ∧ o.Formed ∧ Order.Sets p q.preparers o.online ∧
    P.admits o q.preparers = .ok places ∧ o.Fits p ((P.at places).map (·.new)) := by
  unfold admit at h
  by_cases few : P.size < 4096
  swap
  · rw [unless', if_neg few] at h; cases h
  rw [unless', if_pos few, ok_bind] at h
  cases h1 : readRequest b with
  | error _ => rw [h1] at h; cases h
  | ok q' =>
    rw [h1, ok_bind] at h
    by_cases c : SeedEngine.Admits q' k salt ∧ q'.outsiders = 0#u32
    swap
    · rw [unless', if_neg c] at h; cases h
    rw [unless', if_pos c, ok_bind] at h
    cases h2 : Order.decode p q'.preparers (bytes q'.body.val) with
    | error _ => rw [h2] at h; cases h
    | ok o' =>
      rw [h2, ok_bind] at h
      by_cases g : Guarded p G (guardsOf o'.online q'.preparers)
      swap
      · rw [unless', if_neg g] at h; cases h
      rw [unless', if_pos g, ok_bind] at h
      cases h3 : P.admits o' q'.preparers with
      | error _ => rw [h3] at h; cases h
      | ok l =>
        rw [h3, ok_bind] at h
        by_cases d : o'.Fits p ((P.at l).map (·.new))
        swap
        · rw [unless', if_neg d] at h; cases h
        rw [unless', if_pos d, ok_bind] at h
        cases h
        have f : SeedEngine.Formed q := by
          unfold readRequest at h1
          split at h1
          · next ex => cases h1; exact ex.choose_spec.1
          · cases h1
        exact ⟨⟨rfl, h2, g⟩, f, c.1, c.2, (decode_ok h2).1, (decode_ok h2).2, h3, d⟩
omit X in
theorem admit_few {p k G salt P b y} (h : admit p k G salt P b = .ok y) : P.size < 4096 := by
  by_contra many
  rw [admit, unless', if_neg many] at h
  cases h
omit X in
theorem admit_ok {p k G salt P b q o places} (h : admit p k G salt P b = .ok (q, o, places)) :
    SeedEngine.Formed q ∧ SeedEngine.Admits q k salt ∧ q.outsiders = 0#u32 ∧ o.Formed ∧ Order.Sets p q.preparers o.online ∧
    P.admits o q.preparers = .ok places ∧ o.Fits p ((P.at places).map (·.new)) := (admit_all h).2

end Refine.Yedoma.PartyProof
