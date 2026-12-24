import Refine.Yedoma.Proof.Party.Small
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]

/-- The search among gates or among attempts. -/
noncomputable def finder (P : Pool) (gate : Bool) (s : Common.Bytes) : Option ℕ :=
  if gate then firstWith (·.name.Fits s) P.gates else firstWith (·.name.Fits s) P.attempts

theorem named_spec (B : Below) (x : party.Party) (short : Slice U8) (gate : Bool) (l : Slice Usize) (h : 10 ≤ short.val.length) :
    party.Party.named x short gate l ⦃ r => Matches (·.val = ·) r (do
      let k ← orElse .Used (finder (.of x.pool) gate (bytes short.val))
      unless' (k ∉ nats l.val) .Malformed
      pure k) ⦄ := by
  unfold party.Party.named
  have reads := ((B.reads B.words).2.2.2 x.pool).2.1 short h
  apply spec_bind (Pₘ := fun o => Place o (finder (.of x.pool) gate (bytes short.val)))
  · cases gate
    · exact reads.2.1
    · exact reads.2.2
  · intro o ho
    rw [← ho]
    cases o with
    | none => exact (spec_ok _).2 rfl
    | some k =>
      refine spec_bind (holds_spec l k) fun b hb => ?_
      simp only [Option.map_some, orElse, unless', rule.TWICE, rule.Limits.holds, Bind.bind, Except.bind, ← hb]
      cases b
      · exact (spec_ok _).2 (by simp [Matches, pure, Except.pure])
      · refine spec_bind (rule_ok _ (by decide)) fun _ _ => ?_
        simp [Matches]

omit X in
theorem lookUp_succ (find b a k) : lookUp find b a (k + 1) = (lookUp find b a k >>= fun l => do
    let j ← orElse .Used (find ((b.drop (a + 10 * k)).take 10))
    unless' (j ∉ l) .Malformed
    pure (l ++ [j])) := by
  simp only [lookUp, List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]

theorem all_named_spec (B : Below) (x : party.Party) (b : Slice U8) (a count : Usize) (gate : Bool)
    (h : a.val + 10 * count.val ≤ b.val.length) :
    party.Party.all_named x b a count gate ⦃ r => Matches (nats ·.val = ·) r
      (lookUp (finder (.of x.pool) gate) (bytes b.val) a.val count.val) ⦄ := by
  unfold party.Party.all_named party.Party.all_named_loop
  have big := b.property
  apply spec_bind (Pₘ := fun y : alloc.vec.Vec Usize × Option Abort =>
    y.2.elim (.ok (nats y.1.val)) .error = lookUp (finder (.of x.pool) gate) (bytes b.val) a.val count.val)
  · refine index_loop _ (fun k y => y.1.val.length ≤ k ∧
      y.2.elim (.ok (nats y.1.val)) .error = lookUp (finder (.of x.pool) gate) (bytes b.val) a.val k) _ _ _ _ (by simp)
      ⟨by simp, by simp [lookUp, nats, pure, Except.pure]⟩ ?_ ?_
    · rintro i it it' ⟨out, fault⟩ hi e ⟨hl, hs⟩
      dsimp only at hl hs
      simp only [party.Party.all_named_loop.body, e, bind_tc_ok]
      rw [lookUp_succ, ← hs]
      cases fault with
      | some why => exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, rfl⟩
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        step as ⟨i1, h1⟩
        step as ⟨i2, h2⟩
        step as ⟨i3, h3⟩
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        step as ⟨s, hs1, hs2⟩
        have es : bytes s.val = ((bytes b.val).drop (a.val + 10 * i.val)).take 10 := by
          rw [hs1, List.slice, bytes_take, bytes_drop, h2, h1]; congr 1; omega
        refine spec_bind (named_spec B x s gate _ (by scalar_tac)) fun r hr => ?_
        rw [es, deref_val] at hr
        simp only [Option.elim_none, Bind.bind, Except.bind] at hr ⊢
        generalize orElse Abort.Used (finder (Pool.of x.pool) gate (((bytes b.val).drop (a.val + 10 * i.val)).take 10)) = o at hr ⊢
        cases o with
        | error w =>
          cases r with
          | Ok k => exact hr.elim
          | Err why => exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, congrArg _ hr⟩
        | ok j =>
          dsimp only at hr ⊢
          generalize unless' (j ∉ nats out.val) Abort.Malformed = o at hr ⊢
          cases o with
          | error w =>
            cases r with
            | Ok k => exact hr.elim
            | Err why => exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, congrArg _ hr⟩
          | ok _ =>
            cases r with
            | Err why => exact hr.elim
            | Ok k =>
              have hk : k.val = j := hr
              have room : out.val.length < Usize.max := by have := i3.hBounds; scalar_tac
              refine spec_bind (alloc.vec.Vec.push_spec out k room) fun out1 ho => (spec_ok _).2 ?_
              exact ⟨_, rfl, by simp [ho]; omega, by simp [ho, nats, hk, pure, Except.pure]⟩
    · rintro it it' ⟨out, fault⟩ e ⟨-, hs⟩
      simp only [party.Party.all_named_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro ⟨out, fault⟩ hy
    rw [← hy]
    cases fault <;> exact (spec_ok _).2 rfl

omit X in
theorem firstWith_lt {α : Type} {p : α → Prop} {l : List α} {i} (h : firstWith p l = some i) : i < l.length := by
  have := List.mem_of_mem_head? (Option.mem_def.2 h)
  exact List.mem_range.1 (List.mem_of_mem_filter this)

omit X in
theorem lookUp_ok {find b a} : ∀ {k l}, lookUp find b a k = .ok l → l.length = k ∧ l.Nodup ∧ ∀ i ∈ l, ∃ s, find s = some i
  | 0, l, h => by cases h; simp
  | k + 1, l, h => by
    rw [lookUp_succ] at h
    cases e : lookUp find b a k with
    | error w => rw [e] at h; cases h
    | ok m =>
      obtain ⟨h1, h2, h3⟩ := lookUp_ok e
      rw [e] at h
      cases f : find ((b.drop (a + 10 * k)).take 10) with
      | none => simp [f, orElse, Bind.bind, Except.bind] at h
      | some j =>
        by_cases c : j ∈ m
        · simp [f, c, orElse, unless', Bind.bind, Except.bind] at h
        · simp only [f, c, orElse, unless', Bind.bind, Except.bind, not_false_eq_true, if_true, pure, Except.pure, Except.ok.injEq] at h
          subst h
          refine ⟨by simp [h1], List.Nodup.concat c h2 |> (List.concat_eq_append ▸ ·), fun i hi => ?_⟩
          rcases List.mem_append.1 hi with hi | hi
          · exact h3 i hi
          · exact ⟨_, (List.mem_singleton.1 hi).symm ▸ f⟩

theorem note_attempts_spec (x : party.Party) (places : Slice Usize) (names : alloc.vec.Vec items.Name) (origins : alloc.vec.Vec items.Origin)
    (h : ∀ i ∈ places.val, i.val < x.pool.attempts.val.length) (hn : names.val.length + places.val.length ≤ Usize.max)
    (ho : origins.val.length + places.val.length ≤ Usize.max) :
    party.Party.note_attempts x places names origins ⦃ n o =>
      let found := (nats places.val).filterMap ((Pool.of x.pool).attempts[·]?)
      n.val.map Name.of = names.val.map .of ++ found.map (·.name) ∧ o.val.map Origin.of = origins.val.map .of ++ found.map (·.low.origin) ∧
        o.val.length = origins.val.length + places.val.length ⦄ := by
  unfold party.Party.note_attempts party.Party.note_attempts_loop
  refine index_loop _ (fun k y => let found := (nats (places.val.take k)).filterMap ((Pool.of x.pool).attempts[·]?)
    y.1.val.map Name.of = names.val.map .of ++ found.map (·.name) ∧ y.2.val.map Origin.of = origins.val.map .of ++ found.map (·.low.origin) ∧
      y.2.val.length = origins.val.length + k ∧ y.1.val.length = names.val.length + k) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨n, o⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < places.val.length := by simpa using hi
    dsimp only at h1 h2 h3 h4
    simp only [party.Party.note_attempts_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have lt : j.val < x.pool.attempts.val.length := h j (hj ▸ List.getElem_mem hi)
    step as ⟨a, ha⟩
    step as ⟨n1, hn1⟩
    step as ⟨j', hj'⟩
    obtain rfl : j' = j := hj'.trans hj.symm
    step as ⟨a', ha'⟩
    step as ⟨o1, ho1⟩
    have at' : (Pool.of x.pool).attempts[j'.val]? = some (.of a) := by simp [Pool.of, ha, lt]
    refine ⟨_, rfl, ?_⟩
    simp only [List.take_add_one, List.getElem?_eq_getElem hi, ← hj, nats, List.map_append, List.filterMap_append, hn1, ho1] at h1 h2 ⊢
    simp [h1, h2, h3, h4, at', Pool.Attempt.of, Low.of, ha', ← ha]; omega
  · rintro it it' ⟨n, o⟩ e ⟨h1, h2, h3, -⟩
    simp only [party.Party.note_attempts_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa using And.intro h1 (And.intro h2 h3)

theorem note_gates_spec (x : party.Party) (places : Slice Usize) (names : alloc.vec.Vec items.Name) (origins : alloc.vec.Vec items.Origin)
    (h : ∀ i ∈ places.val, i.val < x.pool.gates.val.length) (hn : names.val.length + places.val.length ≤ Usize.max)
    (ho : origins.val.length + places.val.length ≤ Usize.max) :
    party.Party.note_gates x places names origins ⦃ n o =>
      let found := (nats places.val).filterMap ((Pool.of x.pool).gates[·]?)
      n.val.map Name.of = names.val.map .of ++ found.map (·.name) ∧
        o.val.map Origin.of = origins.val.map .of ++ found.map (·.item.origin) ⦄ := by
  unfold party.Party.note_gates party.Party.note_gates_loop
  refine index_loop _ (fun k y => let found := (nats (places.val.take k)).filterMap ((Pool.of x.pool).gates[·]?)
    y.1.val.map Name.of = names.val.map .of ++ found.map (·.name) ∧ y.2.val.map Origin.of = origins.val.map .of ++ found.map (·.item.origin) ∧
      y.2.val.length = origins.val.length + k ∧ y.1.val.length = names.val.length + k) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨n, o⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < places.val.length := by simpa using hi
    dsimp only at h1 h2 h3 h4
    simp only [party.Party.note_gates_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have lt : j.val < x.pool.gates.val.length := h j (hj ▸ List.getElem_mem hi)
    step as ⟨a, ha⟩
    step as ⟨n1, hn1⟩
    step as ⟨j', hj'⟩
    obtain rfl : j' = j := hj'.trans hj.symm
    step as ⟨a', ha'⟩
    step as ⟨o1, ho1⟩
    have at' : (Pool.of x.pool).gates[j'.val]? = some (.of .of a) := by simp [Pool.of, ha, lt]
    refine ⟨_, rfl, ?_⟩
    simp only [List.take_add_one, List.getElem?_eq_getElem hi, ← hj, nats, List.map_append, List.filterMap_append, hn1, ho1] at h1 h2 ⊢
    simp [h1, h2, h3, h4, at', Pool.Held.of, Gate.of, ha', ← ha]; omega
  · rintro it it' ⟨n, o⟩ e ⟨h1, h2, -⟩
    simp only [party.Party.note_gates_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa using And.intro h1 h2

omit X in
/-- What the head of a Start gives. -/
theorem head_ok {b h} (e : Head.decode b = .ok h) : 0 < h.gates ∧ h.gates ≤ h.attempts ∧ h.attempts ≤ 16 ∧
    b.length = 140 + 10 * (h.attempts + h.gates) ∧ h.request.attempts = [] ∧ h.request.gates = [] := by
  unfold Head.decode at e
  dsimp only at e
  split at e
  · rename_i c
    cases e
    exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.2, rfl, rfl⟩
  · cases e

omit X in
/-- A call whose refusal the caller passes on. -/
theorem pass_on {α β γ δ : Type} {rel : α → β → Prop} {rel' : γ → δ → Prop} {r : core.result.Result α Abort} {o : Except Abort β}
    (h : Matches rel r o) {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (core.result.Result γ Abort)}
    {g : β → Except Abort δ}
    (no : ∀ e, f (.Break (.Err e)) = ok (.Err e))
    (yes : ∀ a b, r = .Ok a → o = .ok b → rel a b → f (.Continue a) ⦃ z => Matches rel' z (g b) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ z => Matches rel' z (o >>= g) ⦄ := by
  cases r <;> cases o <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  · exact h.elim
  · exact yes _ _ rfl rfl h
  · rw [no]; exact (spec_ok _).2 h
  · exact h.elim
omit X in
theorem matches_orOrder (p : Prop) : Matches (fun _ _ => p) (orOrder p) (unless' p .Order) := by
  unfold orOrder unless'; split <;> simp [Matches, *]

/-- The places lie in their lists, and the counts are those of the head. -/
theorem request_spec (B : Below) (x : party.Party) (b : Slice U8) (me : x.share.me.val < 32) :
    party.Party.request x b ⦃ o => Matches (fun a y => Request.of a.1 = y.1 ∧ nats a.2.1.val = y.2.1 ∧ nats a.2.2.val = y.2.2) o
      (readStart (.of x.share.group.profile) x.share.me.val (.of x.pool) (x.approved.map fun y => (y.1, .of y.2)) (bytes b.val)) ⦄ := by
  unfold party.Party.request readStart
  have no {γ : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual γ
      (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  have big := usize_big
  refine spec_bind ((B.requests B.words).1 b) fun r hr => pass_on hr no ?_
  rintro ⟨q, kept, count, gates⟩ _ - e rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := head_ok e
  simp only [Head.of, Request.of, List.map_eq_nil_iff, bytes_length] at h1 h2 h3 h4 h5 h6
  refine spec_bind (sets_spec B x (.of q) me) fun r hr => pass_on (hr ▸ matches_orOrder _) no fun _ _ _ _ _ => ?_
  refine spec_bind (kept_spec x q kept) fun r hr => pass_on hr no ?_
  rintro old _ - - rfl
  have hd : party.HEAD.val = 140 := by simp [party.HEAD]
  refine spec_bind (all_named_spec B x b _ count false (by omega)) fun r hr => pass_on (hd ▸ hr) no ?_
  rintro places _ - e1 rfl
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (all_named_spec B x b i1 gates true (by omega)) fun r hr => pass_on (by rw [hi1, hi, hd] at hr; exact hr) no ?_
  rintro locks _ - e2 rfl
  obtain ⟨l1, -, f1⟩ := lookUp_ok e1
  obtain ⟨l2, -, f2⟩ := lookUp_ok e2
  simp only [nats, List.length_map, Head.of] at l1 l2
  refine spec_bind (note_attempts_spec x _ _ _ (fun j hj => ?_) (by simp only [h5, deref_val, List.length_nil]; omega)
    (by simp only [deref_val, show (alloc.vec.Vec.new items.Origin).val = [] from rfl, List.length_nil]; omega)) ?_
  · obtain ⟨s, hs⟩ := f1 j.val (List.mem_map_of_mem (by simpa using hj))
    simpa [Pool.of] using firstWith_lt hs
  rintro ⟨v, origins⟩ ⟨n1, o1, c1⟩
  simp only [deref_val, show (alloc.vec.Vec.new items.Origin).val = [] from rfl, List.length_nil] at c1 o1
  refine spec_bind (note_gates_spec x _ _ _ (fun j hj => ?_) (by simp only [h6, deref_val, List.length_nil]; omega)
    (by simp only [deref_val]; omega)) ?_
  · obtain ⟨s, hs⟩ := f2 j.val (List.mem_map_of_mem (by simpa using hj))
    simpa [Pool.of] using firstWith_lt hs
  rintro ⟨v1, origins1⟩ ⟨n2, o2⟩
  refine spec_bind (together_spec _ _) fun good hg => ?_
  simp only [rule.SETS, rule.Limits.holds]
  refine spec_bind (rule_ok _ (by decide)) fun _ _ => ?_
  simp only [deref_val, h5, h6, List.map_nil, List.nil_append] at hg n1 n2 o1 o2
  rw [o2, o1] at hg
  simp only [bind_tc_ok, Head.of, Request.of, unless', ← hg]
  cases good
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 ⟨by simp only [Request.of, n1, n2], rfl, rfl⟩

omit X in
/-- What a Start that passes gives. -/
theorem readStart_ok {p me P approved b r places locks} (h : readStart p me P approved b = .ok (r, places, locks)) :
    r.Sets p me ∧ 0 < locks.length ∧ locks.length ≤ places.length ∧ places.length ≤ 16 ∧ places.Nodup ∧ locks.Nodup ∧
    (∀ i ∈ places, i < P.attempts.length) ∧ (∀ i ∈ locks, i < P.gates.length) ∧
    r.attempts = (places.filterMap (P.attempts[·]?)).map (·.name) ∧ r.gates = (locks.filterMap (P.gates[·]?)).map (·.name) ∧
    Together ((places.filterMap (P.attempts[·]?)).map (·.low.origin) ++ (locks.filterMap (P.gates[·]?)).map (·.item.origin)) r.online ∧
    (∀ g ∈ r.approved, ∃ y ∈ approved, y.1 = g ∧ y.2.Alike r) := by
  have un {p : Prop} {e : Abort} {u} : unless' p e = .ok u ↔ p := by unfold unless'; split <;> simp [*]
  have bd {α β : Type} {o : Except Abort α} {g : α → Except Abort β} {z} : o >>= g = .ok z ↔ ∃ a, o = .ok a ∧ g a = .ok z := by
    cases o <;> simp [Bind.bind, Except.bind]
  simp only [readStart, bd, un] at h
  obtain ⟨hd, e, -, sets, kept, ek, places', e1, locks', e2, -, tg, eq⟩ := h
  cases eq
  obtain ⟨h1, h2, h3, -⟩ := head_ok e
  obtain ⟨l1, n1, f1⟩ := lookUp_ok e1
  obtain ⟨l2, n2, f2⟩ := lookUp_ok e2
  refine ⟨sets, by omega, by omega, by omega, n1, n2, fun i hi => (f1 i hi).elim fun _ => firstWith_lt,
    fun i hi => (f2 i hi).elim fun _ => firstWith_lt, rfl, rfl, tg, ?_⟩
  rintro g (rfl : kept = some g)
  unfold keptApproval at ek
  split at ek
  · cases approved with
    | none => cases ek
    | some y =>
      by_cases c : y.2.Alike hd.request
      · simp only [Option.filter, c, decide_true, if_true, Option.map_some, orElse, Except.ok.injEq, Option.some.injEq] at ek
        exact ⟨y, rfl, ek, c⟩
      · simp [Option.filter, c, orElse] at ek
  · cases ek

end Refine.Yedoma.PartyProof
