import Refine.Nunatak.Proof.Party.Marks
/-! # Finding attempts and nonces, and dropping the nonces of a plan -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

/-- A loop that keeps the last index that passes a test. -/
theorem last_loop (body : Span × Option Usize → Result (ControlFlow (Span × Option Usize) (Option Usize))) (P : ℕ → Bool)
    (b : Usize) (hs : ∀ (i : Usize) it it' o, i.val < b.val → nextOf it = ok (some i, it') →
      body (it, o) ⦃ r => r = .cont (it', if P i.val then some i else o) ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = .done o ⦄) :
    loop body (⟨0#usize, b⟩, none) ⦃ o => o.map (·.val) = ((List.range b.val).filter P).getLast? ⦄ := by
  refine index_loop body (fun i o => o.map (·.val) = ((List.range i).filter P).getLast?) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi en ho
    refine WP.spec_mono (hs i it it' o hi en) fun r e => ⟨_, e, ?_⟩
    rw [List.range_succ, List.filter_append]
    cases h : P i.val <;> simp [h, ho]
  · intro it it' o en ho
    exact WP.spec_mono (hd it it' o en) fun r e => ⟨_, e, ho⟩
theorem last_lt {P : ℕ → Bool} {n t : ℕ} (h : ((List.range n).filter P).getLast? = some t) : t < n ∧ P t = true := by
  simpa using List.mem_of_getLast? h

/-- The last attempt of this name in a batch where party p is E₂, as Wire.findAttempt takes it. -/
def lastOf (n : Note) (p : ℕ) (id : Name) : Option ℕ :=
  ((List.range n.attempts.length).filter fun t => n.id t = id ∧ ∃ r ∈ n.roles t, r.second.val = p).getLast?
theorem sem_findAttempt (h : Host) (N : Notes) (st : MState) (p : Party) (id : Name) : sem h (findAttempt p id) N st =
    pure (((lastOf (N.party p) p id).elim (.error .Order) .ok, N), st) := by
  unfold findAttempt lastOf
  simp only [sem_bind, sem_me, pure_bind]
  split <;> rename_i e <;> rw [e] <;> rfl
theorem lastOf_spec {n : Note} {p : ℕ} {id : Name} {t : ℕ} (h : lastOf n p id = some t) :
    t < n.attempts.length ∧ n.id t = id ∧ ∃ r ∈ n.roles t, r.second.val = p := by
  simpa using last_lt h
theorem find_attempt_note (x : nunatak.party.Party) (id : Std.Array U8 64#usize × U32) (n : Note) (hm : Marked x n)
    (h : Ranges x) : nunatak.party.Party.find_attempt x id ⦃ r => match lastOf n x.number.val (bytes id.1.val, id.2.val) with
      | some t => ∃ u, r = .Ok u ∧ u.val = t
      | none => r = .Err .Order ⦄ := by
  unfold nunatak.party.Party.find_attempt nunatak.party.Party.find_attempt_loop
  have key := last_loop (fun y => nunatak.party.Party.find_attempt_loop.body x.number x.batches x.attempts id y.1 y.2)
    (fun t => decide (n.id t = (bytes id.1.val, id.2.val) ∧ ∃ r ∈ n.roles t, r.second.val = x.number.val))
    x.attempts.len ?_ ?_
  · step with key as ⟨o, ho⟩
    unfold lastOf
    rw [hm.lengths.2.2, show x.attempts.val.length = x.attempts.len.val by simp, ← ho]
    cases o <;> simp [nunatak.party.start_name]
  · intro i it it' o hi en
    have hi : i.val < x.attempts.val.length := by simpa using hi
    simp only [nunatak.party.Party.find_attempt_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    have hb := (h a (ha ▸ List.getElem_mem _)).1
    step as ⟨b, eb⟩
    obtain ⟨e1, e2⟩ := hm.id (t := i.val) (m := a) (b := b) (by simp [ha, hi]) (by simp [eb, hb])
    obtain ⟨s, k⟩ := id
    simp only [Std.lift, bind_tc_ok, equal_eq, Array.val_to_slice, e1, e2, Prod.mk.injEq, bytes_inj, ← UScalar.eq_equiv,
      Option.mem_def, Option.some.injEq, exists_eq_left']
    by_cases c : b.sid.val = s.val
    · have ea : x.attempts.index_usize i = ok a := by
        obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec x.attempts i hi)
        rw [e, hr, ha]
      simp only [c, decide_true, if_true, true_and, Std.uncurry_apply_pair, ea, bind_tc_ok]
      split_ifs <;> simp_all
    · simp [c]
  · intro it it' o en
    simp [nunatak.party.Party.find_attempt_loop.body, en]
theorem roles_of_note (x : nunatak.party.Party) (items : Slice nunatak.party.Item) (n : Note) (hm : Marked x n)
    (h : Ranges x) : nunatak.party.Party.roles_of x items ⦃ r => match (items.val.map itemOf).head?.bind (·.id) with
      | none => r = .Err .Order
      | some id => match lastOf n x.number.val id with
        | none => r = .Err .Order
        | some t => ∃ roles ∈ n.roles t, r = .Ok roles ⦄ := by
  unfold nunatak.party.Party.roles_of core.slice.Slice.first
  rw [List.head?_map]
  rcases items.val.head? with _ | ⟨k, pos, _ | id, body⟩
  · simp
  · simp [itemOf, nunatak.party.start_name]
  simp only [bind_tc_ok, nunatak.party.start_name, res_branch_ok, itemOf, Option.map_some, Option.bind_some]
  step with find_attempt_note x id n hm h as ⟨r, hr⟩
  rcases e : lastOf n x.number.val (bytes id.1.val, id.2.val) with _ | t
  · simp only [e] at hr; subst hr; simp
  simp only [e] at hr
  obtain ⟨u, rfl, rfl⟩ := hr
  have hu : u.val < x.attempts.val.length := hm.lengths.2.2 ▸ (lastOf_spec e).1
  simp only [res_branch_ok, bind_tc_ok]
  step as ⟨a, ha⟩
  have hb := (h a (ha ▸ List.getElem_mem _)).1
  step as ⟨b, eb⟩
  exact ⟨_, (hm.id (t := u.val) (m := a) (b := b) (by simp [ha, hu]) (by simp [eb, hb])).2, rfl⟩

theorem names_eq (plan : nunatak.engine.Plan) (o : nunatak.engine.OldNonce) :
    nunatak.party.names plan o = ok (decide (oldName o ∈ plan.old.val.map oldName)) := by
  have key : nunatak.party.names plan o ⦃ b => b = true ↔ o ∈ plan.old.val ⦄ := by
    unfold nunatak.party.names nunatak.party.names_loop
    refine index_loop (fun y : Span × Bool => nunatak.party.names_loop.body plan.old o y.1 y.2)
      (fun i b => b = true ↔ o ∈ plan.old.val.take i) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' b hi en hb
      have hi : i.val < plan.old.val.length := by simpa using hi
      simp only [nunatak.party.names_loop.body, en, bind_tc_ok, same_nonce_eq]
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hi, ← hy, List.mem_append, List.mem_singleton, ← hb, Bool.or_eq_true, decide_eq_true_iff]
      exact or_congr_right eq_comm
    · intro it it' b en hb
      simp only [nunatak.party.names_loop.body, en, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hb⟩
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists key
  rw [e]; congr 1; rw [Bool.eq_iff_iff, hr]; simp [oldName_inj]
/-- Whether the batch in work names the nonce of attempt t. -/
theorem named_eq {x : nunatak.party.Party} {n : Note} (hm : Marked x n) (hw : working x = n.working) (h : Ranges x) {t : ℕ}
    {a : nunatak.party.AttemptMark} (ha : x.attempts.val[t]? = some a) :
    nunatak.party.Party.named x a.nonce = ok (decide (n.Named t)) := by
  have hn := (h a (List.mem_of_getElem? ha)).2
  obtain ⟨m, e, hr⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec x.nonces a.nonce hn)
  have g : n.nonces[n.attempts[t]!.nonce]? = some (nonceNote m) := by
    rw [hm.attempt ha, hm.nonce?, attemptNote, List.getElem?_eq_getElem hn, hr]; rfl
  unfold nunatak.party.Party.named Note.Named
  rw [← hw, g, working]
  rcases x.preparing with _ | y
  · simp
  · cases y <;> simp [e, names_eq, nonceNote, workOf]

/-- One pass of Wire.picks. -/
def pickStep (n : Note) (s : Session) (picked : List ℕ) (t : ℕ) : List ℕ :=
  if picked.length < s.width ∧ n.attempts[t]!.used = false ∧ n.spent t = false ∧ n.busy t = false ∧ ¬ n.Named t ∧
    n.roles t = some s.roles ∧ ∀ u ∈ picked, n.attempts[u]!.nonce ≠ n.attempts[t]!.nonce then picked ++ [t] else picked
theorem picks_eq (n : Note) (s : Session) : picks n s = (List.range n.attempts.length).foldl (pickStep n s) [] := rfl
theorem picks_note (x : nunatak.party.Party) (s : nunatak.party.Signing) (n : Note) (z : Session) (hm : Marked x n)
    (hk : working x = n.working) (h : Ranges x) (hw : s.width.val = z.width) (hr : s.roles = z.roles) :
    nunatak.party.Party.start_set_loop0 ⟨0#usize, x.attempts.len⟩ x.number x.secret x.pk x.public x.t0 x.seal x.batches
      x.nonces x.attempts x.preparing x.signing x.made x.seen s (alloc.vec.Vec.new Usize) ⦃ r => r.1 = s ∧ r.2.val.map (·.val) = picks n z ⦄ := by
  unfold nunatak.party.Party.start_set_loop0
  refine index_loop (fun y : Span × alloc.vec.Vec Usize =>
      nunatak.party.Party.start_set_loop0.body x.number x.secret x.pk x.public x.t0 x.seal x.batches x.nonces x.attempts
        x.preparing x.signing x.made x.seen s y.1 y.2)
    (fun i v => v.val.map (·.val) = (List.range i).foldl (pickStep n z) [] ∧ v.val.length ≤ i ∧ ∀ u ∈ v.val, u.val < i)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi en ⟨p1, p2, p3⟩
    have hi : i.val < x.attempts.val.length := by simpa using hi
    have := x.attempts.property
    simp only [nunatak.party.Party.start_set_loop0.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    obtain ⟨hb, hn⟩ := h a (ha ▸ List.getElem_mem _)
    step as ⟨m, em⟩
    have ea : x.attempts.val[i.val]? = some a := by simp [ha, hi]
    obtain ⟨e1, e2⟩ := hm.mark (k := m) ea (by simp [em, hn])
    have e3 := (hm.id (b := x.batches.val[a.batch.val]) ea (by simp [hb])).2
    have nm := named_eq hm hk h ea
    have fr : (if v.len < s.width then if a.used then ok (it', false) else if m.spent then ok (it', false) else
        if m.busy then ok (it', false) else do
          let b₀ ← nunatak.party.Party.named x a.nonce
          let b : Bool ← if b₀ then ok false else do
              let b1 ← x.batches.index_usize a.batch
              nunatak.Roles.Insts.CoreCmpPartialEqRoles.eq b1.roles s.roles
          ok (it', b) else ok (it', false) : Result (core.ops.range.Range Usize × Bool)) ⦃ r => r.1 = it' ∧
        (r.2 = true ↔ v.val.length < z.width ∧ n.attempts[i.val]!.used = false ∧ n.spent i.val = false ∧
          n.busy i.val = false ∧ ¬ n.Named i.val ∧ n.roles i.val = some z.roles) ⦄ := by
      rw [hm.attempt ea, e1, e2, e3, ← hw, ← hr, nm]
      by_cases c : v.val.length < s.width.val
      · rw [if_pos (by scalar_tac)]
        cases hu : a.used <;> cases m.spent <;> cases m.busy <;> simp only [attemptNote, hu] <;> try simp
        by_cases q : n.Named i.val
        · simp [q]
        simp only [q, if_false]
        step as ⟨b, eb⟩
        simp [roles_eq, eb, c]
      · rw [if_neg (by scalar_tac)]; simp [c]
    step with fr as ⟨it2, free, f1, f2⟩
    subst f1
    have inner : nunatak.party.Party.start_set_loop0_loop0 ⟨0#usize, v.len⟩ x.attempts v a.nonce free ⦃ r =>
        r = true ↔ free = true ∧ ∀ u ∈ v.val.map (·.val), n.attempts[u]!.nonce ≠ n.attempts[i.val]!.nonce ⦄ := by
      unfold nunatak.party.Party.start_set_loop0_loop0
      refine WP.spec_mono (all_loop _ (fun j => n.attempts[(v.val[j]!).val]!.nonce ≠ a.nonce.val) _ _ free (by simp) ?_ ?_) ?_
      · intro j jt jt' y _ hj en'
        have hj : j.val < v.val.length := by simpa using hj
        simp only [nunatak.party.Party.start_set_loop0_loop0.body, en', bind_tc_ok]
        step as ⟨u, eu⟩
        have := p3 u (eu ▸ List.getElem_mem _)
        step as ⟨a', ea'⟩
        refine ⟨_, rfl, ?_⟩
        rw [getElem!_pos v.val _ hj, ← eu, hm.attempt (m := a') (by simp [ea'])]
        simp [attemptNote, bne_iff_ne, UScalar.eq_equiv]
      · intro jt jt' y en'
        simp [nunatak.party.Party.start_set_loop0_loop0.body, en']
      · intro r hr
        rw [hr, hm.attempt ea]
        refine and_congr_right fun _ => ⟨fun g u hu => ?_, fun g j _ hj => ?_⟩
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
          have := g j (by simp) (by simpa using hj)
          rwa [getElem!_pos v.val _ hj] at this
        · have hj : j < v.val.length := by simpa using hj
          rw [getElem!_pos v.val _ hj]
          exact g _ (List.mem_map_of_mem (List.getElem_mem _))
    step with inner as ⟨ok', hk'⟩
    have lv : ((List.range i.val).foldl (pickStep n z) []).length = v.val.length := by rw [← p1]; simp
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pickStep, lv, ← p1]
    cases ok'
    · refine (WP.spec_ok _).2 ⟨_, rfl, ?_, by omega, fun u hu => by have := p3 u hu; omega⟩
      rw [if_neg fun g => absurd (hk'.2 ⟨f2.2 ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1⟩, g.2.2.2.2.2.2⟩) (by simp)]
    · obtain ⟨g1, g2⟩ := hk'.1 rfl
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := f2.1 g1
      simp only [if_true]
      step as ⟨w, hw'⟩
      refine ⟨_, rfl, by rw [if_pos ⟨a1, a2, a3, a4, a5, a6, g2⟩]; simp [hw'], by simp [hw']; omega, fun u hu => ?_⟩
      rw [hw', List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · have := p3 u hu; omega
      · omega
  · intro it it' v en ⟨p1, _, _⟩
    simp only [nunatak.party.Party.start_set_loop0.body, en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rw [p1, picks_eq, hm.lengths.2.2]; simp

theorem last_zipIdx {α : Type} (l : List α) (P : α → Bool) :
    (l.zipIdx.filter fun y => P y.1).getLast? =
      (((List.range l.length).filter fun k => (l[k]?).any P).getLast?).bind fun k => (l[k]?).map (·, k) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have e : ((List.range l.length).filter fun k => ((l ++ [a])[k]?).any P) =
        (List.range l.length).filter fun k => (l[k]?).any P :=
      List.filter_congr fun k hk => by rw [List.getElem?_append_left (by simpa using hk)]
    rw [List.zipIdx_append, List.filter_append, List.length_append, List.length_singleton, List.range_succ,
      List.filter_append, e]
    cases h : P a
    · simp only [List.zipIdx_singleton, List.filter_cons, h, List.getElem?_concat_length, Option.any_some, List.filter_nil,
        Bool.false_eq_true, if_false, List.append_nil, ih]
      rcases g : ((List.range l.length).filter fun k => (l[k]?).any P).getLast? with _ | k
      · rfl
      · simp only [Option.bind_some]; rw [List.getElem?_append_left (last_lt g).1]
    · simp [h]
theorem find_nonce_note (x : nunatak.party.Party) (o : nunatak.engine.OldNonce) (roles : nunatak.Roles) (n : Note)
    (hm : Marked x n) : nunatak.party.Party.find_nonce x o roles ⦃ r => match findNonce n roles (oldName o) with
      | .ok k => ∃ u, r = .Ok u ∧ u.val = k
      | .error e => r = .Err e ⦄ := by
  unfold nunatak.party.Party.find_nonce nunatak.party.Party.find_nonce_loop
  have key := last_loop (fun y => nunatak.party.Party.find_nonce_loop.body x.nonces o y.1 y.2)
    (fun k => (n.nonces[k]?).any fun m => decide (m.id = oldName o)) x.nonces.len ?_ ?_
  · step with key as ⟨pl, ho⟩
    unfold findNonce
    rw [last_zipIdx n.nonces fun m => decide (m.id = oldName o), hm.lengths.2.1,
      show x.nonces.val.length = x.nonces.len.val by simp, ← ho]
    rcases pl with _ | u
    · simp [core.option.Option.ok_or]
    have hu : u.val < x.nonces.val.length := by simpa using (last_lt ho.symm).1
    simp only [core.option.Option.ok_or, res_branch_ok, bind_tc_ok, Option.map_some, Option.bind_some, hm.nonce?,
      List.getElem?_eq_getElem hu, roles_ne]
    step as ⟨m, em⟩
    rw [← em]
    by_cases c : m.roles = roles
    · simp only [nonceNote, c, ne_eq, not_true, decide_false, if_false, Bool.false_eq_true]
      step as ⟨m', em'⟩
      step as ⟨m'', em''⟩
      rw [em', em'', ← em]
      cases m.spent <;> cases m.busy <;> simp
    · simp [nonceNote, c]
  · intro i it it' pl hi en
    have hi : i.val < x.nonces.val.length := by simpa using hi
    simp only [nunatak.party.Party.find_nonce_loop.body, en, bind_tc_ok, same_nonce_eq]
    step as ⟨m, em⟩
    rw [hm.nonce?, List.getElem?_eq_getElem hi, ← em]
    by_cases c : m.name = o <;> simp [nonceNote, oldName_inj, c]
  · intro it it' pl en
    simp [nunatak.party.Party.find_nonce_loop.body, en]
theorem findNonce_ok {n : Note} {roles : nunatak.Roles} {id : Name} {k : ℕ} (h : findNonce n roles id = .ok k) :
    ∃ m ∈ n.nonces[k]?, m.id = id ∧ m.roles = roles ∧ m.spent = false ∧ m.busy = false := by
  unfold findNonce at h
  split at h
  · cases h
  rename_i m j e
  split_ifs at h with a b
  cases h
  have := List.mem_filter.1 (List.mem_of_getLast? e)
  exact ⟨m, List.mem_zipIdx_iff_getElem?.1 this.1, by simpa using this.2, not_not.1 a, by simpa using b⟩

/-- What a failed batch leaves of a nonce's marks, for the old nonces l. -/
def dropped (l : List nunatak.engine.OldNonce) (roles : nunatak.Roles) (m : nunatak.party.NonceMark) :
    nunatak.party.NonceMark := if m.name ∈ l ∧ m.roles = roles then { m with spent := true, busy := false } else m
theorem drop_plan_inner (v : alloc.vec.Vec nunatak.party.NonceMark) (r : nunatak.Roles)
    (old : alloc.vec.Vec nunatak.engine.OldNonce) (i : Usize) (hi : i.val < old.val.length) :
    nunatak.party.Party.drop_plan_loop0_loop0 ⟨0#usize, v.len⟩ v r old i ⦃ w =>
      w.val = v.val.map (dropped [old.val[i.val]] r) ⦄ := by
  unfold nunatak.party.Party.drop_plan_loop0_loop0
  refine index_loop (fun y : Span × alloc.vec.Vec nunatak.party.NonceMark =>
      nunatak.party.Party.drop_plan_loop0_loop0.body r old i y.1 y.2)
    (fun k w => w.val = (v.val.take k).map (dropped [old.val[i.val]] r) ++ v.val.drop k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' w hk en hw
    have hk : k.val < v.val.length := by simpa using hk
    have lw : w.val.length = v.val.length := by simp [hw]; omega
    simp only [nunatak.party.Party.drop_plan_loop0_loop0.body, en, bind_tc_ok, same_nonce_eq, roles_eq]
    step as ⟨m, em⟩
    step as ⟨o, eo⟩
    have ey : m = v.val[k.val] := by
      rw [em]; simp only [hw]; rw [List.getElem_append_right (by simp)]; simp [hk.le]
    have nx : w.val.set k.val (dropped [o] r m) =
        (v.val.take (k.val + 1)).map (dropped [old.val[i.val]] r) ++ v.val.drop (k.val + 1) := by
      rw [hw, List.take_succ_eq_append_getElem hk, List.drop_eq_getElem_cons hk, List.set_append_right _ _ (by simp), ← ey, eo]
      simp [hk.le]
    have same : dropped [o] r m = m → w.val = (v.val.take (k.val + 1)).map (dropped [old.val[i.val]] r) ++
        v.val.drop (k.val + 1) := fun e => by rw [← nx, e, em, List.set_getElem_self]
    by_cases c : m.name = o
    swap
    · simp only [c, decide_false, Bool.false_eq_true, if_false]
      exact (WP.spec_ok _).2 ⟨_, rfl, same (by simp [dropped, c])⟩
    simp only [c, decide_true, if_true]
    step as ⟨m1, em1⟩
    rw [em1, ← em]
    by_cases d : m.roles = r
    swap
    · simp only [d, decide_false, Bool.false_eq_true, if_false]
      exact (WP.spec_ok _).2 ⟨_, rfl, same (by simp [dropped, d])⟩
    simp only [d, decide_true, if_true]
    step with vec_change w k (by omega) as ⟨m2, back, _, e1⟩
    have e1 := e1 ({ · with spent := true })
    step with vec_change _ k (by rw [e1]; simp; omega) as ⟨m3, back', _, e2⟩
    have e2 := e2 ({ · with busy := false })
    refine ⟨_, rfl, ?_⟩
    rw [e2, e1, List.modify_modify_eq, ← set_eq_modify _ _ (by omega), ← nx, ← em]
    simp [dropped, c, d]
  · intro it it' w en hw
    simp only [nunatak.party.Party.drop_plan_loop0_loop0.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hw⟩
@[step] theorem drop_plan_dropped (x : nunatak.party.Party) (plan : nunatak.engine.Plan) :
    nunatak.party.Party.drop_plan x plan ⦃ x' => x'.nonces.val = x.nonces.val.map (dropped plan.old.val plan.roles) ∧
      { x' with nonces := x.nonces } = x ⦄ := by
  unfold nunatak.party.Party.drop_plan nunatak.party.Party.drop_plan_loop0
  refine index_loop (fun y : Span × nunatak.party.Party => nunatak.party.Party.drop_plan_loop0.body plan.roles plan.old y.1 y.2)
    (fun i y => y.nonces.val = x.nonces.val.map (dropped (plan.old.val.take i) plan.roles) ∧
      { y with nonces := x.nonces } = x) _ _ _ _ (by simp) ⟨by simp [show dropped [] plan.roles = id by
        funext m; simp [dropped]], rfl⟩ ?_ ?_
  · intro i it it' y hi en ⟨p1, p2⟩
    have hi : i.val < plan.old.val.length := by simpa using hi
    simp only [nunatak.party.Party.drop_plan_loop0.body, en, bind_tc_ok]
    step with drop_plan_inner y.nonces plan.roles plan.old i hi as ⟨w, hw⟩
    refine ⟨_, rfl, ?_, p2⟩
    rw [hw, p1, List.map_map, List.take_succ_eq_append_getElem hi]
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp, dropped, List.mem_append, List.mem_singleton]
    split_ifs <;> simp_all
  · intro it it' y en ⟨p1, p2⟩
    simp only [nunatak.party.Party.drop_plan_loop0.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using p1, p2⟩
theorem Marked.dropPlan {x x' : nunatak.party.Party} {n : Note} (hm : Marked x n) {plan : nunatak.engine.Plan}
    (h : x'.nonces.val = x.nonces.val.map (dropped plan.old.val plan.roles)) (eb : x'.batches = x.batches)
    (ea : x'.attempts = x.attempts) : Marked x' (dropPlan plan n) := by
  obtain ⟨a, b, c⟩ := marked_iff.1 hm
  refine marked_iff.2 ⟨by rw [eb]; exact a, ?_, by rw [ea]; exact c⟩
  simp only [Wire.dropPlan, b, h, List.map_map]
  refine List.map_congr_left fun m _ => ?_
  have : oldName m.name ∈ plan.old.val.map oldName ↔ m.name ∈ plan.old.val := by simp [oldName_inj]
  simp only [Function.comp, dropped, nonceNote, this]
  split_ifs <;> rfl

theorem clone_vec {T : Type} (inst : core.clone.Clone T) (h : ∀ y, inst.clone y = ok y) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨s, e, hs⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun y _ => h y)
  simp [e, ← hs]
theorem plan_clone (p : nunatak.engine.Plan) : nunatak.engine.Plan.Insts.CoreCloneClone.clone p = ok p := by
  unfold nunatak.engine.Plan.Insts.CoreCloneClone.clone
  rw [clone_vec _ (fun _ => rfl), clone_vec _ (fun _ => rfl)]
  simp [nunatak.Roles.Insts.CoreCloneClone.clone, Std.lift, core.clone.impls.CloneUsize.clone]
/-- The plan of a batch in work. -/
def planOf : nunatak.party.Preparing → nunatak.engine.Plan
  | .Begun p _ | .Asked p _ | .Joined p _ _ | .Running p _ => p
theorem plan_of_eq (y : nunatak.party.Preparing) : nunatak.party.plan_of y = ok (planOf y) := by
  cases y <;> exact plan_clone _
/-- The plan whose old nonces the batch in work drops when it ends. -/
def drops (x : nunatak.party.Party) : Option nunatak.engine.Plan := (working x).bind (·.drops)
@[step] theorem end_batch_spec (x : nunatak.party.Party) : nunatak.party.Party.end_batch x ⦃ x' => x'.preparing = none ∧
    x'.nonces.val = (drops x).elim x.nonces.val (fun plan => x.nonces.val.map (dropped plan.old.val plan.roles)) ∧
    { x' with nonces := x.nonces, preparing := x.preparing } = x ⦄ := by
  have run : nunatak.party.Party.end_batch x = (drops x).elim (ok { x with preparing := none })
      (nunatak.party.Party.drop_plan { x with preparing := none }) := by
    unfold nunatak.party.Party.end_batch drops working
    rcases x.preparing with _ | y
    · rfl
    cases y <;> simp [core.option.Option.take, nunatak.party.drops_plan, plan_of_eq, planOf, workOf]
  rw [run]
  cases drops x with
  | none => exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | some plan =>
    refine WP.spec_mono (drop_plan_dropped _ plan) fun x' ⟨h1, h2⟩ => ⟨(congrArg (·.preparing) h2 :), h1, ?_⟩
    have : { ({ x' with nonces := x.nonces } : nunatak.party.Party) with preparing := x.preparing } = x := by rw [h2]
    exact this

end Refine.Nunatak
