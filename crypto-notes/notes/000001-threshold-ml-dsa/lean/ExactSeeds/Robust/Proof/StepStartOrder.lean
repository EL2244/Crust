import ExactSeeds.Robust.Proof.StepStartRules
/-! The invariant after the start of a run and of an audit, before the party sends its first message. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Start
open Classical Finset Function Common Engine Setup

variable {X : Setup} {p : X.Pub} {pend : X.Pend} {m : X.Mem} {T : X.Tb} {st : X.St} {i j : X.G.H} {r : Request X.Γ} {g : X.G.Dg}
  {u : X.G.Sight} {n : ℕ} {pl : List X.G.Lay} {au au' : Bool} {z : X.Shut} {zs : List X.Shut} {y : X.G.Dg × X.G.Coins}
theorem add_tasks : (m.add au i).tasks au' j = if au' = au ∧ j = i then m.tasks au' j ++ [none] else m.tasks au' j := by
  by_cases e : au' = au
  · subst e
    by_cases e : j = i
    · subst e; simp [Mem.add]
    · simp [Mem.add, e]
  · simp [Mem.add, e]
theorem add_cases {x} (h : ((m.add au i).tasks au' j)[n]? = some x) :
    (m.tasks au' j)[n]? = some x ∨ (au' = au ∧ j = i ∧ n = (m.tasks au' j).length ∧ x = none) := by
  rw [add_tasks] at h
  split_ifs at h with e
  exacts [(snoc_cases h).imp_right fun k => ⟨e.1, e.2, k⟩, .inl h]
theorem add_some (h : ((m.add au i).tasks au' j)[n]? = some (some u)) : (m.tasks au' j)[n]? = some (some u) :=
  (add_cases h).resolve_right fun k => by simp at k
theorem add_lt : (m.tasks au i).length < ((m.add au i).tasks au i).length := by simp [add_tasks]
theorem first_step : (m.first r pl g).step X.t = .top := rfl
/-- An audit begins with its levels or with its commit. -/
theorem auditing_step : (auditing X.t z zs y).step X.t = .levels 0 0 ∨ (auditing X.t z zs y).step X.t = .commit .first 0 0 := by
  have t : (auditing X.t z zs y).task = .audit ((z :: zs).map (·.1)) := rfl
  have v : (auditing X.t z zs y).view = [] ∨ (auditing X.t z zs y).view = [.tick] := by
    show [] ++ Sight.skips _ _ = [] ∨ [] ++ Sight.skips _ _ = [.tick]
    unfold Sight.skips
    split_ifs <;> simp
  exact v.imp (fun v => by simp only [Sight.step, t, v]) fun v => by simp only [Sight.step, t, v]
theorem start_named (o : Order p pend) (h : MayStart p.st i r)
    (c : r.attempts.length ≤ X.G.most ∧ r.gates.length ≤ X.G.most ∧ ∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16) : X.Named p.m r := by
  refine ⟨c.1, c.2.1, h.2.2.2.1, fun y hy => ⟨c.2.2 y hy, (o.going _).2 (o.reach.batches.passed ?_)⟩, fun y k => ?_⟩
  · rcases List.mem_append.1 hy with k | k
    · exact ((o.reach.runs i).ready (MayStart.ready h y k)).1.1
    · exact ((o.reach.items i).held (k := .gate) (by simp [MayStart.free h y k])).2.1
  · obtain ⟨q, a, b⟩ := ((o.reach.runs i).ready (MayStart.ready h y k)).1.2.1
    exact ⟨q, by rw [o.reqs, List.getElem?_map]; exact a, b⟩
/-- The rules take a step beside a new task. -/
theorem mute_add (o : Order p pend) {st'} (nx : Next X.C X.cap (hintOf X.H X.pk) X.topOf p.st st') (v : st'.values = p.st.values)
    (b : st'.batches = p.st.batches) : Mute p { p with m := p.m.add au i, st := st' } :=
  ⟨.same o.tidy rfl rfl fun _ _ => id, nx.keeps, o.reach.step nx fun _ _ => v ▸ rfl, o.books.aside b _ _ _ _ _, rfl, rfl⟩
theorem leads_add : X.Leads (m.add au i) T u ↔ X.Leads m T u := (Aside.refl T).leads rfl rfl
theorem before_add {v} : X.Before (m.add au i) T u v ↔ X.Before m T u v := (Aside.refl T).before rfl rfl

/-- The order after the start of a run. -/
theorem order_start (o : Order p none) (hi : i ∉ X.C) (h : MayStart p.st i r) (nm : X.Named p.m r)
    (t : p.T (.name (p.m.naming r pl)) = some g) :
    Order { p with m := p.m.add false i, st := began p.st i r (Fires X.C p.st i r) }
      (some (i, (p.m.tasks false i).length, p.m.first r pl g)) := by
  have sil u (l : X.Leads (p.m.add false i) p.T u) (e : u.key = .inl r) (s : p.said u.g i) : False := by
    have := (o.of_said (leads_add.1 l) s).2.2.1
    rw [Entered, e] at this
    exact not_has (o.reach.runs i) h (HasSent.has this)
  have l : X.Leads (p.m.add false i) p.T (p.m.first r pl g) := leads_add.2 (.start nm t)
  have au : (p.m.first r pl g).au = false := key_au (r := r) rfl
  refine o.move (mute_add o (next_start hi h) rfl rfl) (fun j => ?_) (fun j r' k => ?_) (fun j n k q => ?_) (fun au j n u k => ?_)
    (fun _ _ => .inl) fun j n v e => ?_
  · show ((p.m.add false i).tasks false j).length = ((began p.st i r _).party j).runs.length
    rw [add_tasks, start_runs]
    by_cases e : j = i <;> simp [e, o.length]
  · rcases start_has k with k | rfl
    exacts [.inl k, .inr ⟨nm, pl, fun e => by simp [show p.T (.name (p.m.naming r' pl)) = none from e] at t⟩]
  · rcases add_cases k with k | ⟨-, rfl, rfl, -⟩
    · exact let ⟨z, a, b⟩ := o.shut j n k fun _ => .inl nofun; ⟨z, start_old a, b⟩
    · simpa [au] using q (p.m.first r pl g)
  · refine ⟨add_some k, fun _ => ⟨nofun, fun e => ?_⟩⟩
    subst e
    have lt : n < (p.st.party j).runs.length := o.length j ▸ (List.getElem?_eq_some_iff.1 (add_some k)).1
    exact (start_old (List.getElem?_eq_getElem lt)).trans (List.getElem?_eq_getElem lt).symm
  · obtain ⟨rfl, rfl, rfl⟩ : i = j ∧ (p.m.tasks false i).length = n ∧ p.m.first r pl g = v := by simpa using e
    have new : ((began p.st i r (Fires X.C p.st i r)).party i).runs[(p.m.tasks false i).length]? = some ⟨r, [], true⟩ :=
      o.length i ▸ start_new
    refine ⟨⟨mem_sdiff.2 ⟨h.1, hi⟩, h.2.1, au ▸ add_lt, l, by simp [first_step], sil _ l rfl, fun u' _ s => (not_before_first s).elim,
      fun u' l' s' e => (sil u' l' e s').elim, ⟨_, List.mem_of_getElem? new, rfl, List.prefix_rfl⟩, fun r' e => ?_⟩, fun n' u k e => ?_⟩
    · cases e
      exact ⟨true, new, by simp [Sight.Goes, first_step]⟩
    · have := (o.tasks true i n' u k nofun).2.1
      simp [key_au (r := r) e.symm] at this

/-- A list that a party accepts is due. -/
theorem due_of (o : Order p pend) (k : ∀ w ∈ z :: zs, w ∈ p.m.ended i) (h : (p.st.party i).MayAudit ((z :: zs).map (·.1))) :
    X.Due p.m p.T (z :: zs) :=
  ⟨⟨by simpa using h.2.1, by have := h.2.2.1; rwa [List.map_map] at this,
    fun w a w' b => (h.2.2.2 _ (List.mem_map_of_mem a)).2.1 _ (List.mem_map_of_mem b)⟩,
    fun w a => let ⟨u, b, c, _⟩ := o.ended i w (k w a); ⟨u, b, c⟩⟩
/-- The order after the start of an audit. -/
theorem order_audit (o : Order p none) (hi : i ∉ X.C) (k : ∀ w ∈ z :: zs, w ∈ p.m.ended i)
    (h : (p.st.party i).MayAudit ((z :: zs).map (·.1))) (t : p.T (.audit (listing (z :: zs))) = some y) :
    Order { p with m := p.m.add true i, st := put p.st i (auditAt (p.st.party i) ((z :: zs).map (·.1))) }
      (some (i, (p.m.tasks true i).length, auditing X.t z zs y)) := by
  have sil u (l : p.Leads u) (e : u.key = .inr ((z :: zs).map (·.1))) (s : p.said u.g i) : False := by
    have := (o.of_said l s).2.2.1
    rw [Entered, e] at this
    exact not_audited h this
  have due := due_of o k h
  have l : p.Leads (auditing X.t z zs y) := Leads.audit due t
  refine o.move (mute_add o (.audit i _ hi h) rfl rfl) (fun j => ?_) (fun j r' ⟨x, a, b⟩ => .inl ⟨x, audit_runs ▸ a, b⟩)
    (fun j n a q => ?_) (fun au j n u a => ⟨add_some a, fun _ => ⟨nofun, fun _ => congrArg (·[n]?) audit_runs⟩⟩) (fun _ _ => .inl)
    fun j n v e => ?_
  · show ((p.m.add true i).tasks false j).length = ((put p.st i _).party j).runs.length
    rw [add_tasks, audit_runs]
    simp [o.length]
  · rcases add_cases a with a | ⟨a, -⟩
    · exact let ⟨x, a, b⟩ := o.shut j n a fun _ => .inl nofun; ⟨x, (congrArg (·[n]?) audit_runs).trans a, b⟩
    · cases a
  · obtain ⟨rfl, rfl, rfl⟩ : i = j ∧ (p.m.tasks true i).length = n ∧ auditing X.t z zs y = v := by simpa using e
    obtain ⟨u₀, a, b, c⟩ := o.ended i z (k z (by simp))
    obtain ⟨mem, fit, -⟩ := o.of_said a.leads c
    have O : u₀.O = (auditing X.t z zs y).O := key_O b.key
    refine ⟨⟨O ▸ mem, by rwa [Fit, O] at fit, auditing_au (z := z) (zs := zs) (y := y) ▸ add_lt, leads_add.2 l, ?_, sil _ l rfl,
      fun u' l' s => ?_, fun u' l' s' e => (sil u' (leads_add.1 l') e s').elim, audit_new, nofun⟩, fun n' u a e => ?_⟩
    · rcases auditing_step (z := z) (zs := zs) (y := y) with e | e <;> simp [e]
    · obtain ⟨w, a, b⟩ := (before_add.1 s).audit o.tidy due t
      obtain ⟨u, c, d, e⟩ := o.ended i w (k w a)
      obtain rfl := b.same o.tidy d ((leads_add.1 l').inRun (key_au b.key)) c rfl
      exact ⟨e, fun q => (d.not_reveals c q).elim⟩
    · obtain ⟨-, -, b, -, c, -⟩ := o.tasks true i n' u a nofun
      exact (sil u b e.symm c).elim

/-! ## The values -/

theorem tied_add {μ : X.G.Streams} {y₀ : X.Party} {L x W st' st₀} (t : Tied μ p y₀ L x W) (o : Order p pend)
    (nx : Next X.C X.cap (hintOf X.H X.pk) X.topOf p.st st') (v : st'.values = p.st.values) (b : st'.batches = p.st.batches)
    (e : st'.errors = p.st.errors) (link : p.tally = x.tally) (back : ∀ j r v, v ≠ [] → HasSent st' j r v → HasSent p.st j r v)
    (same : st₀ = { st' with errors := st₀.errors, seen := st₀.seen }) :
    Tied μ { p with m := p.m.add au i, st := st' } ((st₀, y₀.1.2), y₀.2) L x W := by
  refine t.move o (mute_add o nx v b) (.same v e rfl rfl) link back same ⟨fun x r g q => ?_, fun x P j g => ?_⟩ ?_
  · rw [Going, b] at g
    rw [reqOf, b] at q
    exact v ▸ t.filled.parts x r g q
  · rw [Going, b] at g
    exact v ▸ t.filled.hot x P j g
  · have : X.vals μ (p.m.add au i) st' = X.vals μ p.m p.st := by rw [vals, v]; rfl
    show X.Safe (p.m.add au i) p.T (X.vals μ (p.m.add au i) st')
    rw [this]; exact ((Aside.refl p.T).safe rfl rfl).2 t.safe
end ExactSeeds.Robust.Proof.Start
