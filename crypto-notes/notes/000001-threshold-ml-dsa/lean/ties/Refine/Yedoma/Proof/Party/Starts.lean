import Refine.Yedoma.Proof.Party.Flies
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]
open Sign (Script)
variable {E : Sight}

omit X in
theorem mem_fold_modify {α : Type} (g : α → α) (q : α → Prop) (hq : ∀ a, q (g a)) {β : Type} (n : α → β)
    (hn : ∀ a, n (g a) = n a) (places : List ℕ) (l : List α) : let m := places.foldl (·.modify · g) l
    m.length = l.length ∧ ∀ i, ∀ a ∈ l[i]?, ∃ b ∈ m[i]?, n b = n a ∧ (i ∈ places ∨ q a → q b) := by
  induction places generalizing l with
  | nil => exact ⟨rfl, fun i a ha => ⟨a, ha, rfl, by simp⟩⟩
  | cons k rest ih =>
    obtain ⟨len, h⟩ := ih (l.modify k g)
    refine ⟨len.trans (by simp), fun i a ha => ?_⟩
    by_cases e : k = i
    · obtain ⟨b, hb, e1, e2⟩ := h i (g a) (by simp [e, Option.mem_def.1 ha])
      exact ⟨b, hb, e1.trans (hn a), fun _ => e2 (.inr (hq a))⟩
    · obtain ⟨b, hb, e1, e2⟩ := h i a (by simp [e, Option.mem_def.1 ha])
      exact ⟨b, hb, e1, fun x => e2 (by simpa [Ne.symm e] using x)⟩

theorem start_good (S : Safe) (W : Laws E) {h : Holder} (G : h.Good E) (a b) : ∃ x ∈ h.start a b, Ends E x := by
  unfold Holder.start
  have L := loose G
  split
  · exact ⟨_, rfl, ends_err (L)⟩
  next r places locks e =>
  split
  · exact ⟨_, rfl, ends_err (L)⟩
  obtain ⟨small, small'⟩ := sets_small G.pool.1 e
  obtain ⟨sets, l0, l1, l2, -, -, lp, ll, ea, eg, -, -⟩ := readStart_ok e
  obtain ⟨valid, -, -, -, -⟩ := fixed_facts G.fixed
  have all {α : Type} (l : List α) (m : List ℕ) (h : ∀ i ∈ m, i < l.length) : (m.filterMap (l[·]?)).length = m.length :=
    List.filterMap_length_eq_length.2 fun i hi => by simpa using h i hi
  have na : r.attempts.length = places.length := by rw [ea, List.length_map, all _ _ lp]
  have ng : r.gates.length = locks.length := by rw [eg, List.length_map, all _ _ ll]
  obtain ⟨o, ho, post⟩ : ∃ o ∈ h.open r places, ∀ f ∈ o.toOption, f.request = r ∧ (f.asks → h.p.approval) ∧ f.script.p = h.p ∧
      f.script.tries.length = places.length ∧ f.script.gates = r.gates.length ∧
      ∃ x, E.Runs f.run x ∧ f.script.Good E x.net ∧ x.net.terms = h.keys.terms ∧ x.done = f.script.done ∧ x.stage = .ready := by
    unfold Holder.open
    split
    · exact ⟨.error .Used, rfl, none_ok⟩
    next facts ef =>
    have len := mapM_len ef
    have fits : ∀ x ∈ facts, x.Fits h.p := by
      obtain ⟨m, em, fits⟩ := mapM_all (f := h.pool.facts) (p := (·.Fits h.p)) (l := places) fun i hi => by
        obtain ⟨x, hx⟩ : ∃ x, h.pool.facts i = some x := by
          by_contra none
          have : places.mapM h.pool.facts = Option.none := by
            obtain ⟨u, v, rfl⟩ := List.append_of_mem hi
            have : h.pool.facts i = Option.none := Option.eq_none_iff_forall_ne_some.2 fun x e => none ⟨x, e⟩
            rw [List.mapM_append, List.mapM_cons, this]
            cases u.mapM h.pool.facts <;> rfl
          cases this.symm.trans ef
        refine ⟨x, hx, ?_⟩
        simp only [Pool.facts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
        obtain ⟨y, hy, k, -, z, hz, rfl⟩ := hx
        obtain ⟨lo, fr, -⟩ := G.pool.1.attempts y (List.mem_of_getElem? hy)
        have ke := (G.pool.1.parts z (List.mem_of_getElem? hz)).1
        refine ⟨rfl, rfl, ?_, ?_, ke.2.2.2.1, fr.2.2.2.1⟩
        · simp [lo.1.1, ke.2.1.1, fr.2.1.1]
        · simp [lo.2.2.2.1, ke.2.2.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2.2.1]
      cases em.symm.trans ef
      exact fits
    obtain ⟨o, ho, made⟩ := (S.script E W.builds).1 h.p h.keys.terms r.online r.approvers (bytes r.mu.val) r.gates.length facts h.limits
      valid G.fixed.2.2.1.1 (by have := valid.sizes; have := sets.1; omega) (by omega) (by omega)
      (List.ne_nil_of_length_pos (by omega)) (by omega) fits
    simp only [Option.mem_def.1 ho, Option.bind_eq_bind, Option.bind_some]
    cases o with
    | error w => exact ⟨.error w, rfl, none_ok⟩
    | ok sp =>
      obtain ⟨⟨m, R, plans, good, terms⟩, e1, -, e3, e4, -, -, e7⟩ := made sp rfl
      obtain ⟨u, hu, runs⟩ := W.serves.open h.keys (tagOf (r.runName h.G.kid h.keys.name)) (facts.map (·.streams)) sp.2 m R G.fixed.2.1
        (by unfold lanes; simp only [List.length_map]; omega) plans good.choose_spec.2.2.2.2.2.1
      refine ⟨u.map (⟨r, tagOf (r.runName h.G.kid h.keys.name), sp.1, ·, h.p.approval && r.approved.isNone⟩),
        by simp only [Option.mem_def.1 hu]; rfl, ?_⟩
      cases u with
      | error w => exact none_ok
      | ok run =>
        rintro _ ⟨⟩
        exact ⟨rfl, by simp +contextual, e1, by rw [← len, ← e7, List.length_map], e3, _, runs run rfl, good, terms, e4.symm, rfl⟩
  simp only [Option.mem_def.1 ho, Option.bind_eq_bind, Option.bind_some]
  cases o with
  | error w => exact ⟨_, rfl, ends_err (L)⟩
  | ok f =>
    obtain ⟨rfl, ap, e1, e2, e3, run⟩ := post f rfl
    obtain ⟨n1, c1⟩ := mem_fold_modify (fun a : Pool.Attempt => { a with started := true }) (·.started) (fun _ => rfl)
      (·.name) (fun _ => rfl) places h.pool.attempts
    obtain ⟨n2, c2⟩ := mem_fold_modify (fun a : Pool.Held Gate => { a with state := .locked }) (·.state ≠ .free) (fun _ => nofun)
      (·.name) (fun _ => rfl) locks h.pool.gates
    have L1 := L.swap (((S.keeps h.p).2 _ G.pool.1).2.2.2.2.2.1 places locks)
      (by change _ + List.length _ + List.length _ ≤ _; unfold Pool.size; exact le_of_eq (by rw [← n1, ← n2]; rfl)) fun _ h => h
    have R : Ready E { h with pool := h.pool.claim places locks } f := by
      refine ⟨run, ⟨e1, e2.trans na.symm, e3⟩, small', fun y hy => ?_, fun y hy => ?_⟩
      · rw [ea] at hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        obtain ⟨i, hi, hx⟩ := List.mem_filterMap.1 hx
        obtain ⟨z, hz, e, st⟩ := c1 i x hx
        exact ⟨z, List.mem_of_getElem? hz, e, st (.inl hi)⟩
      · rw [eg] at hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        obtain ⟨i, hi, hx⟩ := List.mem_filterMap.1 hx
        obtain ⟨z, hz, e, st⟩ := c2 i x hx
        exact ⟨z, List.mem_of_getElem? hz, e, st (.inl hi)⟩
    dsimp only
    split
    · next asks =>
      refine ⟨_, given_some.2 ⟨small, rfl⟩, ⟨L1.fixed, L1.pool, L1.joined, L1.work⟩, fun _ =>
        Loose.good ⟨L1.fixed, L1.pool, L1.joined, L1.work⟩ G.pool.2.1 ?_⟩
      rintro _ ⟨⟩
      obtain ⟨x, r1, r2, r3, r4, r5⟩ := R.run
      exact ⟨⟨x, r1, r2, r3, r4, by rw [if_pos asks]; exact r5⟩, R.script, ⟨R.sets, ap⟩, R.items⟩
    · next asks => exact send_good S W L1 G.pool.2.1 R (by simpa using asks)

theorem sign_good (S : Safe) (W : Laws E) {h : Holder} (G : h.Good E) (a m) : ∃ x ∈ h.sign a m, x.2.Good E := by
  have C := (loose G).close S
  obtain ⟨x, hx, L, good⟩ : ∃ x ∈ (match kindOf (bytes m.val) with
      | .error e => pure (.error e, h)
      | .ok 1 => h.reply a m
      | .ok 2 => pure (.ok [], h.close)
      | .ok _ => h.close.start a (bytes m.val) : Option Holder.Move), Ends E x := by
    split
    · exact ⟨_, rfl, ends_err (loose G)⟩
    · exact reply_good S W G a m
    · exact ⟨_, rfl, loose C, fun _ => C⟩
    · exact start_good S W C a _
  refine ⟨(x.1, if x.1.isOk then x.2 else x.2.close), Option.map_eq_some_iff.2 ⟨x, hx, rfl⟩, ?_⟩
  dsimp only
  split
  · exact good ‹_›
  · exact L.close S

end Refine.Yedoma.PartyProof
