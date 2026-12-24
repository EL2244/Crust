import LedgerRules.LaneInstance
/-! The lane instance, continued: Held and Due. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace Lane
variable {W E : Type} [DecidableEq W] {P : Par W E}
theorem mem_ids {mu j l m} : m ∈ idsOf P mu j l ↔ ∃ k, l[k]? = some m.2 ∧ P.h tId [mu, P.num (j + k)] = some m.1 := by
  induction l generalizing j with
  | nil => simp [idsOf]
  | cons o r ih =>
    rw [idsOf, List.mem_append, ih]; constructor
    · rintro (c | ⟨k, a, d⟩)
      · obtain ⟨i, a, rfl⟩ := List.mem_map.mp c; exact ⟨0, rfl, by simpa using a⟩
      · exact ⟨k + 1, a, by rwa [Nat.add_right_comm, Nat.add_assoc] at d⟩
    · rintro ⟨_ | k, a, d⟩
      · cases a; exact .inl (List.mem_map.mpr ⟨m.1, by simpa using d, rfl⟩)
      · exact .inr ⟨k, a, by rwa [Nat.add_right_comm, Nat.add_assoc]⟩
theorem ids_nodup (N : NoCol P) (mu j l) : ((idsOf P mu j l).map (·.1)).Nodup := by
  induction l generalizing j with
  | nil => exact .nil
  | cons o r ih =>
    rw [idsOf, List.map_append]
    refine List.nodup_append.mpr ⟨by cases P.h tId [mu, P.num j] <;> simp, ih _, fun a ha b hb e => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, _, d⟩ := mem_ids.mp hm
    simp at ha
    have := (N.h ha (e ▸ d)).2; simp at this; have := N.num this; omega
theorem file_has {mu cb j l s s'} (h : file P mu cb j l s = some s') : s.U ⊆ s'.U ∧ ∀ m ∈ idsOf P mu j l, m.1 ∈ s'.U.map (·.id) ∨ m ∈ mintsOf P mu j l := by
  induction l generalizing j s with
  | nil => simp [file] at h; subst h; exact ⟨fun _ h => h, nofun⟩
  | cons o r ih =>
    unfold file at h
    split at h; · cases h
    split at h <;> rename_i hk
    · obtain ⟨id, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      split at h2; · cases h2
      obtain ⟨a, b⟩ := ih h2
      refine ⟨fun e he => a (.tail _ he), fun m hm => (List.mem_append.mp hm).elim (fun c => .inl ?_) fun c => (b m c).imp_right (List.mem_append_right _)⟩
      simp [h1] at c; subst c; exact List.mem_map.mpr ⟨_, a (.head _), rfl⟩
    · obtain ⟨a, b⟩ := ih h
      exact ⟨a, fun m hm => (List.mem_append.mp hm).elim (fun c => .inr (List.mem_append_left _ (by simpa [hk] using c))) fun c => (b m c).imp_right (List.mem_append_right _)⟩
/-- F: all that was ever filed -/
structure Led (s : St W) (g : List W) (F : List (W × Out W)) : Prop where
  nd : (F.map (·.1)).Nodup
  was : ∀ m ∈ F, m.1 ∈ g ∨ m.1 ∈ s.U.map (·.id)
  ent : ∀ e ∈ s.U, ∃ m ∈ F, m.1 = e.id ∧ m.2.v = e.v ∧ m.2.kind = 0
theorem led_step (N : NoCol P) {s s' it g F} (I : Inv P s g) (L : Led s g F) (h : step P s it = some s') : Led s' (used P s.ht it ++ g) (itemIds P s.ht it ++ F) := by
  have ⟨mu, cb, s0, s1, hm, f, e1, hi, e0, e2⟩ : ∃ mu cb s0 s1, hMu P (it.eff s.ht) = some mu ∧ file P mu cb 0 it.outs s0 = some s1 ∧ s'.U = s1.U ∧
      (∀ i ∈ (it.eff s.ht).ids, i ∈ s.U.map (·.id)) ∧ s0.U ⊆ s.U ∧ ∀ e ∈ s.U, e ∈ s0.U ∨ e.id ∈ (it.eff s.ht).ids := by
    cases it with
    | tx x =>
      have h' := h
      simp only [step, apply, Option.bind_eq_some_iff] at h
      obtain ⟨mu, hm, a, ha, _, _, f⟩ := h
      split at f; rotate_left; · cases f
      obtain ⟨p1, m1, _⟩ := spend_spec ha
      refine ⟨mu, _, _, _, hm, f, rfl, apply_inputs h', fun e c => p1.subset (List.mem_append_right _ c), fun e he => ?_⟩
      rcases List.mem_append.mp (p1.symm.subset he) with c | c
      · exact .inr (show e.id ∈ x.ins.map (·.id) from m1 ▸ List.mem_map_of_mem c)
      · exact .inl c
    | cb o c =>
      simp only [step, close, Option.bind_eq_some_iff] at h
      obtain ⟨mu, hm, f⟩ := h
      split at f; rotate_left; · cases f
      obtain ⟨s1, f1, e⟩ := Option.bind_eq_some_iff.mp f
      exact ⟨mu, _, _, s1, hm, f1, by cases e; rfl, nofun, fun _ h => h, fun _ h => .inl h⟩
  have dd := (step_dead h).2 mu hm
  simp only [used, itemMints, itemIds, hm, Option.toList, List.flatMap_singleton]
  obtain ⟨h1, h2⟩ := file_has f
  refine ⟨?_, fun m hm' => ?_, fun e he => ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨ids_nodup N .., L.nd, fun a ha b hb c => ?_⟩
    obtain ⟨m, a1, rfl⟩ := List.mem_map.mp ha; obtain ⟨m', b1, rfl⟩ := List.mem_map.mp hb; obtain ⟨_, _, d⟩ := mem_ids.mp a1
    exact fresh N I hm (fun b => by have := (dd b).1; simp only [Dead, not_or] at this; exact ⟨this.2, by omega⟩) hi d (c ▸ L.was _ b1)
  · rw [e1]
    rcases List.mem_append.mp hm' with c | c
    · exact (h2 m c).symm.imp_left fun c => List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem c))
    · rcases L.was m c with d | d
      · exact .inl (List.mem_append_right _ d)
      · obtain ⟨e, he, d⟩ := List.mem_map.mp d
        exact d ▸ (e2 e he).symm.imp (fun c => List.mem_append_left _ (List.mem_append_right _ c)) fun c => List.mem_map_of_mem (h1 c)
  · rcases file_kind f e (e1 ▸ he) with c | ⟨k, q, a, b, d⟩
    · obtain ⟨m, a, b⟩ := L.ent e (e0 c); exact ⟨m, List.mem_append_right _ a, b⟩
    · exact ⟨(e.id, q), List.mem_append_left _ (mem_ids.mpr ⟨k, a, d⟩), rfl, by rw [b.2], b.1⟩
theorem led_block (N : NoCol P) {s s' l o c g F} (I : Inv P s g) (L : Led s g F) (h : run P s (blockItems l o c) = some s') :
    ∃ g' F', Inv P s' g' ∧ Led s' g' F' ∧ F'.Perm ((blockItems l o c).flatMap (itemIds P s.ht) ++ F) ∧
      ∀ t ∈ l, ∀ i ∈ t.ins, ∃ m ∈ F', m.1 = i.id ∧ m.2.kind = 0 := by
  induction l generalizing s g F with
  | nil =>
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h; cases b
    exact ⟨_, _, (used_step N I a).2.2, led_step N I L a, by simp [blockItems], nofun⟩
  | cons t r ih =>
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g', F', u, v, p, k⟩ := ih (used_step N I a).2.2 (led_step N I L a) b
    rw [(apply_total P a).2] at p
    refine ⟨g', F', u, v, p.trans ?_, List.forall_mem_cons.mpr ⟨fun i hi => ?_, k⟩⟩
    · rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
    · obtain ⟨e, he, d⟩ := List.mem_map.mp (apply_inputs a i.id (List.mem_map_of_mem hi))
      obtain ⟨m, m1, m2⟩ := L.ent e he
      exact ⟨m, p.symm.subset (by simp [m1]), m2.1.trans d, m2.2.2⟩
theorem ids_all {mu j l} (h : (idsOf P mu j l).length = l.length) : (idsOf P mu j l).map (·.2) = l := by
  have : ((idsOf P mu j l).map (·.2)).Sublist l := by
    clear h; induction l generalizing j with
    | nil => exact .slnil
    | cons o r ih => rw [idsOf, List.map_append]; cases P.h tId [mu, P.num j]; exact ih.cons _; exact ih.cons₂ _
  exact this.eq_of_length (by simpa using h)
theorem block_must {s s' l o c} (h : run P s (blockItems l o c) = some s') : P.must s.ht <+: o := by
  induction l generalizing s with
  | nil =>
    obtain ⟨s1, a, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, a⟩ := Option.bind_eq_some_iff.mp a
    split at a; rotate_left; · cases a
    rename_i k; exact List.isPrefixOf_iff_prefix.mp k.2.2
  | cons t r ih => obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h; exact (apply_total P a).2 ▸ ih b
end Lane
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
variable {W E : Type} [DecidableEq W] {o : Ops W} {c : Cf W E}
/-- DUE: the coinbase starts with the outputs that the issuance rules fix. -/
theorem laneBuilt_payees (on : c.off = 0) {ch s} (h : (laneBuilt o c).Run ch s) : ∀ y r, y :: r <:+ ch → ∃ u b, (laneBuilt o c).Run r u ∧ c.dec y.1 = some b ∧
    ∃ x ∈ ((reads c).read y.1).2.getLast?, c.P.must u.ht <+: x.2.2.outs := by
  induction h with
  | nil => simp
  | @cons ch s y s' p a ih =>
    intro z r e
    rcases List.suffix_cons_iff.1 e with e | e
    · cases e
      obtain ⟨b, h1, h⟩ := bind_ok a; obtain ⟨_, h⟩ := need_ok on h; obtain ⟨_, h⟩ := need_ok on h
      obtain ⟨_, h⟩ := need_ok on h; obtain ⟨z, h4, h⟩ := bind_ok h; obtain ⟨t, h5, _⟩ := bind_ok h
      refine ⟨s, b, p, h1, (b.y, true, ⟨vO b.cb, b.y, b.extra, [], b.cb⟩), ?_, block_must ((ready_run h4).2.trans h5)⟩
      show _ ∈ (readB c y.1).2.getLast?
      simp [readB, h1]
    · exact ih z r e
theorem laneBuilt_paysFixed (on : c.off = 0) {ch s} (h : (laneBuilt o c).Run ch s) : (reads c).Due (fun r x => ∃ u, (laneBuilt o c).Run r u ∧
    c.P.must u.ht <+: x.2.2.outs) ch := fun y r e =>
  let ⟨u, _, a, _, x, f, g⟩ := laneBuilt_payees on h y r e; ⟨x, f, u, a, g⟩
def made (c : Cf W E) (x : (Nat × Bool × Sec E) × W × Int) : List (Nat × Nat) := ((idsX c x).filter (!isMint ·.2)).map fun m => (m.1, m.2.v)
theorem run_whole (on : c.off = 0) {ch s} (h : (laneBuilt o c).Run ch s) : ∀ y ∈ ch, ∀ x ∈ (reads c).secs y, whole c x = true := by
  induction h with
  | nil => nofun
  | cons _ a ih => exact List.forall_mem_cons.mpr ⟨(block_ok on a).elim fun _ A => A.ctx, ih⟩
/-- HELD -/
theorem laneBuilt_held (on : c.off = 0) (N : NoCol c.P) {ch s}
    (h : (laneBuilt o c).Run ch s) :
    (reads c).Held (made c) (val c) ch := by
  let all (l : List (LBlk W)) := l.flatMap (fun y => ((reads c).secs y).flatMap (idsX c))
  have oi : ∀ x : (Nat × Bool × Sec E) × W × Int, (item c x.1 x.2.1 x.2.2).outs = x.1.2.2.outs ∧ ((item c x.1 x.2.1 x.2.2).eff x.1.1).outs = x.1.2.2.outs :=
    fun x => by unfold item; split <;> simp [Item.outs, Item.eff, Tx.eff, Sec.tx]
  have key : (∃ g F, Inv c.P s g ∧ Led s g F ∧ F.Perm (all ch)) ∧ ∀ y r, y :: r <:+ ch → ∀ i ∈ (reads c).ins y, ∃ m ∈ all (y :: r), m.1 = i ∧ m.2.kind = 0 := by
    induction h with
    | nil => exact ⟨⟨[], [], inv0, ⟨.nil, nofun, nofun⟩, .refl _⟩, by simp⟩
    | @cons ch s y s' _ a ih =>
      obtain ⟨⟨g, F, I, L, p⟩, k⟩ := ih
      obtain ⟨b, A⟩ := block_ok on a
      obtain ⟨ord, pm, rn⟩ := A.run
      obtain ⟨g', F', I', L', p', k'⟩ := led_block N I L rn
      have e : (blockItems (txs c b y.2.1) b.cb b.extra).flatMap (itemIds c.P s.ht) = (secsOf c b y.2.1).flatMap (idsX c) := by
        simp only [blockItems, txs, secsOf, List.map_append, List.flatMap_append, List.flatMap_map, List.append_assoc, ← A.ht.1]
        congr 1
        induction y.2.1.zip b.tied with
        | nil => rfl
        | cons z r ih =>
          obtain ⟨h, _ | x⟩ := z
          · rw [List.flatMap_cons, ih]; simp [itemIds, Item.outs, Sec.tx, nil, idsOf]
          · rw [List.flatMap_cons, ih]; rfl
      have q : F'.Perm (all (y :: ch)) := p'.trans (by
        show List.Perm _ (((reads c).secs y).flatMap (idsX c) ++ _)
        rw [secs_eq A.dec]
        exact List.Perm.append (e ▸ ((pm.map _).append_right _).flatMap_right _) p)
      refine ⟨⟨g', F', I', L', q⟩, fun z r e i hi => ?_⟩
      rcases List.suffix_cons_iff.1 e with e | e
      · cases e
        obtain ⟨x, hx, hi⟩ := List.mem_flatMap.mp hi
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        rcases (sec_tx (secs_eq A.dec ▸ hx)).2 with u | ⟨_, _, u⟩
        · rw [u.2.2.1] at hj; cases hj
        · obtain ⟨m, m1, m2⟩ := k' _ (pm.symm.subset u) j hj; exact ⟨m, q.subset m1, m2⟩
      · exact k z r e i hi
  obtain ⟨⟨g, F, _, L, p⟩, k⟩ := key
  refine ⟨((p.map _).nodup L.nd).sublist ?_, fun y r e => ⟨fun i hi => ?_, fun x hx => ?_⟩⟩
  · simp only [all, List.map_flatMap]
    refine sub_flat fun y _ => ?_
    have : ∀ l : List ((Nat × Bool × Sec E) × W × Int), ((l.flatMap (made c)).map (·.1)).Sublist ((l.flatMap (idsX c)).map (·.1)) := fun l => by
      rw [List.map_flatMap, List.map_flatMap]; exact sub_flat fun x _ => by rw [made, List.map_map]; exact List.filter_sublist.map _
    exact this _
  · obtain ⟨m, m1, rfl, m3⟩ := k y r e i hi
    have vv : ∀ v, Val c.P m.1 v → val c m.1 = v := fun v a => (Classical.epsilon_spec ⟨_, a⟩).one N a
    obtain ⟨z, z1, u⟩ := List.mem_flatMap.mp m1; obtain ⟨x, x1, u⟩ := List.mem_flatMap.mp u
    obtain ⟨mu, a, b⟩ := List.mem_flatMap.mp u; obtain ⟨j, b1, b2⟩ := mem_ids.mp b
    rw [vv m.2.v ⟨mu, j, _, _, by simpa using b2, Option.mem_toList.mp a, (oi x).2 ▸ (oi x).1 ▸ b1, rfl⟩]
    exact List.mem_flatMap.mpr ⟨z, z1, List.mem_flatMap.mpr ⟨x, x1, List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨u, by simp [isMint, m3]⟩, rfl⟩⟩⟩
  · have d := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (run_whole on h y (e.subset (.head _)) x hx)).2
    have : (idsX c x).map (·.2) = x.1.2.2.outs := by
      unfold idsX itemIds at *; rw [(oi x).1] at *
      cases g : hMu c.P _ <;> simp only [g, Option.toList, List.flatMap_nil, List.flatMap_singleton] at d ⊢
      · exact (List.eq_nil_of_length_eq_zero d.symm).symm
      · exact ids_all d
    show _ = vO (x.1.2.2.outs.filter _)
    rw [← this, List.filter_map]; unfold made vO; rw [List.map_map, List.map_map]; rfl
#print axioms laneBuilt_held
#print axioms laneBuilt_paysFixed
end LedgerRules.ChainCircuits.TransparentLane
