import Refine.Gyre.Proof.LeadFile
import Refine.Gyre.Proof.LeadNote
import Refine.Gyre.Proof.ShadowDecode
/-! # coordinator.rs: tags, echoes and openings -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

/-- The places of the answers that have the form of tags. The other senders are named. -/
theorem sort_tags (hW : Words64) (hi : Mirrors c d) (hf : Firm O d) (a : Slice (U32 × Str)) (ha : Ans d (said a.val)) :
    Coordinator.relay_loop0 ⟨0#usize, Slice.len a⟩ c a (alloc.vec.Vec.new Usize) ⦃ c' kept =>
      Mirrors c' (d.name (((said a.val).filter fun x => ¬ d.Tags x.2).map (·.1))) ∧ Keeps c c' ∧
      Picks a kept.val ((said a.val).filter fun x => d.Tags x.2) ⦄ := by
  unfold Coordinator.relay_loop0
  have := links_max hW
  have sm := hf.small; have mn := hf.many; have bg := hf.big
  refine index_loop _ (fun k (x : Coordinator × alloc.vec.Vec Usize) =>
    Mirrors x.1 (d.name ((((said a.val).take k).filter fun x => ¬ d.Tags x.2).map (·.1))) ∧ Keeps c x.1 ∧
    Picks a x.2.val (((said a.val).take k).filter fun x => d.Tags x.2) ∧ x.2.val.length ≤ k) _ _ _ _ (by simp) ⟨hi, .refl _, .nil, le_rfl⟩ ?_ ?_
  · rintro k it it' ⟨y, o⟩ hk e ⟨h1, h2, h3, h4⟩
    have hk : k.val < a.val.length := by simpa using hk
    dsimp only at h1 h2 h3 h4
    simp only [Coordinator.relay_loop0.body, e, bind_tc_ok]
    have ne := (ha.2 _ (said_has a hk)).1
    have mem := hf.members.2 _ (ha.1.2 _ (List.mem_map_of_mem (said_has a hk)))
    have here : (said a.val)[k.val]? = some (a.val[k.val].1.val, bytes a.val[k.val].2.val) := by simp [said, hk]
    have ct : y.members.val.length = d.members.length := h1.count
    have room : o.val.length < Usize.max := by have := a.property; omega
    rw [said_succ a hk, List.filter_append, List.filter_append, List.map_append]
    refine spec_bind (slice_get a _ hk) ?_
    rintro ⟨p, b⟩ q
    rw [← q] at ne mem here ⊢
    dsimp only at ne mem here ⊢
    generalize List.map _ (List.filter _ (List.take _ _)) = L at h1 ⊢
    generalize List.filter _ (List.take _ _) = G at h3 ⊢
    have out (h : ¬ d.Tags (bytes b.val)) {s} (m : Mirrors s ((d.name L).name [p.val])) (kp : Keeps y s) :
        Mirrors s (d.name (L ++ ([(p.val, bytes b.val)].filter fun x => ¬ d.Tags x.2).map (·.1))) ∧ Keeps c s ∧
        Picks a o.val (G ++ [(p.val, bytes b.val)].filter fun x => d.Tags x.2) ∧ o.val.length ≤ k.val + 1 :=
      ⟨by rwa [List.filter_cons_of_pos (by exact decide_eq_true h), List.filter_nil, List.map_singleton, ← name_append], h2.trans kp,
        by rwa [List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact h), List.filter_nil, List.append_nil], Nat.le_succ_of_le h4⟩
    refine spec_bind (kind_byte b ne) fun x hx => ?_
    have t4 : x = message.TAGS ↔ (bytes b.val).head? = some 4 := by rw [hx]; unfold message.TAGS; rfl
    split <;> rename_i w
    swap
    · refine spec_bind (slice_get a _ hk) ?_
      rintro ⟨p', b'⟩ q'
      obtain rfl : p' = p := congrArg Prod.fst (q'.trans q.symm)
      exact spec_bind (name_spec h1 (hf.name _) p' mem) fun s ⟨m, kp⟩ => (spec_ok _).2 ⟨_, rfl, out (fun h => w (t4.2 h.1)) m kp⟩
    refine spec_bind (slice_get a _ hk) ?_
    rintro ⟨p', b'⟩ q'
    obtain rfl : b' = b := congrArg Prod.snd (q'.trans q.symm)
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have e6 : alloc.vec.Vec.len b' = i5 ↔ (bytes b'.val).length = 1 + 32 * (d.members.length - 1) := by
      rw [UScalar.eq_equiv, e5, e4, e3, bytes_length, vec_len_val, vec_len_val, ct]
    split <;> rename_i z
    · have tg : d.Tags (bytes b'.val) := ⟨t4.1 w, e6.1 z⟩
      refine spec_bind (vec_push _ _ room) fun o' h => (spec_ok _).2 ⟨_, rfl, ?_, h2, ?_, by simp [h]; omega⟩
      · rwa [List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact not_not.2 tg), List.filter_nil, List.map_nil, List.append_nil]
      · dsimp only
        rw [h, List.filter_cons_of_pos (by exact decide_eq_true tg)]
        exact List.rel_append h3 (.cons here .nil)
    · refine spec_bind (slice_get a _ hk) ?_
      rintro ⟨p'', b''⟩ q''
      obtain rfl : p'' = p := congrArg Prod.fst (q''.trans q.symm)
      exact spec_bind (name_spec h1 (hf.name _) p'' mem) fun s ⟨m, kp⟩ => (spec_ok _).2 ⟨_, rfl, out (fun h => z (e6.2 h.2)) m kp⟩
  · rintro it it' ⟨y, o⟩ e ⟨h1, h2, h3, -⟩
    simp only [Coordinator.relay_loop0.body, e, bind_tc_ok]
    rw [said_all] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3⟩
theorem relay_done (hW : Words64) (hA : Answers O) (hi : Mirrors c d) (ho : Open O d) (hm : d.mode ≠ .dealing) (hl : d.log.length < 2 ^ 57)
    (a : Slice (U32 × Str)) (ha : Ans d (said a.val)) (hk : leadKind d = kindOf c.stage) (kind : U8) (next : Stage)
    (then' : Party.Lead → Party.Lead) (ht : ∀ x, ∃ plan locked shown set, then' x =
      { x with view := if kind.val = 5 then O.view x.view 5 [] else x.view, plan, locked, shown, set })
    (hP : ∀ l v, (core c).At (node (then' { d.name l with vouched := v })) next) (hn : next ≠ .Dealing ∧ ¬ Summing next ∧
      ¬ (next = .EchoUse ∧ c.task.kind = .Sign)) :
    Coordinator.relay c a kind next ⦃ e c' => Done O (d.relay O (said a.val) kind.val then' (mode next)) e c' ⦄ := by
  unfold Coordinator.relay Party.Lead.relay
  have := links_max hW
  extract_lets i g d1
  refine spec_bind (sort_tags hW hi ho.toFirm a ha) ?_
  rintro ⟨c1, kept⟩ ⟨hi, k1, hp⟩
  change Mirrors c1 d1 at hi
  change Picks a kept.val g at hp
  have am : Among (g.map (·.1)) d1.members := ha.1.sub (List.filter_sublist.map _)
  have gm (x) (hx : x ∈ g) : x.1 ∈ d1.members ∧ x.2.head? = some 4 ∧ x.2.length = 1 + 32 * (d1.members.length - 1) :=
    ⟨am.2 _ (List.mem_map_of_mem hx), show d.Tags x.2 from of_decide_eq_true (List.mem_filter.1 hx).2⟩
  replace ho : Open O d1 := ho.name _
  replace hm : d1.mode ≠ .dealing := hm
  replace hl : d1.log.length < 2 ^ 57 := hl
  replace hk : leadKind d1 = kindOf c1.stage := by rw [k1.2]; exact hk
  replace hP : ∀ v, (core c1).At (node (then' { d1 with vouched := v })) next := by rw [k1.1]; exact hP _
  rw [← k1.task] at hn
  clear_value d1 g
  have hf := ho.toFirm
  have sm := hf.small; have mn := hf.many; have bg := hf.big; have ct := hi.count
  have kl := hp.length_eq
  have hT := hi.T
  change (if alloc.vec.Vec.len kept < c1.task.committee.t then _ else _) ⦃ _ ⦄
  split <;> rename_i w
  · rw [if_pos (by scalar_tac)]; exact fail_done hi hf
  rw [if_neg (by scalar_tac)]
  refine spec_bind (note_spec (g := g) hA hi hk a kept.deref (by rwa [deref_val]) _ _ fun x hx => by rw [(gm x hx).2.2]; simp) fun c2 ⟨k2, m2⟩ => ?_
  rw [List.map_congr_left (g := fun x => (x.1, d1.statement O (Party.zeros 64))) fun x hx => by rw [if_pos (gm x hx).2.1]] at m2
  change Mirrors c2 { d1 with vouched := (d1.log.length, g.map fun x => (x.1, d1.statement O (Party.zeros 64)), 0) } at m2
  have hP' := hP (d1.log.length, g.map fun x => (x.1, d1.statement O (Party.zeros 64)), 0)
  obtain ⟨plan, locked, shown, set, e⟩ := ht { d1 with vouched := (d1.log.length, g.map fun x => (x.1, d1.statement O (Party.zeros 64)), 0) }
  generalize then' _ = d3 at e hP' ⊢
  refine spec_bind (Pₘ := fun c3 => Keeps c1 c3 ∧ Mirrors c3 d3) ?_ fun c3 ⟨k3, m3⟩ => ?_
  · have e5 : kind = message.ECHOED ↔ kind.val = 5 := by rw [UScalar.eq_equiv]; unfold message.ECHOED; rfl
    split <;> rename_i z
    · simp only [lift, bind_tc_ok]
      refine spec_bind (hA.view _ _ _) fun v hv => (spec_ok _).2 ⟨k2, ?_⟩
      rw [e, if_pos (e5.1 z)]
      exact { m2 with view := by rw [hv, m2.view]; unfold message.ECHOED; rfl }
    · refine (spec_ok _).2 ⟨k2, ?_⟩
      rw [e, if_neg (mt e5.2 z)]
      exact { m2 with }
  have em : nats c3.members.val = d1.members := by rw [m3.members, e]
  have gl : g.length ≤ 128 := by have := am.length_le; rw [List.length_map] at this; omega
  unfold Coordinator.relay_loop1
  refine spec_bind (own_loop _ c3.members (d1.tagsFor g 1) (fun k it it' o hk e h => ?_) fun it it' o e => by
    simp [Coordinator.relay_loop1.body, e]) fun own eo => ?_
  · simp only [Coordinator.relay_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_get _ k hk) ?_
    rintro _ rfl
    exact spec_bind (put_tags_spec (c := c3) hW em hf _ a kept.deref (by rwa [deref_val]) _ _ (em ▸ nats_mem hk) gl (by simp)
      fun x hx => ⟨(gm x hx).1, (gm x hx).2.2.ge⟩) fun x hx => spec_bind (vec_push _ _ h) fun o' h => (spec_ok _).2 ⟨x, o', rfl, h, hx⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (send_spec m3 (by rw [e]; exact hl) hW _ _ _) ?_
  rintro ⟨_, c4⟩ ⟨rfl, m4, k4, s4⟩
  rw [byte_message, eo, em, ← byte_val_eq] at m4
  have t4 : c4.task = c1.task := (congrArg Core.task k4).trans k3.task
  refine ⟨trivial, m4, ?_, ?_⟩
  · have f3 : Firm O d3 := by rw [e]; exact { hf with senders := by dsimp only; rw [List.map_map]; exact am.mono hf.members.2 }
    refine f3.sends (by rw [e]; exact ho.side) (by rw [e]; exact ho.noGifts) (by rw [e]; exact ho.tested hm)
      (by have := hn.1; revert this; cases next <;> simp [mode]) (List.cons_ne_nil _ _) (.inr (by rw [e]; exact List.length_map _))
      (.inr (by rw [e]; exact ⟨rfl, List.length_map _, fun _ _ => Nat.zero_le _⟩)) (fun s => absurd (s4 ▸ s) hn.2.1) fun s => ?_
    exact absurd ⟨s4 ▸ s.1, t4 ▸ s.2⟩ hn.2.2
  · unfold Prog; rw [k4, k3.1, s4]; exact hP'
theorem enter_with (x y : Party.Lead) (k : Engine.Plan Fq) (h : node x = node y) : x.enter H E k =
    { x with plan := (y.enter H E k).plan, locked := (y.enter H E k).locked, shown := (y.enter H E k).shown, set := (y.enter H E k).set } := by
  have h1 := congrArg Node.task h; have h2 := congrArg Node.locked h; have h3 := congrArg Node.shown h; have h4 := congrArg Node.set h
  obtain ⟨⟩ := x; obtain ⟨⟩ := y
  simp only [node] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  cases k <;> simp only [Party.Lead.enter] <;> split_ifs <;> rfl
theorem node_enter {x y : Party.Lead} (k : Engine.Plan Fq) (h : node x = node y) : node (x.enter H E k) = node (y.enter H E k) := by
  rw [enter_with x y k h, enter_with y y k rfl]
  have h1 := congrArg Node.task h; have h2 := congrArg Node.idle h; have h3 := congrArg Node.tried h; have h4 := congrArg Node.sums h
  simp only [node] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
theorem echoes_done (hW : Words64) (hA : Answers O) {a} (h : Takes O c d a) (hs : c.stage = .EchoView ∨ c.stage = .EchoUse) {k}
    (hp : d.plan = .echo k) (hl : d.locked = false ↔ c.stage = .EchoView) (next : Stage) (hP : (core c).At (node (d.enter H E k)) next)
    (hn : mode next = .running ∧ ¬ Summing next ∧ ¬ (next = .EchoUse ∧ c.task.kind = .Sign)) :
    Coordinator.echoes c a next ⦃ e c' => Done O (let x := d.object O (said a.val)
      if x.Objected then x.askAnswers else if ¬ x.locked ∧ ∃ y ∈ said a.val, y.2 = [3] then x.vote
      else x.relay O (said a.val) 5 (fun d => { d with view := O.view d.view 5 [] }.enter H E k) .running) e c' ⦄ := by
  unfold Coordinator.echoes Coordinator.echoes_loop
  obtain ⟨hi, st, pr, rm⟩ := h
  refine spec_bind (index_loop _ (fun k (b : Bool) => b = true ↔ ∃ y ∈ (said a.val).take k, y.2 = [3])
    (fun b : Bool => b = true ↔ ∃ y ∈ said a.val, y.2 = [3]) _ _ _ (by simp) (by simp) ?_ ?_) fun b hb => ?_
  · rintro j it it' b hj e h
    have hj : j.val < a.val.length := by simpa using hj
    simp only [Coordinator.echoes_loop.body, e, bind_tc_ok]
    simp only [said_succ a hj, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← h]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
    have ne := (st.ans.2 _ (said_has a hj)).1
    refine spec_bind (slice_get a j hj) ?_
    rintro ⟨p, s⟩ q
    rw [← q] at ne ⊢
    change (if alloc.vec.Vec.len s = 1#usize then _ else _) ⦃ _ ⦄
    split <;> rename_i w
    · refine spec_bind (slice_get a j hj) ?_
      rintro ⟨p', s'⟩ q'
      obtain rfl : s' = s := congrArg Prod.snd (q'.trans q.symm)
      refine spec_bind (kind_byte s' ne) fun x hx => (spec_ok _).2 ⟨_, rfl, ?_⟩
      obtain ⟨y, e⟩ := List.length_eq_one_iff.1 (show (bytes s'.val).length = 1 by rw [bytes_length]; scalar_tac)
      rw [decide_eq_true_eq, hx, e, show byte message.COMPLAINT = 3 by unfold message.COMPLAINT; rfl]
      simp [*]
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have : bytes s.val ≠ [3] := fun e => w (by have := congrArg List.length e; rw [bytes_length] at this; scalar_tac)
      simp [*]
  · intro it it' b e h
    simp only [Coordinator.echoes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [said_all] at h⟩
  refine spec_bind (objections_spec hW hA hi st.toFirm a st.ans st.none) ?_
  rintro ⟨o, c1⟩ ⟨m1, k1, ob⟩
  obtain ⟨-, fl⟩ := st.toFirm.object st.ans st.none
  have op := st.toOpen.object st.ans st.none
  generalize d.object O (said a.val) = x at m1 ob fl op
  have nx := fl.node
  have ll : x.log.length < 2 ^ 57 := fl.length ▸ rm.log
  have md : x.mode = .running := by rw [← m1.mode, k1.2]; rcases hs with e | e <;> rw [e] <;> rfl
  have nd : x.mode ≠ .dealing := by rw [md]; nofun
  have lk : x.locked = d.locked := congrArg Node.locked nx
  have relay : Coordinator.relay c1 a message.ECHOED next ⦃ e c' => Done O
      (x.relay O (said a.val) 5 (fun d => { d with view := O.view d.view 5 [] }.enter H E k) .running) e c' ⦄ := by
    have e5 : message.ECHOED.val = 5 := by unfold message.ECHOED; rfl
    rw [← hn.1, ← e5]
    refine relay_done hW hA m1 op nd ll a (by rw [fl.rest]; exact st.ans) ?_ _ _ _ (fun y => ?_) (fun l v => ?_)
      ⟨fun e => (by have := hn.1; rw [e] at this; cases this), hn.2.1, k1.task ▸ hn.2.2⟩
    · rw [leadKind, md, show x.plan = .echo k from (congrArg Node.plan nx).trans hp, lk, k1.2]
      rcases hs with e | e
      · rw [hl.2 e, e]; rfl
      · rw [show d.locked = true from by_contra fun q => (by have := hl.1 (by simpa using q); rw [e] at this; cases this), e]; rfl
    · rw [if_pos e5, e5]; exact ⟨_, _, _, _, enter_with _ y k rfl⟩
    · rw [k1.1, node_enter (y := d) k (by exact nx)]; exact hP
  change (if o = true then _ else _) ⦃ _ ⦄
  dsimp only
  split <;> rename_i w
  · rw [if_pos (ob.1 w)]
    refine spec_mono (ask_answers_spec hW m1 op.toFirm ll) ?_
    rintro ⟨_, c2⟩ ⟨rfl, m2, k2, s2⟩
    refine ⟨trivial, m2, Firm.sends op.toFirm op.side op.noGifts (op.tested nd) nofun nofun (.inl rfl) (.inl op.tagged)
      (by rw [s2]; nofun) (fun q => by have := q.1; rw [s2] at this; cases this), ?_⟩
    have l2 : d.log.length = 2 := fl.length ▸ (ob.1 w).1
    have np : ¬ Past c := fun q => by have := st.locked q; omega
    unfold Prog at pr ⊢
    rw [k2, k1.1, s2, show node x.askAnswers.2 = node d from nx]
    rcases not_not.1 np with e | e | ⟨e, e'⟩
    · rcases hs with q | q <;> rw [e] at q <;> cases q
    · rcases hs with q | q <;> rw [e] at q <;> cases q
    · rw [e] at pr; exact .inl ⟨e', pr⟩
  rw [if_neg (mt ob.2 w)]
  split <;> rename_i z
  · rw [lead_stage_eq, bind_tc_ok, k1.2]
    split <;> rename_i q
    · rw [if_pos ⟨by rw [lk, hl.2 (of_decide_eq_true q)]; nofun, hb.1 z⟩]
      exact vote_done m1 op.toFirm op.side op.noGifts (op.tested nd) ll hW
    · rw [if_neg fun r => q (decide_eq_true (hl.1 (by simpa [lk] using r.1)))]; exact relay
  · rw [if_neg fun r => z (hb.2 r.2)]; exact relay
theorem decoded_spec (hW : Words64) (hi : Mirrors c d) (hf : Firm O d) (a : Slice (U32 × Str)) (ha : Ans d (said a.val)) (kind : U8)
    (n tags : Usize) (hn : n.val ≤ 2 ^ 20) (ht : tags.val ≤ 2 ^ 13) : Coordinator.decoded c a kind n tags ⦃ r c' =>
      match r, d.decoded decoder (said a.val) kind.val n.val tags.val with
      | none, none => Mirrors c' (d.formed (said a.val) kind.val n.val tags.val)
      | some r, some (g, d') => Mirrors c' d' ∧ Keeps c c' ∧ (∃ l, d' = d.name l) ∧ Vectors n.val r.1 r.2 g ∧ 2 * d.batch.f + 1 ≤ g.length ∧
          Among (g.map (·.1)) d.members ∧ ∀ x ∈ g, ∃ y ∈ said a.val, y.1 = x.1 ∧ y.2.head? = some (Party.byte kind.val) ∧
            y.2.length = 1 + Party.packedLen n.val + tags.val
      | _, _ => False ⦄ := by
  unfold Coordinator.decoded Coordinator.decoded_loop0 Party.Lead.decoded Party.Lead.formed
  have := links_max hW
  have bg := hf.big
  have al : a.val.length ≤ 128 := by have := ha.1.length_le; have := hf.small; simp only [said, List.length_map] at *; omega
  generalize hF : Party.Lead.vector kind.val n.val tags.val = F
  replace hF : (fun x : ℕ × Bytes => if x.2.head? = some (Party.byte kind.val) ∧ x.2.length = 1 + Party.packedLen n.val + tags.val then
    (Party.unpack x.2 1 n.val).map (x.1, ·) else none) = F := hF
  refine spec_bind (index_loop _ (fun k (s : Coordinator × alloc.vec.Vec U32 × alloc.vec.Vec field.Shares) =>
      Mirrors s.1 (d.name ((((said a.val).take k).filter fun x => F x = none).map (·.1))) ∧ Keeps c s.1 ∧
      Vectors n.val s.2.1 s.2.2 (((said a.val).take k).filterMap F) ∧ s.2.1.val.length ≤ k ∧ s.2.2.val.length ≤ k)
    (fun s : Coordinator × alloc.vec.Vec U32 × alloc.vec.Vec field.Shares =>
      Mirrors s.1 (d.name (((said a.val).filter fun x => F x = none).map (·.1))) ∧ Keeps c s.1 ∧
      Vectors n.val s.2.1 s.2.2 ((said a.val).filterMap F)) _ _ _ (by simp) ⟨hi, .refl _, ⟨rfl, .nil⟩, by simp, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨y, s, t⟩ hk e ⟨m0, k0, h1, h2, h3⟩
    have hk : k.val < a.val.length := by simpa using hk
    dsimp only at m0 k0 h1 h2 h3
    simp only [Coordinator.decoded_loop0.body, e, bind_tc_ok]
    have ne := (ha.2 _ (said_has a hk)).1
    have mem := hf.members.2 _ (ha.1.2 _ (List.mem_map_of_mem (said_has a hk)))
    rw [said_succ a hk, List.filterMap_append, List.filter_append, List.map_append]
    refine spec_bind (slice_get a _ hk) ?_
    rintro ⟨p, b⟩ q
    rw [← q] at ne mem ⊢
    dsimp only at ne mem ⊢
    generalize List.map _ (List.filter _ (List.take _ _)) = L at m0 ⊢
    have skip (h : F (p.val, bytes b.val) = none) : (do
        let (i, _) ← Slice.index_usize a k
        let z ← Coordinator.name y i
        ok (cont (it', z, s, t) : ControlFlow _ (Coordinator × alloc.vec.Vec U32 × alloc.vec.Vec field.Shares))) ⦃ r => ∃ s', r = cont (it', s') ∧
        Mirrors s'.1 (d.name (L ++ ([(p.val, bytes b.val)].filter fun x => F x = none).map (·.1))) ∧ Keeps c s'.1 ∧
        Vectors n.val s'.2.1 s'.2.2 (((said a.val).take k.val).filterMap F ++ [(p.val, bytes b.val)].filterMap F) ∧
        s'.2.1.val.length ≤ k.val + 1 ∧ s'.2.2.val.length ≤ k.val + 1 ⦄ := by
      refine spec_bind (slice_get a _ hk) ?_
      rintro ⟨p', b'⟩ q'
      obtain rfl : p' = p := congrArg Prod.fst (q'.trans q.symm)
      exact spec_bind (name_spec m0 (hf.name _) p' mem) fun z ⟨m, kp⟩ => (spec_ok _).2 ⟨_, rfl,
        by rwa [List.filter_cons_of_pos (by exact decide_eq_true h), List.filter_nil, List.map_singleton, ← name_append], k0.trans kp,
        by rwa [List.filterMap_cons_none h, List.filterMap_nil, List.append_nil], Nat.le_succ_of_le h2, Nat.le_succ_of_le h3⟩
    refine spec_bind (kind_byte b ne) fun x hx => ?_
    have t4 : x = kind ↔ (bytes b.val).head? = some (Party.byte kind.val) := by rw [hx, byte_val_eq]
    split <;> rename_i w
    swap; · exact skip (by rw [← hF]; exact if_neg fun h => w (t4.2 h.1))
    refine spec_bind (packed_len_spec n (by omega)) fun i2 e2 => ?_
    have : i2.val ≤ 2 ^ 23 := by rw [e2, Party.packedLen]; omega
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have e6 : alloc.vec.Vec.len b = i4 ↔ (bytes b.val).length = 1 + Party.packedLen n.val + tags.val := by
      rw [UScalar.eq_equiv, e4, e3, e2, bytes_length, vec_len_val]
    split <;> rename_i z
    swap; · exact skip (by rw [← hF]; exact if_neg fun h => z (e6.2 h.2))
    have eF : F (p.val, bytes b.val) = (Party.unpack (bytes b.val) 1 n.val).map (p.val, ·) := by rw [← hF]; exact if_pos ⟨t4.1 w, e6.1 z⟩
    refine spec_bind (unpack_spec _ _ n (by omega)) fun o ho => ?_
    rw [deref_val] at ho
    change Option.Rel _ o (Party.unpack (bytes b.val) 1 n.val) at ho
    generalize eu : Party.unpack (bytes b.val) 1 n.val = u at ho eF
    cases ho with
    | none => exact skip eF
    | @some v u hv =>
      refine spec_bind (slice_get a _ hk) ?_
      rintro ⟨p', b'⟩ q'
      obtain rfl : p' = p := congrArg Prod.fst (q'.trans q.symm)
      refine spec_bind (vec_push _ _ (by omega)) fun s' es => spec_bind (vec_push _ _ (by omega)) fun t' et =>
        (spec_ok _).2 ⟨_, rfl, ?_, k0, ⟨?_, ?_⟩, by simp [es]; omega, by simp [et]; omega⟩
      · rwa [List.filter_cons_of_neg (by rw [decide_eq_true_eq, eF]; nofun), List.filter_nil, List.map_nil, List.append_nil]
      · dsimp only; rw [List.filterMap_cons_some eF, List.map_append, h1.1, es, nats_append]; rfl
      · dsimp only; rw [List.filterMap_cons_some eF, et]
        exact List.rel_append h1.2 (.cons ⟨hv, (Party.unpack_some eu).1⟩ .nil)
  · rintro it it' ⟨y, s, t⟩ e ⟨h0, k0, h, -⟩
    simp only [Coordinator.decoded_loop0.body, e, bind_tc_ok]
    rw [said_all] at h0 h
    exact (spec_ok _).2 ⟨_, rfl, h0, k0, h⟩
  rintro ⟨c1, ps, vs⟩ ⟨m1, k1, hV⟩
  dsimp only at m1 k1 hV
  have ef : c1.shape.f.val = d.batch.f := m1.batch.f
  generalize List.map _ (List.filter (fun x => F x = none) _) = L at m1 ⊢
  generalize hl : (said a.val).filterMap F = l at hV
  have lm (x) (hx : x ∈ l) : ∃ y ∈ said a.val, y.1 = x.1 ∧ y.2.head? = some (Party.byte kind.val) ∧
      y.2.length = 1 + Party.packedLen n.val + tags.val := by
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (hl ▸ hx)
    rw [← hF] at e
    dsimp only at e
    split_ifs at e with c
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨y, hy, rfl, c⟩
  have ls : (l.map (·.1)).Sublist ((said a.val).map (·.1)) := by
    rw [← hl, ← hF]
    generalize said a.val = z
    induction z with
    | nil => exact .slnil
    | cons y z ih =>
      rw [List.filterMap_cons]
      split <;> rename_i e
      · exact ih.cons _
      · split_ifs at e
        obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 e
        exact ih.cons₂ _
  have am := ha.1.sub ls
  have pl : ps.val.length ≤ 128 := by
    have := ls.length_le; rw [hV.1] at this; simp only [nats_length, said, List.length_map] at this; omega
  refine spec_bind (decoder_spec (f := c1.shape.f) hV (hV.1 ▸ am.nodup) (fun p hp => ?_) (by rw [ef]; omega) (by omega) (by omega)) ?_
  · have := (hf.entry (hf.members.2 _ (am.2 p (hV.1 ▸ hp)))).2.2
    exact this.trans_lt (by decide)
  rintro r ⟨dc, rd⟩
  rw [ef] at dc rd
  generalize decoder d.batch.f n.val l = o at dc rd
  cases rd with
  | none => simp only [branch_none, from_residual_eq, bind_tc_ok]; exact (spec_ok _).2 m1
  | @some r g hg =>
    obtain ⟨good, vecs⟩ := r
    obtain ⟨g1, g2, -⟩ := dc.1 g rfl
    simp only [branch_some, bind_tc_ok]
    unfold Coordinator.decoded_loop1
    refine spec_bind (index_loop _ (fun k c' => Mirrors c' ((d.name L).name ((((said a.val).take k).map (·.1)).filter (· ∉ g.map (·.1)))) ∧ Keeps c c')
      (fun c' => Mirrors c' ((d.name L).name (((said a.val).map (·.1)).filter (· ∉ g.map (·.1)))) ∧ Keeps c c') _ _ _ (by simp) ⟨m1, k1⟩ ?_ ?_)
      fun c' ⟨m, k⟩ => (spec_ok _).2 ⟨m, k, ⟨_, name_append ..⟩, ⟨hg.1.symm, ?_⟩, g2, am.sub (g1.map _), fun x hx => lm x (g1.subset hx)⟩
    · rintro k it it' c' hk e ⟨m, kp⟩
      have hk : k.val < a.val.length := by simpa using hk
      simp only [Coordinator.decoded_loop1.body, e, bind_tc_ok]
      have mem := hf.members.2 _ (ha.1.2 _ (List.mem_map_of_mem (said_has a hk)))
      rw [said_succ a hk, List.map_append, List.filter_append]
      refine spec_bind (slice_get a _ hk) ?_
      rintro ⟨p, b⟩ q
      rw [← q] at mem ⊢
      refine spec_bind (place_absent _ p) fun i ⟨ei, _⟩ => ?_
      rw [deref_val, hg.1] at ei
      split <;> rename_i w
      · refine spec_bind (slice_get a _ hk) ?_
        rintro ⟨p', b'⟩ q'
        obtain rfl : p' = p := congrArg Prod.fst (q'.trans q.symm)
        refine spec_bind (name_spec m ((hf.name _).name _) p' mem) fun c2 ⟨m2, k2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, kp.trans k2⟩
        rwa [List.map_singleton, List.filter_cons_of_pos (by exact decide_eq_true (ei.1 (by scalar_tac))), List.filter_nil, ← name_append]
      · refine (spec_ok _).2 ⟨_, rfl, ?_, kp⟩
        rwa [List.map_singleton, List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact fun h => w (by have := ei.2 h; scalar_tac)),
          List.filter_nil, List.append_nil]
    · rintro it it' c' e h
      simp only [Coordinator.decoded_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [said_all] at h⟩
    · have len (x) (hx : x ∈ g) : x.2.length = n.val := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (g1.subset hx)
        exact (List.Forall₂.get hV.2 (hV.2.length_eq ▸ hi) hi).2
      exact List.forall₂_iff_get.2 ⟨hg.2.length_eq, fun i h1 h2 => ⟨List.Forall₂.get hg.2 h1 h2, len _ (List.get_mem _ _)⟩⟩
theorem take_filter_succ {α : Type} (l : List α) (x : α) (p : α → Bool) (f : ℕ) : ((l ++ [x]).filter p).take f =
    if ((l.filter p).take f).length < f ∧ p x then (l.filter p).take f ++ [x] else (l.filter p).take f := by
  rw [List.filter_append, List.take_append, List.length_take]
  by_cases h : p x
  · rw [List.filter_cons_of_pos h, List.filter_nil]
    split <;> rename_i q
    · rw [List.take_of_length_le (l := [x]) (by simp; omega)]
    · rw [show f - (l.filter p).length = 0 by simp only [h, and_true] at q; omega]; simp
  · rw [List.filter_cons_of_neg h, if_neg fun q => h q.2]; simp
theorem others_length {l : Party.Answers} (h : (l.map (·.1)).Nodup) (i : ℕ) : l.length ≤ (l.filter (·.1 ≠ i)).length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    by_cases e : x.1 = i
    · rw [List.filter_cons_of_neg (by simpa using e), (List.filter_eq_self (p := fun x : ℕ × Bytes => decide (x.1 ≠ i))).2 fun y hy =>
        decide_eq_true fun q => h1 (List.mem_map.2 ⟨y, hy, q.trans e.symm⟩)]; rfl
    · rw [List.filter_cons_of_pos (by simpa using e)]; exact Nat.succ_le_succ (ih h2)
/-- The vectors of `f` true senders other than the member. -/
theorem base_spec (hW : Words64) (v : alloc.vec.Vec U32) (a : Slice (U32 × Str)) (n f m l : Usize) (good : alloc.vec.Vec U32)
    (kept : alloc.vec.Vec Usize) {K} (hp : Picks a kept.val K) (hg : nats good.val = K.map (·.1)) (hm : m.val ≤ K.length) (hm' : m.val ≤ 128)
    (hl : l.val < v.val.length) (hn : n.val ≤ 2 ^ 20) (hK : ∀ x ∈ K, 1 + Party.packedLen n.val ≤ x.2.length) :
    Coordinator.open_loop1_loop0 ⟨0#usize, m⟩ v a n f good kept l (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U8) ⦃ s =>
      let base := ((K.take m.val).filter (·.1 ≠ v.val[l.val].val)).take f.val
      nats s.1.val = base.map (·.1) ∧ bytes s.2.val = base.flatMap (Party.cut ·.2 1 (Party.packedLen n.val)) ∧ s.1.val.length ≤ 128 ∧
        s.2.val.length ≤ 2 ^ 30 ⦄ := by
  unfold Coordinator.open_loop1_loop0
  have := links_max hW
  have pl : Party.packedLen n.val ≤ 2 ^ 23 := by rw [Party.packedLen]; omega
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × Str) => let base := ((K.take k).filter (·.1 ≠ v.val[l.val].val)).take f.val
      nats s.1.val = base.map (·.1) ∧ bytes s.2.val = base.flatMap (Party.cut ·.2 1 (Party.packedLen n.val)) ∧ s.1.val.length ≤ k ∧
        s.2.val.length ≤ k * 2 ^ 23) _ _ _ _ (by simp) ⟨by simp [nats], by simp, by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨s, t⟩ hk e ⟨h1, h2, h3, h4⟩
    have hk' : k.val < kept.val.length := by rw [hp.length_eq]; omega
    have hg' : k.val < good.val.length := by rw [← nats_length, hg, List.length_map]; omega
    obtain ⟨lt, mem, tk⟩ := hp.get hk'
    have eg : good.val[k.val].val = a.val[kept.val[k.val].val].1.val := by
      have := congrArg (fun z => (z.map (·.1)).getD k.val 0) tk
      rw [List.map_take, ← hg, List.map_append, List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (Nat.lt_succ_self _), ← List.getD_eq_getElem?_getD, nats_at _ hg'] at this
      rw [this]; simp [show k.val ≤ K.length by omega]
    have len := hK _ mem
    have sl : s.val.length = (((K.take k.val).filter (·.1 ≠ v.val[l.val].val)).take f.val).length := by
      rw [← nats_length, h1, List.length_map]
    dsimp only at h1 h2 h3 h4 len
    have h5 := h4.trans (Nat.mul_le_mul_right _ (Nat.le_succ k.val))
    simp only [Coordinator.open_loop1_loop0.body, e, bind_tc_ok]
    rw [tk, take_filter_succ, ← sl]
    split <;> rename_i w
    swap; · rw [if_neg fun q => w (by have := q.1; scalar_tac)]; exact (spec_ok _).2 ⟨_, rfl, h1, h2, Nat.le_succ_of_le h3, h5⟩
    refine spec_bind (vec_get _ k hg') ?_
    rintro _ rfl
    refine spec_bind (vec_get _ l hl) ?_
    rintro _ rfl
    split <;> rename_i z
    swap
    · rw [if_neg fun q => z (by simpa [UScalar.eq_equiv, ← eg] using q.2)]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, Nat.le_succ_of_le h3, h5⟩
    rw [if_pos ⟨by scalar_tac, by simpa [UScalar.eq_equiv, ← eg] using z⟩]
    refine spec_bind (vec_get _ k hg') ?_
    rintro _ rfl
    refine spec_bind (vec_push _ _ (by omega)) fun s' es => spec_bind (vec_get _ k hk') ?_
    rintro _ rfl
    refine spec_bind (slice_get a _ lt) ?_
    rintro ⟨p, b⟩ q
    rw [← q] at len eg ⊢
    rw [bytes_length] at len
    refine spec_bind (packed_len_spec n (by omega)) fun i5 e5 => ?_
    step as ⟨i6, e6⟩
    refine spec_bind (str_cut (a := 1) b _ i6 rfl (by rw [e6, e5]) len) fun x hx => ?_
    have lx : x.val.length ≤ 2 ^ 23 := by rw [← bytes_length, hx]; exact (List.length_take_le ..).trans pl
    refine spec_bind (Rust.extend_spec _ _ (by omega)) fun t' et => (spec_ok _).2 ⟨_, rfl, ?_, ?_, by simp [es]; omega, by simp [et]; omega⟩
    · dsimp only; rw [es, nats_append, h1, List.map_append, ← eg]; rfl
    · dsimp only; rw [et, bytes_append, h2, hx, List.flatMap_append]; simp
  · rintro it it' ⟨s, t⟩ e ⟨h1, h2, h3, h4⟩
    simp only [Coordinator.open_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3.trans hm', h4.trans (by omega)⟩
theorem open_spec (hW : Words64) (hA : Answers O) (hi : Mirrors c d) (ho : Open O d) (hm : d.mode ≠ .dealing) (a : Slice (U32 × Str))
    (ha : Ans d (said a.val)) (hk : leadKind d = kindOf c.stage) (n : Usize) (hn : n.val ≤ 2 ^ 20) : Coordinator.open c a n ⦃ r c' =>
      match r, d.opening O decoder (said a.val) n.val with
      | none, none => Mirrors c' (d.formed (said a.val) 5 n.val (32 * (d.members.length - 1)))
      | some r, some (o, own, d') => Mirrors c' d' ∧ Keeps c c' ∧ Holds r.1.val o ∧ o.length = n.val ∧ strings r.2 = own ∧ node d' = node d ∧
          Noting O d' own ∧ d'.log = d.log ∧ d'.mode = d.mode
      | _, _ => False ⦄ := by
  unfold Coordinator.open Party.Lead.opening
  have := links_max hW
  have hf := ho.toFirm
  have sm := hf.small; have mn := hf.many; have bg := hf.big; have ct := hi.count; have ef := hi.batch.f
  have pl : Party.packedLen n.val ≤ 2 ^ 23 := by rw [Party.packedLen]; omega
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e2 : i2.val = 32 * (d.members.length - 1) := by rw [e2, e1, vec_len_val, ct]
  refine spec_bind (decoded_spec hW hi hf a ha message.SHARES n i2 hn (by omega)) ?_
  rintro ⟨r, c1⟩ h
  rw [show message.SHARES.val = 5 by unfold message.SHARES; rfl, e2] at h
  generalize d.decoded decoder (said a.val) 5 n.val _ = o at h ⊢
  change (core.option.Option.Insts.CoreOpsTry_traitTry.branch r >>= _) ⦃ _ ⦄
  obtain _ | ⟨good, vecs⟩ := r <;> obtain _ | ⟨g, d1⟩ := o
  · simp only [branch_none, from_residual_eq, bind_tc_ok]; exact (spec_ok _).2 h
  · exact h.elim
  · exact h.elim
  obtain ⟨m1, k1, ⟨nl, rfl⟩, hV, g2, am, gm⟩ := h
  simp only [branch_some, bind_tc_ok, Option.map_some]
  unfold Coordinator.open_loop0
  refine spec_bind (pick_loop _ a (fun x => x.1 ∈ g.map (·.1)) id (fun k it it' o hk e h => ?_) fun it it' o e => by
    simp [Coordinator.open_loop0.body, e]) ?_
  · simp only [Coordinator.open_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_get a _ hk) ?_
    rintro ⟨p, b⟩ q
    rw [← q]
    refine spec_bind (place_in good p) fun i ei => ?_
    rw [← hV.1] at ei
    split <;> rename_i w
    · exact spec_bind (vec_push _ _ h) fun o' h => (spec_ok _).2 ⟨_, rfl, h.trans (if_pos (decide_eq_true (ei.1 w))).symm⟩
    · exact (spec_ok _).2 ⟨_, rfl, (if_neg (by rw [decide_eq_true_eq]; exact mt ei.2 w)).symm⟩
  rintro kept ⟨_, rfl, hp⟩
  generalize hK : (said a.val).filter (fun x => x.1 ∈ g.map (·.1)) = K at hp ⊢
  have aK : Among (K.map (·.1)) d.members := hK ▸ ha.1.sub (List.filter_sublist.map _)
  have eK : K.map (·.1) = g.map (·.1) := List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 h2.not_gt) aK.1 am.1
    ((List.perm_ext_iff_of_nodup aK.nodup am.nodup).2 fun i => ⟨fun h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      rw [← hK] at hx
      exact of_decide_eq_true (List.mem_filter.1 hx).2, fun h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      obtain ⟨y, hy, e, -⟩ := gm x hx
      exact List.mem_map.2 ⟨y, hK ▸ List.mem_filter.2 ⟨hy, decide_eq_true (e ▸ h)⟩, e⟩⟩)
  have Km (x) (hx : x ∈ K) : x.1 ∈ d.members ∧ x.2.head? = some 5 ∧ x.2.length = 1 + Party.packedLen n.val + 32 * (d.members.length - 1) := by
    obtain ⟨z, hz, e⟩ := List.mem_map.1 (eK ▸ List.mem_map_of_mem hx : x.1 ∈ g.map (·.1))
    obtain ⟨y, hy, e', h⟩ := gm z hz
    obtain rfl := List.inj_on_of_nodup_map ha.1.nodup hy (List.mem_filter.1 (hK ▸ hx)).1 (e'.trans e)
    exact ⟨aK.2 _ (List.mem_map_of_mem hx), h⟩
  have Kl : K.length = g.length := by simpa using congrArg List.length eK
  have gl : g.length ≤ 128 := by have := am.length_le; rw [List.length_map] at this; omega
  have em : nats c1.members.val = d.members := m1.members
  unfold Coordinator.open_loop1
  refine spec_bind (own_loop _ c1.members (fun l => let base := ((K.take (d.batch.f + 1)).filter (·.1 ≠ l)).take d.batch.f
      Party.putParties (base.map (·.1)) ++ base.flatMap (Party.cut ·.2 1 (Party.packedLen n.val)) ++ d.tagsFor K (1 + Party.packedLen n.val) l)
    (fun k it it' o hk e h => ?_) fun it it' o e => by simp [Coordinator.open_loop1.body, e]) fun own eo => ?_
  · simp only [Coordinator.open_loop1.body, e, bind_tc_ok]
    step as ⟨i5, e5⟩
    refine spec_bind (base_spec hW _ a n c.shape.f i5 k good kept hp (eK ▸ hV.1.symm) (by omega) (by omega) hk hn
      fun x hx => by rw [(Km x hx).2.2]; omega) ?_
    rintro ⟨base, shares⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    rw [e5, ef] at h1 h2
    refine spec_bind (put_parties_spec _ _ (by simp; omega)) fun o1 eo1 => ?_
    have l1 : o1.val.length = base.val.length + 1 := by rw [← bytes_length, eo1]; simp [Party.putParties]
    refine spec_bind (Rust.extend_spec _ _ (by rw [deref_val]; omega)) fun o2 eo2 => spec_bind (packed_len_spec n (by omega)) fun i6 e6 => ?_
    step as ⟨i7, e7⟩
    refine spec_bind (vec_get _ k hk) ?_
    rintro _ rfl
    refine spec_bind (put_tags_spec (c := c1) (g := K) hW em hf _ a kept.deref (by rwa [deref_val]) _ _ (em ▸ nats_mem hk) (by omega)
      (by rw [eo2, List.length_append, deref_val]; omega) fun x hx => ⟨(Km x hx).1, by rw [(Km x hx).2.2]; omega⟩)
      fun x hx => spec_bind (vec_push _ _ h) fun o' h => (spec_ok _).2 ⟨x, o', rfl, h, ?_⟩
    rw [hx, eo2, bytes_append, eo1, deref_val, deref_val, h1, h2, e7, e6]; rfl
  refine spec_bind (packed_len_spec n (by omega)) fun i5 e5 => ?_
  step as ⟨i6, e6⟩
  refine spec_bind (packed_len_spec n (by omega)) fun i7 e7 => ?_
  have : c.shape.f.val * i7.val ≤ 64 * 2 ^ 23 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  refine spec_bind (note_spec (g := K) hA m1 (k1.2 ▸ hk) a kept.deref (by rwa [deref_val]) i5 i9 fun x hx => by
    rw [(Km x hx).2.2]; omega) fun c2 ⟨k2, m2⟩ => ?_
  rw [List.map_congr_left (g := fun x => (x.1, d.statement O (O.digest 19 (Party.cut x.2 1 (Party.packedLen n.val))))) fun x hx => by
    rw [if_neg (by rw [(Km x hx).2.1]; decide), e5]; rfl, e9, e8, e7, e6, ef] at m2
  step as ⟨i10, e10⟩
  have lg : good.val.length = g.length := by rw [← nats_length, ← hV.1, List.length_map]
  step as ⟨s1, es1⟩
  have n1 : nats s1.val = (g.take (d.batch.f + 1)).map (·.1) := by
    rw [List.map_take, hV.1, es1, e10, ef]; simp [nats, List.slice, List.map_take]
  have a1 : Among ((g.take (d.batch.f + 1)).map (·.1)) d.members := am.sub ((List.take_sublist ..).map _)
  refine spec_bind (weights_spec s1 0#u32 (n1 ▸ a1.nodup) (fun p hp => (hf.entry (hf.members.2 _ (a1.2 p (n1 ▸ hp)))).2.2.trans_lt (by decide))
    (by decide) (by rw [← nats_length, n1]; simp; omega)) fun w hw => ?_
  rw [n1] at hw
  refine spec_bind (combine_through _ _ n _ 0 (g.map (·.2)) (by rwa [deref_val]) (by
    rw [deref_val, List.forall₂_map_right_iff]; exact hV.2.imp fun _ _ h => ⟨h.1, h.2.ge⟩) (by simp) (by omega)) fun v hv => ?_
  change Holds v.val (d.value g n.val) at hv
  have lv : (d.value g n.val).length = n.val := through_length ..
  rw [clone32, bind_tc_ok]
  refine spec_bind (packed_spec _ _ (by rwa [deref_val]) (by omega)) fun pk epk => spec_bind (hA.view _ _ _) fun y hy =>
    (spec_ok _).2 ⟨{ m2 with view := ?_ }, k1.trans k2, hv, lv, by rw [eo, em], rfl, ⟨{ hf.name nl with senders := ?_ }, ho.side, ho.noGifts,
      ho.tested hm, rfl, List.length_map _, fun b hb => ?_⟩, rfl, rfl⟩
  · rw [hy, m2.view, deref_val, epk]; unfold message.OPENED; rfl
  · dsimp only; rw [List.map_map]; exact aK.mono hf.members.2
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hb
    have := others_length (l := K.take (d.batch.f + 1)) (aK.sub ((List.take_sublist ..).map _)).nodup l
    generalize hb : ((K.take (d.batch.f + 1)).filter (·.1 ≠ l)).take d.batch.f = base
    have lb : base.length = d.batch.f := by rw [← hb, List.length_take]; rw [List.length_take] at this; omega
    have ls : (base.flatMap (Party.cut ·.2 1 (Party.packedLen n.val))).length = d.batch.f * Party.packedLen n.val := by
      rw [List.length_flatMap, List.map_congr_left (g := fun _ => Party.packedLen n.val) fun x hx => ?_, List.map_const', List.sum_replicate,
        lb, smul_eq_mul]
      have := (Km x (List.mem_of_mem_take (List.mem_filter.1 (List.mem_of_mem_take (hb ▸ hx))).1)).2.2
      rw [Party.cut, List.length_take, List.length_drop]; omega
    simp only [List.length_append, ls, Party.putParties, List.length_cons, List.length_map, lb]
    omega
end Refine.Gyre
