import Refine.Gyre.Proof.LeadAnswers
/-! # coordinator.rs: the dealings, and the answers to objections -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

theorem ite_fold {α : Type} (p q : Prop) [Decidable p] [Decidable q] (F X : α) :
    (if p then if q then F else X else X) = if p ∧ q then F else X := by by_cases p <;> by_cases q <;> simp [*]
theorem empties {T : Type} (i : core.clone.Clone T) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneallocvecVec i) (alloc.vec.Vec.new T) n ⦃ r => r.val = List.replicate n.val (alloc.vec.Vec.new T) ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n (by
    obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := (alloc.vec.Vec.new T).slice) nofun)
    simp [alloc.vec.CloneVec.clone, e, ← h])) fun _ h => h.1
def sumSize : Engine.Plan Fq → ℕ | .sum v _ => v.length | _ => 0
def firstStage (x : task.Task) : Stage := if x.kind = .Reshare then .EchoView else .Products
/-- The shadow `r.1` with `r.2` live circuits stands at the start of the program `P`. -/
def Shadows (x : task.Task) (m : Party.Task) (P : Engine.Plan Fq) (r : Option work.Work × Usize) : Prop :=
  r.2.val ≤ 64 ∧ r.2.val * roundSize x 0 = sumSize P ∧ sumSize P ≤ 2 ^ 23 ∧ ∀ (k : Core) (p : Node), k.task = x → k.shadow = r.1 →
    k.left.val = 0 → k.d.val = [] → k.Unused p → p.task = m → p.plan = P → p.sums = sumSize P → k.At p (firstStage x)
theorem shadows_of {x : task.Task} {m P After n w} {l : Usize} (hk : x.kind ≠ .Reshare) (hl : l.val ≤ 64) (h0 : w.taken.val = 0) (h1 : liveOf w = l.val)
    (h : ShadowAt x After (n + 1) 0 w P) (hE : ∀ (k : Core) (p : Node), k.task = x → p.task = m → ∀ w K, After w K → k.Ending p w K) :
    Shadows x m P (some w, l) := by
  obtain ⟨v, f, rfl, h2, h3, -⟩ := id h
  refine ⟨hl, by rw [sumSize, h2, h0, h1], h3, fun k p e1 e2 e3 e4 e5 e6 e7 e8 => ?_⟩
  rw [firstStage, if_neg hk]
  exact ⟨e5, e4, e1 ▸ hk, ⟨v, f, e7, e8.symm⟩, w, _, After, e2, by rw [e1, e3, e7]; exact h, hE k p e1 e6⟩
theorem shadow_made {x : task.Task} {m : Party.Task} (hx : TaskIs x m) (hv : m.Valid O) (n : ℕ) (B : Usize)
    (hB : B.val = if x.kind matches .Sign then m.fit n else 0) (h0 : ¬ (x.kind = .Sign ∧ B = 0#usize)) (o : Option work.Work) (l : Usize) (hl : l.val = 0) :
    (do let b1 ← core.cmp.PartialEq.ne.trait_default task.Kind.Insts.CoreCmpPartialEqKind x.kind task.Kind.Reshare
        if b1 then do
          let i4 ← task.Task.work_values x
          let zeros ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i4
          let w ← work.Work.new x B zeros.deref 0#usize
          let i5 ← if decide (kindIdx x.kind = kindIdx .Sign) then ok B else ok 1#usize
          ok (some w, i5)
        else ok (o, l)) ⦃ r => Shadows x m (m.program H E n 0 0) r ⦄ := by
  have ek := hx.kind
  rw [kind_ne, bind_tc_ok]
  have zs (i : Usize) : alloc.vec.from_elem core.clone.CloneU32 0#u32 i ⦃ r => r.val = List.replicate i.val 0#u32 ⦄ :=
    spec_mono (alloc.vec.from_elem_spec _ _ i (by rfl)) fun _ h => h.1
  rcases hk : x.kind with _ | _ | _ <;> rw [hk] at ek hB
  · rw [if_pos (by decide)]
    refine spec_bind (task_work_values_spec x m hx hv) fun i ei => spec_bind (zs i) fun z ez => ?_
    have tn : x.target = none := by
      have := hv.2.1; rw [ek, hx.target] at this
      cases h : x.target
      · rfl
      · rw [h] at this; exact absurd (this.1 rfl) nofun
    obtain rfl : B = 0#usize := UScalar.eq_of_val_eq hB
    have : i.val = 11544 := by rw [hk, Party.Task.values, ek] at ei; simp [kind] at ei; omega
    refine spec_bind (shadow_keygen x hk tn _ (by rw [deref_val, ez, this])) fun w ⟨w1, w2, w3⟩ => ?_
    rw [if_neg (by decide), bind_tc_ok]
    have : m.program H E n 0 0 = Engine.keygen E 0 := by unfold Party.Task.program; rw [ek]; rfl
    exact (spec_ok _).2 (this ▸ shadows_of (by rw [hk]; nofun) (by decide) w1 w2 w3 fun k p e1 _ w K h => by
      unfold Core.Ending; rw [e1, hk]; exact h)
  · rw [if_pos (by decide)]
    obtain ⟨-, -, s, s', e1, e2, e3⟩ := signing hx hv hk
    have hs := hv.2.2.2.2.2.2 ek
    have es : m.suite = suite x.form := by
      have := hx.wide
      unfold Party.Task.suite
      cases hf : x.form <;> rw [hf] at this <;> simp_all [suite]
    have hB : B.val = m.fit n := hB
    have b1 : B.val ≤ m.attempts := hB ▸ min_le_left ..
    have b0 : 1 ≤ B.val := Nat.pos_of_ne_zero fun e => h0 ⟨hk, UScalar.eq_of_val_eq e⟩
    refine spec_bind (task_work_values_spec x m hx hv) fun i ei => spec_bind (zs i) fun z ez => ?_
    have : i.val = m.attempts * (suite x.form).len := by rw [hk, Party.Task.values, ek, es] at ei; simp [kind] at ei; omega
    refine spec_bind (shadow_sign x hk s e1 s'.rho s'.t e3.1 (m.atOnce - 1) B ⟨b0, by omega⟩ _ _ (by rw [deref_val, ez])
      (this ▸ Nat.mul_le_mul_right _ b1)) fun w ⟨w1, w2, w3⟩ => ?_
    rw [if_pos (by decide), bind_tc_ok]
    have : m.program H E n 0 0 = Engine.sign (suite x.form) H (s'.rho, E s'.rho) s'.t 0 (m.atOnce - 1) B.val 0 := by
      unfold Party.Task.program; rw [ek, e2, es, hB]; rfl
    exact (spec_ok _).2 (this ▸ shadows_of (by rw [hk]; nofun) (by omega) w1 w2 w3 fun k p f1 f2 w K h => by
      unfold Core.Ending; rw [f1, hk, f2]; exact ⟨s', e2, B.val, by omega, h⟩)
  · rw [if_neg (by decide)]
    obtain ⟨t, et⟩ := Option.isSome_iff_exists.1 (hv.2.1.2 ek)
    have : m.program H E n 0 0 = .echo (.lock (.echo (.tell (t.all.flatMap (Party.gift t.f 0 0)) .stop))) := by
      unfold Party.Task.program; rw [ek, et]; cases m.sharing <;> rfl
    rw [this]
    refine (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; rw [hl, zero_mul]; rfl, Nat.zero_le _, fun k p e1 _ _ _ e5 _ e7 _ => ?_⟩
    rw [firstStage, if_pos hk]
    exact ⟨e5, .inl ⟨e1 ▸ hk, _, e7⟩⟩
theorem stage_made (x : task.Task) : (do let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq x.kind task.Kind.Reshare
                                         if b then ok Stage.EchoView else ok Stage.Products) = ok (firstStage x) := by
  rw [kind_eq, bind_tc_ok, firstStage]; cases x.kind <;> simp [kindIdx]
theorem first_flags {c' : Coordinator} (h : c'.stage = firstStage c'.task) : mode c'.stage = .running ∧ ¬ Asking c' ∧ ¬ Past c' := by
  unfold Asking Past firstStage at *
  split at h <;> simp [mode, *]
theorem Tidy.flags {S S' A L : Prop} (h : Tidy O d S False False) (hS : S' → S) (hA : ¬ A) (hL : ¬ L) : Tidy O d S' A L :=
  ⟨h.toFirm, fun m => let ⟨a, b, c, d, e, _, _, g⟩ := h.live m; ⟨a, b, c, d, fun s => e (hS s), fun x => absurd x hA, fun x => absurd x hL, g⟩⟩

theorem dealt_done (hW : Words64) (hA : Answers O) {a} (h : Takes O c d a) (hs : c.stage = .Dealing) :
    Coordinator.dealt c a ⦃ e c' => Done O (d.dealt O H E (said a.val)) e c' ⦄ := by
  unfold Coordinator.dealt
  have hmax := links_max hW
  have hf := h.starts.toFirm
  have hm : d.mode = .dealing := by rw [← h.is.mode, hs]; rfl
  obtain ⟨w1, w2, w3, w4, -⟩ := h.starts.stage.1 hm
  refine spec_bind (sort_dealers hW hA h.is hf a h.starts.ans) fun ⟨c1, ds, ps⟩ ⟨h1, k1, hp⟩ => ?_
  set g : Party.Answers := (said a.val).filter fun x => d.Dealt O x.1 x.2 with eg
  set d1 := d.name (((said a.val).filter fun x => ¬ d.Dealt O x.1 x.2).map (·.1)) with ed
  have f1 : Firm O d1 := hf.name _
  have ld : ds.val.length = g.length := by simpa using congrArg List.length hp.1
  have sub : (g.map (·.1)).Sublist ((said a.val).map (·.1)) := List.filter_sublist.map _
  have few : g.length ≤ 128 := by have := (h.starts.ans.1.sub sub).length_le; have := hf.small; simp at *; omega
  have eT : c1.task.committee.t.val = d.task.who.T := h1.T
  have big := hf.big
  have cnt := hf.count
  have hfew := hf.few
  have ef := hf.f
  have lL : c1.shape.listed.val.length = d.batch.listed.length := by rw [← show nats c1.shape.listed.val = d.batch.listed from h1.batch.listed, nats_length]
  show (if _ then _ else _) ⦃ _ ⦄
  split
  · rename_i q
    have q : g.length < d.task.who.T := by rw [← ld, ← eT]; simpa using q
    rw [show d.dealt O H E (said a.val) = d1.fail from if_pos (.inl q)]
    exact fail_done h1 f1
  rename_i q
  have q : d.task.who.T ≤ g.length := by rw [← ld, ← eT]; simpa using q
  refine spec_bind (task_attempts_with_spec _ d.task h1.task hf.valid _ _ (fun _ => by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega)) fun B eB => ?_
  set n := (d.batch.len - 16) * (g.length - d.batch.f) with en
  have eB : B.val = if c1.task.kind matches .Sign then d.task.fit n else 0 := by
    rw [eB, en, hf.len, ef]; cases c1.task.kind <;> simp [lL, ld]
  rw [kind_eq, bind_tc_ok, loop3_eq, loop4_eq, ite_fold]
  have ek : d.task.kind = kind c1.task.kind := h1.task.kind
  split
  · rename_i r
    have r1 : c1.task.kind = .Sign := by revert r; cases c1.task.kind <;> simp [kindIdx]
    rw [show d.dealt O H E (said a.val) = d1.fail from if_pos (.inr ⟨by show d.task.kind = _; rw [ek, r1]; rfl, by
      show d.task.fit n = 0; rw [r1, r.2] at eB; exact eB.symm⟩)]
    exact fail_done h1 f1
  rename_i r
  have r : ¬ (c1.task.kind = .Sign ∧ B = 0#usize) := fun e => r ⟨by rw [e.1]; rfl, e.2⟩
  set P := d.task.program H E n 0 0 with eP
  set d2 := dealers O d (said a.val) with e2
  have eq : d.dealt O H E (said a.val) = if (d2.round P).request.active.length ≤ 2 * d.batch.f then (d2.round P).fail else (d2.round P).send (2 :: (Party.putParties (g.map (·.1)) ++
      g.flatMap fun x => Party.cut x.2 1 (d.batch.headerLen + Party.sigBytes)))
      (g.map fun l => (g.flatMap fun x => d.parcel x.1 x.2 l.1) ++ (d2.round P).request.bytes) .running := by
    refine if_neg fun e => e.elim (fun e => absurd e (not_lt.2 q)) fun e => r ?_
    have e1 : c1.task.kind = .Sign := by have : d.task.kind = .sign := e.1; rw [ek] at this; revert this; cases c1.task.kind <;> simp [kind]
    exact ⟨e1, UScalar.eq_of_val_eq (by rw [eB, e1]; exact e.2)⟩
  rw [eq]
  have f2 : Firm O d2 := h.starts.dealers hm (by show _ ≤ (g.map _).length; rwa [List.length_map])
  step as ⟨y, ey⟩
  have by0 : bytes (alloc.slice.Slice.into_vec y).val = [2] := by rw [ey, byte_message]; unfold message.TEST; rfl
  have ly : (alloc.slice.Slice.into_vec y).val.length = 1 := by simpa using congrArg List.length by0
  refine spec_bind (put_parties_spec _ _ (by rw [deref_val]; omega)) fun r1 er1 => ?_
  rw [by0, deref_val, hp.1] at er1
  have lr : r1.val.length = 2 + g.length := by have := congrArg List.length er1; simp [Party.putParties] at this; omega
  refine spec_bind (empties _ _) fun own eo => ?_
  refine spec_bind (lead_gather_spec (d := d) hW hA h1.batch hf.sane a ds ps hp (fun x hx => ?_) few _ (by simp [ld])
    (by simpa [strings, w3] using (show strings c1.headers = d.headers from h1.headers))
    (by simpa [strings, w4] using (show strings c1.seals = d.seals from h1.seals)) r1 (by omega) own eo) fun ⟨hd, se, co, ow⟩ ⟨g1, g2, g3, g4, g5, g6⟩ => ?_
  · obtain ⟨x1, x2⟩ := List.mem_filter.1 hx
    exact ⟨hf.members.2 _ (h.starts.ans.1.2 _ (List.mem_map_of_mem x1)), (of_decide_eq_true x2).2.1⟩
  have hh := hf.sane.headerLen
  have bk := Nat.mul_le_mul few (show d.batch.headerLen + 4627 ≤ 21011 by omega)
  rw [er1] at g3
  refine spec_bind (tb_vec_from_read co 1#usize (by simp; omega)) fun s1 es1 => ?_
  have bs : bytes s1.val = Party.putParties (g.map (·.1)) ++ g.flatMap fun x => Party.cut x.2 1 (d.batch.headerLen + Party.sigBytes) := by
    rw [es1, bytes_drop, g3]; rfl
  have b0 : ((bytes s1.val).getD 0 0).val = g.length := by rw [bs]; simp [Party.putParties, Party.byte]; omega
  have ls : s1.val.length = 1 + g.length + g.length * (d.batch.headerLen + 4627) := by rw [es1]; simp; omega
  refine spec_bind (header_len_spec _ _ h1.batch hf.sane) fun i2 ei2 => ?_
  refine spec_bind (task_first_view_spec _ d.task h1.task _ d.batch h1.batch.sid s1 i2 ei2 (by omega) (by omega)
    (by rw [b0, ls]; nlinarith) hA) fun vw ev => ?_
  rw [b0, bs] at ev
  have pd : (core c1).Dealing (node d) := by have := h.prog; unfold Prog at this; rw [hs, ← k1.1] at this; exact this
  rw [← bind_assoc_eq]
  refine spec_bind (shadow_made h1.task hf.valid n B eB r c1.shadow c1.live pd.2.2.1) fun ⟨o, l⟩ hS => ?_
  obtain ⟨s1, s2, s3, s4⟩ : Shadows c1.task d.task P (o, l) := hS
  dsimp only at s1 s2 s4
  refine spec_bind (work_opens_spec c1.task 0#usize (by split <;> decide)) fun i4 e4 => ?_
  have e4 : i4.val = roundSize c1.task 0 := by rw [e4, roundSize]; cases c1.task.kind <;> rfl
  refine spec_bind (Usize.mul_spec (by rw [e4, s2]; omega)) fun i5 e5 => ?_
  have hP : ∀ v k, P = .sum v k → v.length ≤ 2 ^ 23 := fun v k e => by rw [e] at s3; exact s3
  have m2 : Mirrors { c1 with members := ds, headers := hd, seals := se, view := vw, shadow := o, live := l } d2 :=
    { h1 with members := hp.1, headers := g1, seals := g2, view := ev }
  refine spec_bind (new_round_spec m2 f2 i5 P (by rw [e5, e4, s2]; cases P <;> rfl) hP) fun c2 ⟨m3, k3⟩ => ?_
  have f3 := f2.round hP
  have la : c2.request.active.val.length = (d2.round P).request.active.length := by rw [← m3.request.1, nats_length]
  have e6 : c2.shape.f.val = d.batch.f := m3.batch.f
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i6 e6 => when_both (fun z => ?_) fun z => ?_
  · rw [if_pos (show (d2.round P).request.active.length ≤ 2 * d.batch.f by scalar_tac)]; exact fail_done m3 f3
  rw [if_neg (show ¬ (d2.round P).request.active.length ≤ 2 * d.batch.f by scalar_tac)]
  have l2 : d2.members.length = g.length := List.length_map _
  have lw : ow.val.length = g.length := by simpa [strings] using congrArg List.length g5
  refine spec_bind (requests_spec hW m3.request ⟨f3.active.length_le.trans f3.small, by
    have := f3.blocks.length_le; have := f3.small; simp [Party.upTo] at *; omega⟩ _ ow (by simp [lw, ld]) g6) fun ow2 go => ?_
  have go := go.done g5 (G := fun _ => (d2.round P).request.bytes) fun _ _ => rfl
  show (task.Kind.Insts.CoreCmpPartialEqKind.eq c2.task.kind _ >>= _) ⦃ _ ⦄
  rw [← bind_assoc_eq, stage_made, bind_tc_ok]
  refine spec_mono (send_spec m3 (by show d.log.length < _; omega) hW co ow2 _) fun ⟨e, c'⟩ ⟨t1, t2, t3, t4⟩ => ?_
  have tk : c'.task = c2.task := congrArg Core.task t3
  obtain ⟨u1, u2, u3⟩ := first_flags (c' := c') (by rw [t4, tk])
  rw [← t4, u1, g3, show strings ow2 = _ from go] at t2
  refine ⟨by rw [t1]; trivial, t2, (h.starts.dealt hm (by show _ ≤ (g.map _).length; rwa [List.length_map]) hP (List.cons_ne_nil _ _)
    (by rw [List.length_map, l2])).flags id u2 u3, ?_⟩
  unfold Prog
  rw [t3, k3.1, t4, k3.task]
  exact s4 _ _ rfl rfl pd.2.2.2.1 pd.2.2.2.2 pd.1 rfl rfl (by show (d2.round P).sums.length = _; cases P <;> simp [Party.Lead.round, sumSize])
theorem answered_done (hW : Words64) (hA : Answers O) {a} (h : Takes O c d a) (hs : c.stage = .Answers) :
    Coordinator.answered c a ⦃ e c' => Done O (d.answered (said a.val)) e c' ⦄ := by
  unfold Coordinator.answered
  have hmax := links_max hW
  have ho := h.starts.toOpen
  have hm : d.mode ≠ .dealing := by rw [← h.is.mode, hs]; nofun
  have lm := h.is.count
  refine spec_bind (empties _ _) fun fr e1 => spec_bind (empties _ _) fun se e2 => ?_
  refine spec_bind (collect_spec hW hA h.is ho a h.starts.ans fr se (by simp [lists, e1, lm, List.map_const', nats])
    (by simp [strings, e2, lm, List.map_const'])) fun ⟨c1, fr', se', whole⟩ ⟨h1, k1, g1, g2, g3⟩ => ?_
  obtain ⟨o1, o2⟩ := fold_missing d.objections (said a.val) d.objections ho
  set d1 := d.objections.foldl (missing d.objections (said a.val)) d with ed
  refine spec_bind (steady_spec h1 o1.toFirm) fun v ev => ?_
  set d2 : Party.Lead := { d1 with request := { d1.request with active := d1.steady } } with e2
  have f2 : Firm O d2 := { o1.toFirm with active := o1.toFirm.steady }
  have m2 : Mirrors { c1 with request := { c1.request with active := v } } d2 := { h1 with request := ⟨ev, h1.request.2⟩ }
  have ob : d2.objections = d.objections := by show d1.objections = _; rw [o2]
  have mb : d2.members = d.members := by show d1.members = _; rw [o2]
  have eq : d.answered (said a.val) = if (∃ y ∈ d2.objections, sealedBy d.objections (said a.val) y = none) ∨
      d2.present.length < d2.task.who.T ∨ d2.steady.length ≤ 2 * d2.batch.f then d2.fail else
      d2.send [12] (d2.members.map fun l => Party.putParties ((d2.objections.filter (·.1 = l)).map (·.2)) ++
        (d2.objections.filter (·.1 = l)).flatMap (fun y => (sealedBy d.objections (said a.val) y).getD []) ++ d2.request.bytes) .running := rfl
  rw [eq, ob, mb]
  have lv : v.val.length = d2.steady.length := by rw [← nats_length, ev]; rfl
  have big := f2.big
  split
  swap
  · rename_i q
    rw [if_pos (.inl (by by_contra z; push Not at z; exact q (g3.2 fun y hy => Option.isSome_iff_ne_none.2 (z y hy))))]
    exact fail_done m2 f2
  rename_i q
  have q := g3.1 q
  refine spec_bind (present_spec m2 f2) fun p ep => ?_
  have lp : p.val.length = d2.present.length := by rw [← nats_length, ep]
  have eT : c1.task.committee.t.val = d2.task.who.T := m2.T
  dsimp only
  split
  · rename_i r; rw [if_pos (.inr (.inl (by rw [← lp, ← eT]; simpa using r)))]; exact fail_done m2 f2
  rename_i r1
  have ef : c1.shape.f.val = d2.batch.f := m2.batch.f
  step as ⟨i5, e5⟩
  split
  · rename_i r; rw [if_pos (.inr (.inr (by rw [← lv, ← ef, ← e5]; simpa using r)))]; exact fail_done m2 f2
  rename_i r2
  have r2 : 2 * d2.batch.f < d2.steady.length := by rw [← lv, ← ef, ← e5]; simpa using r2
  rw [if_neg (by
    rintro (⟨y, hy, z⟩ | z | z)
    · have := q y hy; rw [z] at this; cases this
    · exact r1 (by rw [← lp, ← eT] at z; simpa using z)
    · omega)]
  obtain ⟨-, n2, -⟩ := ho.toFirm.codes
  have few := ho.toFirm.small
  refine spec_bind (pass_on hW v c1.request.blocks (m := d2.request) m2.request ⟨f2.active.length_le.trans f2.small, by
    have := f2.blocks.length_le; have := f2.small; simp [Party.upTo] at *; omega⟩ fr' se' _ (M := d.members)
    (by rw [← mb]; simpa using m2.count) few g1 g2 fun l => ⟨?_, ?_⟩) fun own eo => ?_
  · rw [List.length_map]; exact (List.length_filter_le _ _).trans (by omega)
  · have z (L : List (ℕ × ℕ)) : (L.flatMap fun y => (sealedBy d.objections (said a.val) y).getD []).length ≤ L.length * 1600 := by
      induction L with
      | nil => simp
      | cons y L ih =>
        have : ((sealedBy d.objections (said a.val) y).getD []).length ≤ 1600 := by
          unfold sealedBy; cases List.find? _ _ <;> simp [Party.cut]
        rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
    have := List.length_filter_le (fun y : ℕ × ℕ => decide (y.1 = l)) d.objections
    exact (z _).trans (by omega)
  have eo : strings own = d.members.map fun l => Party.putParties ((d.objections.filter (·.1 = l)).map (·.2)) ++
      (d.objections.filter (·.1 = l)).flatMap (fun y => (sealedBy d.objections (said a.val) y).getD []) ++ d2.request.bytes := by
    rw [eo]; refine List.map_congr_left fun l _ => ?_
    rw [List.filter_congr (q := fun y => decide (y.1 = l)) fun y hy => by simp [q y hy]]
  rw [← bind_assoc_eq, stage_made, bind_tc_ok]
  step as ⟨y, ey⟩
  have by0 : bytes (alloc.slice.Slice.into_vec y).val = [12] := by rw [ey, byte_message]; unfold message.ANSWERED; rfl
  have ll : d2.log.length < 2 ^ 57 := by show d1.log.length < _; rw [o2]; exact h.room.log
  refine spec_mono (send_spec m2 ll hW _ own _) fun ⟨e, c'⟩ ⟨t1, t2, t3, t4⟩ => ?_
  dsimp only at t1 t2 t3 t4
  have tk : c'.task = c1.task := congrArg Core.task t3
  obtain ⟨u1, u2, u3⟩ := first_flags (c' := c') (by rw [t4, tk])
  rw [← t4, u1, by0, eo] at t2
  refine ⟨by rw [t1]; trivial, t2, (f2.sends (common := [12]) (mode := .running) (S := True) (A := False) (L := False) o1.side o1.noGifts (o1.tested (by rw [o2]; exact hm)) nofun nofun
    (.inr (by rw [List.length_map, mb])) (.inl o1.tagged) (fun _ => r2) nofun).flags (fun _ => trivial) u2 u3, ?_⟩
  have pr : (core c).Answers (node d) := by have := h.prog; unfold Prog at this; rw [hs] at this; exact this
  have nd : node d1 = node d := by rw [o2]; rfl
  show (core c').At (node d1) c'.stage
  rw [t3, show core { c1 with request := { c1.request with active := v } } = core c from k1.1, t4, nd, k1.task, firstStage]
  rcases pr with ⟨p1, p2⟩ | p1
  · rw [if_pos (show c.task.kind = _ from p1)]; exact p2
  · rw [if_neg (show ¬ c.task.kind = _ from p1.2.2.1)]; exact p1
end Refine.Gyre
