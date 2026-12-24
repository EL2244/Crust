import Refine.Nunatak.Proof.Party.Defs
/-! # The marks on nonces and attempts, the steps of a session, and the searches -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

/-! ## Roles, names and comparisons -/

theorem roles_eq (r s : nunatak.Roles) : nunatak.Roles.Insts.CoreCmpPartialEqRoles.eq r s = ok (decide (r = s)) := by
  unfold nunatak.Roles.Insts.CoreCmpPartialEqRoles.eq
  cases r; cases s
  split_ifs <;> simp_all
theorem roles_ne (r s : nunatak.Roles) :
    core.cmp.PartialEq.ne.trait_default nunatak.Roles.Insts.CoreCmpPartialEqRoles r s = ok (decide (r ≠ s)) := by
  show core.cmp.PartialEq.ne.default nunatak.Roles.Insts.CoreCmpPartialEqRoles.eq r s = _
  simp [core.cmp.PartialEq.ne.default, roles_eq]
theorem valid_eq (r : nunatak.Roles) : nunatak.Roles.valid r = ok (decide (Valid r)) := by
  unfold nunatak.Roles.valid Valid
  have e : (3#usize).val = 3 := rfl
  simp only [UScalar.lt_equiv, e]
  split_ifs <;> simp_all
  rw [Bool.eq_iff_iff]; simp [bne_iff_ne, UScalar.eq_equiv]
@[step] theorem valid_spec (r : nunatak.Roles) : nunatak.Roles.valid r ⦃ b => b = true ↔ Valid r ⦄ := by
  rw [valid_eq]; simp
@[step] theorem equal_spec (a b : Slice U8) : nunatak.engine.equal a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold nunatak.engine.equal nunatak.engine.equal_loop
  by_cases h : a.val.length = b.val.length
  swap
  · simp only
    rw [if_pos (by simp [bne_iff_ne, UScalar.eq_equiv, h])]
    exact (WP.spec_ok _).2 ⟨by simp, fun e => absurd (congrArg _ e) h⟩
  simp only
  rw [if_neg (by simp [bne_iff_ne, UScalar.eq_equiv, h])]
  have key := index_loop (fun x : Span × U8 => nunatak.engine.equal_loop.body a b x.1 x.2)
    (fun i d => d.val = 0 ↔ ∀ j < i, a.val[j]! = b.val[j]!) (fun d => d.val = 0 ↔ ∀ j < a.val.length, a.val[j]! = b.val[j]!)
    0#usize a.len 0#u8 (by simp) (by simp) ?_ ?_
  · step with key as ⟨d, hd⟩
    rw [decide_eq_true_iff, UScalar.eq_equiv, show (0#u8).val = 0 from rfl, hd]
    refine ⟨fun h' => List.ext_getElem h fun j h1 h2 => ?_, fun h' j _ => by rw [h']⟩
    have := h' j h1
    rwa [getElem!_pos b.val j h2, getElem!_pos a.val j h1] at this
  · intro i it it' d hi en hd
    have hi : i.val < a.val.length := by simpa using hi
    simp only [nunatak.engine.equal_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, UScalar.val_or, Nat.or_eq_zero_iff, hd, hz, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right,
      ← UScalar.eq_equiv, hx, hy, getElem!_pos _ i.val (by omega), getElem!_pos _ i.val (by omega)]
  · intro it it' d en hd
    simp only [nunatak.engine.equal_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hd⟩
theorem equal_eq (a b : Slice U8) : nunatak.engine.equal a b = ok (decide (a.val = b.val)) := by
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (equal_spec a b)
  rw [e]; congr 1; rw [Bool.eq_iff_iff, hr]; simp
theorem oldName_inj {a b : nunatak.engine.OldNonce} : oldName a = oldName b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  cases a; cases b
  simp only [oldName, Prod.mk.injEq, bytes_inj, ← UScalar.eq_equiv] at h
  obtain ⟨h1, rfl⟩ := h
  congr 1; exact (Std.Array.eq_iff _ _).2 h1
theorem same_nonce_eq (a b : nunatak.engine.OldNonce) : nunatak.party.same_nonce a b = ok (decide (a = b)) := by
  unfold nunatak.party.same_nonce
  simp only [Std.lift, bind_tc_ok, equal_eq, Array.val_to_slice, ← oldName_inj, oldName, Prod.mk.injEq, bytes_inj,
    ← UScalar.eq_equiv]
  split_ifs <;> simp_all
@[step] theorem same_nonce_spec (a b : nunatak.engine.OldNonce) :
    nunatak.party.same_nonce a b ⦃ r => r = true ↔ a = b ⦄ := by rw [same_nonce_eq]; simp

/-! ## Marks as notes -/

/-- The note n holds the party's marks. -/
abbrev Marked (x : nunatak.party.Party) (n : Note) : Prop := marks x = (n.batches, n.nonces, n.attempts)
theorem marked_noteOf (x : nunatak.party.Party) : Marked x (noteOf x) := rfl
def nonceNote (m : nunatak.party.NonceMark) : NonceNote := ⟨oldName m.name, m.roles, m.spent, m.busy⟩
def attemptNote (t : nunatak.party.AttemptMark) : AttemptNote := ⟨t.batch.val, t.number.val, t.nonce.val, t.used⟩
theorem marked_iff {x : nunatak.party.Party} {n : Note} : Marked x n ↔
    n.batches = x.batches.val.map (fun b => (bytes b.sid.val, b.roles)) ∧ n.nonces = x.nonces.val.map nonceNote ∧
    n.attempts = x.attempts.val.map attemptNote := by
  simp only [Marked, marks, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩, fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
section
variable {x : nunatak.party.Party} {n : Note} (hm : Marked x n)
include hm
theorem Marked.lengths : n.batches.length = x.batches.val.length ∧ n.nonces.length = x.nonces.val.length ∧
    n.attempts.length = x.attempts.val.length := by
  obtain ⟨a, b, c⟩ := marked_iff.1 hm; simp [a, b, c]
theorem Marked.attempt {t : ℕ} {m} (h : x.attempts.val[t]? = some m) : n.attempts[t]! = attemptNote m := by
  rw [(marked_iff.1 hm).2.2, List.getElem!_eq_getElem?_getD, List.getElem?_map, h]; rfl
theorem Marked.attempt? (t : ℕ) : n.attempts[t]? = (x.attempts.val[t]?).map attemptNote := by
  rw [(marked_iff.1 hm).2.2, List.getElem?_map]
theorem Marked.nonce? (k : ℕ) : n.nonces[k]? = (x.nonces.val[k]?).map nonceNote := by
  rw [(marked_iff.1 hm).2.1, List.getElem?_map]
theorem Marked.nonceAt (t : ℕ) : n.attempts[t]!.nonce = nonceAt x t := by
  unfold Refine.Nunatak.nonceAt
  rcases e : x.attempts.val[t]? with _ | m
  · rw [List.getElem!_eq_getElem?_getD, hm.attempt?, e]; rfl
  · rw [hm.attempt e]; rfl
theorem Marked.id {t : ℕ} {m b} (h : x.attempts.val[t]? = some m) (hb : x.batches.val[m.batch.val]? = some b) :
    n.id t = (bytes b.sid.val, m.number.val) ∧ n.roles t = some b.roles := by
  unfold Note.id Note.roles
  rw [hm.attempt h, (marked_iff.1 hm).1, List.getElem?_map]
  simp [attemptNote, hb]
theorem Marked.mark {t : ℕ} {m k} (h : x.attempts.val[t]? = some m) (hk : x.nonces.val[m.nonce.val]? = some k) :
    n.spent t = k.spent ∧ n.busy t = k.busy := by
  unfold Note.spent Note.busy
  rw [hm.attempt h, hm.nonce?]
  simp [attemptNote, hk, nonceNote]
/-- A change of one nonce's marks. -/
theorem Marked.modify {x' : nunatak.party.Party} {k : ℕ} {f : nunatak.party.NonceMark → nunatak.party.NonceMark}
    {g : NonceNote → NonceNote} (hf : ∀ m, nonceNote (f m) = g (nonceNote m)) (e : x'.nonces.val = x.nonces.val.modify k f)
    (eb : x'.batches = x.batches) (ea : x'.attempts = x.attempts) : Marked x' { n with nonces := n.nonces.modify k g } := by
  obtain ⟨a, b, c⟩ := marked_iff.1 hm
  refine marked_iff.2 ⟨by rw [eb]; exact a, ?_, by rw [ea]; exact c⟩
  simp only [b, e]
  exact List.ext_getElem? fun j => by
    simp only [List.getElem?_modify, List.getElem?_map]; cases x.nonces.val[j]? <;> split_ifs <;> simp [hf]
/-- An attempt is marked used. -/
theorem Marked.use {x' : nunatak.party.Party} {t : ℕ}
    (e : x'.attempts.val = x.attempts.val.modify t ({ · with used := true }))
    (eb : x'.batches = x.batches) (en : x'.nonces = x.nonces) :
    Marked x' { n with attempts := n.attempts.modify t ({ · with used := true }) } := by
  obtain ⟨a, b, c⟩ := marked_iff.1 hm
  refine marked_iff.2 ⟨by rw [eb]; exact a, by rw [en]; exact b, ?_⟩
  simp only [c, e]
  exact List.ext_getElem? fun j => by
    simp only [List.getElem?_modify, List.getElem?_map]; cases x.attempts.val[j]? <;> split_ifs <;> simp [attemptNote]
end
theorem set_eq_modify {α : Type} (l : List α) (k : ℕ) (h : k < l.length) (f : α → α) : l.set k (f l[k]) = l.modify k f := by
  rw [List.modify_eq_set_getElem?, List.getElem?_eq_getElem h]; rfl
/-- A write to one entry of a vector. -/
theorem vec_change {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ y back =>
      y = v.val[i.val] ∧ ∀ f : α → α, (back (f y)).val = v.val.modify i.val f ⦄ := by
  step as ⟨y, back, e1, e2⟩
  exact ⟨e1, fun f => by rw [e2, e1, alloc.vec.Vec.set_val_eq, set_eq_modify]⟩

/-! ## The session's steps -/

@[step] theorem in_flight_spec (steps : Slice nunatak.party.Step) :
    nunatak.party.in_flight steps ⦃ v => v.val = steps.val.map fun s => decide (Step.attempt s ≠ none) ⦄ := by
  unfold nunatak.party.in_flight nunatak.party.in_flight_loop
  refine index_loop (fun x : Span × alloc.vec.Vec Bool => nunatak.party.in_flight_loop.body steps x.1 x.2)
    (fun i v => v.val = (steps.val.take i).map fun s => decide (Step.attempt s ≠ none)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi en hv
    have hi : i.val < steps.val.length := by simpa using hi
    have hl : v.val.length < Usize.max := by have := steps.property; simp [hv]; omega
    simp only [nunatak.party.in_flight_loop.body, en, bind_tc_ok]
    step as ⟨s, hs⟩
    rw [List.take_succ_eq_append_getElem hi, ← hs]
    cases s <;> (simp only; step as ⟨w, hw⟩; exact ⟨_, rfl, by simp [hw, hv, Step.attempt]⟩)
  · intro it it' v en hv
    simp only [nunatak.party.in_flight_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hv⟩

@[step] theorem idle_spec (steps : Slice nunatak.party.Step) :
    nunatak.party.idle steps ⦃ b => b = true ↔ ∀ s ∈ steps.val, Step.attempt s = none ⦄ := by
  unfold nunatak.party.idle nunatak.party.idle_loop
  step as ⟨due, hd⟩
  refine WP.spec_mono (all_loop _ (fun j => due.val[j]! = false) _ _ true (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' x _ hi en
    have hi : i.val < due.val.length := by simpa using hi
    simp only [nunatak.party.idle_loop.body, en, bind_tc_ok]
    step as ⟨b, hb⟩
    exact ⟨_, rfl, by rw [getElem!_pos due.val _ hi, ← hb]; simp⟩
  · intro it it' x en
    simp [nunatak.party.idle_loop.body, en]
  · rw [hr]
    refine ⟨fun ⟨_, g⟩ s hs => ?_, fun g => ⟨rfl, fun j _ hj => ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      simpa [hd, hj] using g j (by simp) (by simpa [hd] using hj)
    · have hj : j < steps.val.length := by simpa [hd] using hj
      simpa [hd, hj] using g _ (List.getElem_mem hj)
@[step] theorem answers_all_iff (steps : Slice nunatak.party.Step) (items : Slice nunatak.party.Item) :
    nunatak.party.answers_all steps items ⦃ b => b = true ↔ (items.val.map (·.pos.val)).Nodup ∧
      ∀ pos, pos ∈ items.val.map (·.pos.val) ↔ ∃ s ∈ steps.val[pos]?, Step.attempt s ≠ none ⦄ := by
  unfold nunatak.party.answers_all nunatak.party.answers_all_loop0 nunatak.party.answers_all_loop1
  step as ⟨due, hd⟩
  step as ⟨t0, h0⟩
  have ld : due.val.length = steps.val.length := by simp [hd]
  have dd : ∀ j, (j < due.val.length ∧ due.val[j]! = true) ↔ ∃ s ∈ steps.val[j]?, Step.attempt s ≠ none := by
    intro j
    by_cases hj : j < steps.val.length
    · simp [hd, hj]
    · simp [ld, hj]
  set ps := items.val.map (·.pos.val) with hps
  have key := index_loop (fun x : Span × alloc.vec.Vec Bool × Bool =>
      nunatak.party.answers_all_loop0.body items due x.1 x.2.1 x.2.2)
    (fun i y => y.1.val.length = due.val.length ∧
      (∀ j < due.val.length, y.1.val[j]! = true ↔ j ∈ ps.take i ∧ due.val[j]! = true) ∧
      (y.2 = true ↔ (ps.take i).Nodup ∧ ∀ j ∈ ps.take i, j < due.val.length ∧ due.val[j]! = true))
    (fun y => y.1.val.length = due.val.length ∧
      (∀ j < due.val.length, y.1.val[j]! = true ↔ j ∈ ps ∧ due.val[j]! = true) ∧
      (y.2 = true ↔ ps.Nodup ∧ ∀ j ∈ ps, j < due.val.length ∧ due.val[j]! = true))
    0#usize items.len (t0, true) (by simp) (by simp [h0, ld]) ?_ ?_
  · step with key as ⟨taken, all, k1, k2, k3⟩
    refine WP.spec_mono (all_loop _ (fun j => due.val[j]! = true → taken.val[j]! = true) _ _ all (by simp) ?_ ?_) ?_
    · intro i it it' x _ hi en
      have hi : i.val < due.val.length := by simpa using hi
      simp only [nunatak.party.answers_all_loop1.body, en, bind_tc_ok]
      step as ⟨b, hb⟩
      step as ⟨b1, hb1⟩
      refine ⟨_, rfl, ?_⟩
      rw [getElem!_pos due.val _ hi, getElem!_pos taken.val _ (by omega), ← hb, ← hb1]
      cases b <;> cases b1 <;> simp
    · intro it it' x en
      simp [nunatak.party.answers_all_loop1.body, en]
    · intro r hr
      rw [hr, k3]
      simp only [← dd]
      refine ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun j => ⟨b j, fun ⟨u, v⟩ => ((k2 j u).1 (c j (by simp) (by simpa using u) v)).1⟩⟩,
        fun ⟨a, b⟩ => ⟨⟨a, fun j h => (b j).1 h⟩, fun j _ u v => ?_⟩⟩
      have u : j < due.val.length := by simpa using u
      exact (k2 j u).2 ⟨(b j).2 ⟨u, v⟩, v⟩
  · rintro i it it' ⟨taken, all⟩ hi en ⟨k1, k2, k3⟩
    have hi : i.val < items.val.length := by simpa using hi
    simp only [nunatak.party.answers_all_loop0.body, en, bind_tc_ok] at k1 k2 k3 ⊢
    step as ⟨y, hy⟩
    have e : ps.take (i.val + 1) = ps.take i.val ++ [y.pos.val] := by
      rw [List.take_succ_eq_append_getElem (by simpa [hps] using hi)]; simp [hps, hy]
    have fr : (if y.pos < due.len then do
          let b ← due.index_usize y.pos
          let b1 : Bool ← if b then do
              let b2 ← taken.index_usize y.pos
              ok (decide (¬ b2)) else ok false
          ok (it', b1) else ok (it', false) : Result (core.ops.range.Range Usize × Bool)) ⦃ r => r.1 = it' ∧
        (r.2 = true ↔ y.pos.val < due.val.length ∧ due.val[y.pos.val]! = true ∧ ¬ taken.val[y.pos.val]! = true) ⦄ := by
      by_cases c : y.pos.val < due.val.length
      · rw [if_pos (by scalar_tac)]
        step as ⟨b, hb⟩
        rw [getElem!_pos due.val _ c, ← hb]
        cases b
        · simp
        · simp only [if_true]
          step as ⟨b2, hb2⟩
          rw [getElem!_pos taken.val _ (by omega), ← hb2]; simp [c]
      · rw [if_neg (by scalar_tac)]; simp [c]
    step with fr as ⟨it2, fresh, f1, f2⟩
    subst f1
    have nd : (all && fresh) = true ↔ (ps.take (i.val + 1)).Nodup ∧
        ∀ j ∈ ps.take (i.val + 1), j < due.val.length ∧ due.val[j]! = true := by
      rw [Bool.and_eq_true, k3, f2, e, List.nodup_append]
      simp only [List.mem_append, List.mem_singleton, List.nodup_singleton, true_and, forall_eq]
      refine ⟨fun ⟨⟨a, b⟩, c, d, g⟩ => ⟨⟨a, fun j hj q => g ((k2 _ c).2 ⟨q ▸ hj, d⟩)⟩, fun j => by
        rintro (h | rfl); exacts [b j h, ⟨c, d⟩]⟩, fun ⟨⟨a, g⟩, b⟩ => ⟨⟨a, fun j h => b j (.inl h)⟩, (b _ (.inr rfl)).1,
          (b _ (.inr rfl)).2, fun q => g _ ((k2 _ (b _ (.inr rfl)).1).1 q).1 rfl⟩⟩
    cases fresh
    · refine (WP.spec_ok _).2 ⟨_, rfl, k1, fun j hj => ?_, nd⟩
      simp only [e, List.mem_append, List.mem_singleton]
      rw [k2 j hj]
      refine ⟨fun h => ⟨.inl h.1, h.2⟩, fun ⟨h, d⟩ => ?_⟩
      rcases h with h | rfl
      · exact ⟨h, d⟩
      · by_contra q
        exact absurd (f2.2 ⟨hj, d, fun z => q ((k2 _ hj).1 z)⟩) (by simp)
    · obtain ⟨c, d, -⟩ := f2.1 rfl
      simp only [if_true]
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, k1], fun j hj => ?_, nd⟩
      simp only [hb, alloc.vec.Vec.set_val_eq, e, List.mem_append, List.mem_singleton]
      rw [set_at _ _ _ _ (by omega)]
      split_ifs with q
      · simp [q, d]
      · rw [k2 j hj]; simp [q]
  · rintro it it' ⟨taken, all⟩ en h
    simp only [nunatak.party.answers_all_loop0.body, en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [hps])] at h

@[step] theorem take_step_spec (s : nunatak.party.Signing) (pos : Usize) : nunatak.party.take_step s pos ⦃ r s' =>
    if h : pos.val < s.steps.val.length then r = .Ok s.steps.val[pos.val] ∧
      s'.steps.val = s.steps.val.set pos.val .Done ∧ { s' with steps := s.steps } = s
    else r = .Err .Order ∧ s' = s ⦄ := by
  unfold nunatak.party.take_step
  by_cases c : pos.val < s.steps.val.length
  · simp only [c, dif_pos]
    rw [if_neg (by scalar_tac)]
    step as ⟨y, back, e1, e2⟩
    simp [core.mem.replace, e1, e2]
  · simp only [c, dif_neg, not_false_eq_true]
    rw [if_pos (by scalar_tac)]; simp
theorem nonceAt_eq (x : nunatak.party.Party) {t : ℕ} (h : t < x.attempts.val.length) :
    nonceAt x t = x.attempts.val[t].nonce.val := by simp [nonceAt, h]
@[step] theorem drop_nonce_spec (x : nunatak.party.Party) (t : Usize) (e : Abort) (h : Ranges x)
    (ht : t.val < x.attempts.val.length) : nunatak.party.Party.drop_nonce x t e ⦃ e' x' =>
      e' = e ∧ x'.nonces.val = dropIn x x.nonces.val t.val ∧ { x' with nonces := x.nonces } = x ⦄ := by
  unfold nunatak.party.Party.drop_nonce
  step as ⟨a, ha⟩
  have hn := (h a (ha ▸ List.getElem_mem _)).2
  step with vec_change x.nonces a.nonce hn as ⟨m, back, _, e1⟩
  have e1 := e1 ({ · with spent := true })
  step with vec_change _ a.nonce (by rw [e1]; simpa using hn) as ⟨m', back', _, e2⟩
  have e2 := e2 ({ · with busy := false })
  rw [e2, e1, List.modify_modify_eq, dropIn, nonceAt_eq x ht, ← ha]
  rfl
@[step] theorem drop_step_spec (x : nunatak.party.Party) (y : nunatak.party.Step) (e : Abort) (h : Ranges x)
    (ht : ∀ t ∈ Step.attempt y, t < x.attempts.val.length) : nunatak.party.Party.drop_step x y e ⦃ e' x' =>
      e' = e ∧ x'.nonces.val = (Step.attempt y).elim x.nonces.val (dropIn x x.nonces.val) ∧
      { x' with nonces := x.nonces } = x ⦄ := by
  unfold nunatak.party.Party.drop_step
  cases y with
  | Done => simp [Step.attempt]
  | _ => exact drop_nonce_spec x _ e h (ht _ rfl)
@[step] theorem end_session_spec (x : nunatak.party.Party) (h : Ranges x)
    (ht : ∀ y ∈ stepsOf x, ∀ t ∈ Step.attempt y, t < x.attempts.val.length) :
    nunatak.party.Party.end_session x ⦃ x' => x'.signing = none ∧
      x'.nonces.val = (stepsOf x).foldl (fun l y => (Step.attempt y).elim l (dropIn x l)) x.nonces.val ∧
      { x' with nonces := x.nonces, signing := x.signing } = x ⦄ := by
  unfold nunatak.party.Party.end_session nunatak.party.Party.end_session_loop
  unfold stepsOf at ht ⊢
  rcases e : x.signing with _ | s
  · refine (WP.spec_ok _).2 ⟨rfl, rfl, ?_⟩
    rw [← e]
  simp only [e, core.option.Option.take, Option.elim_some] at ht ⊢
  refine index_loop (fun y : Span × nunatak.party.Party => nunatak.party.Party.end_session_loop.body s.steps y.1 y.2)
    (fun i y => y.signing = none ∧ y.nonces.val.length = x.nonces.val.length ∧
      y.nonces.val = (s.steps.val.take i).foldl (fun l y => (Step.attempt y).elim l (dropIn x l)) x.nonces.val ∧
      { y with nonces := x.nonces, signing := some s } = x) _ _ _ _ (by simp) (by simp [← e]) ?_ ?_
  · intro i it it' y hi en ⟨p1, p2, p3, p4⟩
    have hi : i.val < s.steps.val.length := by simpa using hi
    have ea : y.attempts = x.attempts := by rw [← p4]
    have eb : y.batches = x.batches := by rw [← p4]
    simp only [nunatak.party.Party.end_session_loop.body, en, bind_tc_ok]
    step as ⟨z, hz⟩
    step with drop_step_spec y z .Order (by unfold Ranges; rw [ea, eb, p2]; exact h)
      (by rw [ea]; exact ht z (hz ▸ List.getElem_mem _)) as ⟨_, y', _, q1, q2⟩
    have ed : dropIn y = dropIn x := by unfold dropIn nonceAt; rw [ea]
    refine ⟨_, rfl, by rw [← p1, ← q2], ?_, ?_, by rw [← p4, ← q2]⟩
    · rw [q1, ← p2]; cases Step.attempt z <;> simp [dropIn]
    · rw [q1, List.take_succ_eq_append_getElem hi, List.foldl_append, ← p3, ed, hz]; rfl
  · intro it it' y en ⟨p1, p2, p3, p4⟩
    simp only [nunatak.party.Party.end_session_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, p1, by simpa using p3, p4⟩

end Refine.Nunatak
