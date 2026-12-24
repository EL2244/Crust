import Refine.Frazil.Proof.Party.Rules.Start
/-! # The rules on items -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
variable {p : Profile} {j : ℕ} {m : Memory}

theorem Follows.length_le {A K} {m' : Memory} (h : Follows A K m m') : m'.store.length ≤ m.store.length := sub_length h
theorem Owned.committed (h : Owned p m) : ∀ o ∈ m.lists, Committed m.store o := fun o ho x hx => by
  rw [h.attempts.2 o ho x hx]; simp
theorem close_fit (h : FitMemory p j m) (i keep : ℕ) :
    FitMemory p j (m.close p i keep) ∧ (m.close p i keep).store.length ≤ m.store.length :=
  have := close_step h i keep (c := True) fun _ => trivial
  ⟨this.2, this.1.length_le⟩
theorem closeAll_fit (h : FitMemory p j m) (hit : Opened → Prop) :
    FitMemory p j (m.closeAll p hit) ∧ (m.closeAll p hit).store.length ≤ m.store.length :=
  ⟨(closeAll_step h hit).2, (closeAll_step h hit).1.length_le⟩
theorem entry_fit (h : FitMemory p j m) (b : Common.Bytes) :
    FitMemory p j (m.entry p b).2 ∧ (m.entry p b).2.store.length ≤ m.store.length := ⟨(entry_step h b).2, (entry_step h b).1.length_le⟩
theorem settle_fit (h : FitMemory p j m) (n : ℕ) (b : Common.Bytes) :
    FitMemory p j (m.settle p n b).2 ∧ (m.settle p n b).2.store.length ≤ m.store.length :=
  ⟨(settle_step n h b).2, (settle_step n h b).1.length_le⟩
theorem closeNamed_fit (h : FitMemory p j m) (b : Common.Bytes) :
    FitMemory p j (m.closeNamed p b) ∧ (m.closeNamed p b).store.length ≤ m.store.length :=
  ⟨(closeNamed_step h b).2, (closeNamed_step h b).1.length_le⟩
theorem start_fit {aes s A b w i x} (h : FitMemory s.share.group.profile j m) (e : m.start aes s A b w i = .ok x)
    (hl : ∀ o ∈ x.2.lists.getLast?, FitList s.share.group.profile j o) :
    FitMemory s.share.group.profile j x.2 ∧ x.2.store.length ≤ m.store.length := by
  obtain ⟨f, ow⟩ := start_step h.owned e
  obtain ⟨coin, L, o, n, -, -, -, -, -, -, -, e⟩ := start_ok e
  refine ⟨⟨f.fit (by rintro _ _ ⟨-, rfl, rfl⟩; simp) h.store, ?_, ow⟩, f.length_le⟩
  rw [e] at hl ⊢
  refine ⟨by simp; omega, fun o' ho => ?_⟩
  rcases List.mem_append.1 ho with ho | ho
  · exact h.lists.2 o' ho
  · exact hl o' (by simp [List.mem_singleton.1 ho])
theorem step_fit {aes s i o c reply y} (h : FitMemory s.share.group.profile s.share.me.val m) (ho : m.lists[i]? = some o)
    (e : o.step aes s m.store c reply = some (.ok y)) (hl : FitList s.share.group.profile s.share.me.val y.2.1) :
    FitMemory s.share.group.profile s.share.me.val ⟨y.2.2, m.lists.set i y.2.1⟩ ∧ y.2.2.length ≤ m.store.length := by
  obtain ⟨f, ow⟩ := pass_step h ho e
  refine ⟨⟨f.fit (by simp) h.store, ⟨by simpa using h.lists.1, fun o' ho' => ?_⟩, ow⟩, f.length_le⟩
  rcases List.mem_or_eq_of_mem_set ho' with c | rfl
  exacts [h.lists.2 o' c, hl]

theorem Owned.keep {s' : Store} (h : Owned p m) (a : ∀ y, m.store.attemptMark y = some .Listed → s'.attemptMark y = some .Listed)
    (k : ∀ y v, m.store.kitMark y = some v → s'.kitMark y = some v) : Owned p ⟨s', m.lists⟩ :=
  ⟨h.names, ⟨h.attempts.1, fun o ho x hx => a _ (h.attempts.2 o ho x hx)⟩, fun t => ⟨(h.kits t).1, fun o ho x hx => k _ _ ((h.kits t).2 o ho x hx)⟩⟩
theorem held_push {s : Store} (x : stock.Held) {g} {α : Type} (r : stock.Held → Option α) {v} (e : (s.held g).bind r = some v) :
    (Store.held (s ++ [x]) g).bind r = some v := by
  obtain ⟨h, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  rw [held_eq_find] at e1 ⊢
  rw [List.find?_append, e1]; exact e2
/-- A new batch at the end, and a batch after take, leave the open lists their items. -/
theorem Owned.push (h : Owned p m) (x : stock.Held) : Owned p ⟨m.store ++ [x], m.lists⟩ :=
  h.keep (fun y e => by rw [attemptMark_eq, Option.bind_map] at e ⊢; exact held_push x _ e)
    fun y v e => by rw [kitMark_eq, Option.bind_map] at e ⊢; exact held_push x _ e
theorem held_set (s : Store) {i : ℕ} {x x' : stock.Held} (hx : s[i]? = some x) (d : x'.digest = x.digest) (g) :
    Store.held (s.set i x') g = s.held g ∨ (s.held g = some x ∧ Store.held (s.set i x') g = some x') := by
  induction s generalizing i with
  | nil => cases hx
  | cons h s ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hx
      by_cases c : g <+: bytes h.digest.val <;> simp [held_cons, c, d]
    | succ i => by_cases c : g <+: bytes h.digest.val <;> simp only [List.set_cons_succ, held_cons, c, if_true, if_false, true_or, ih hx]
theorem Owned.took (h : Owned p m) {i x b x'} (hx : m.store[i]? = some x) (ht : Took x b x') : Owned p ⟨m.store.set i x', m.lists⟩ := by
  have d : x'.digest = x.digest := by rw [ht.1]
  refine h.keep (fun y e => ?_) fun y v e => ?_
  · rw [attemptMark_eq] at e ⊢
    rcases held_set m.store hx d y.1 with c | ⟨c, c'⟩
    · rwa [c]
    · rw [c] at e
      rw [c']
      simp only [Option.map_some, Option.bind_some] at e ⊢
      rcases ea : x.attempts.val[y.2]? with _ | _ | r <;> simp [ea] at e
      have := ht.2.2 y.2 _ ea
      rw [show (some r).filter (·.mark = .Sent) = none by simp [e]] at this
      simp [show x'.attempts.val[y.2]? = some (some r) from this, e]
  · rw [kitMark_eq] at e ⊢
    rcases held_set m.store hx d y.1 with c | ⟨c, c'⟩
    · rwa [c]
    · rw [c] at e
      rw [c', ht.1]; exact e

theorem advance_step {aes s b} (h : FitMemory s.share.group.profile s.share.me.val m) : ∀ x ∈ m.advance aes s b,
    Fol Never (move (∃ y, x.1 = .ok y) .Listed .Masked) m.store x.2.store ∧ Owned s.share.group.profile x.2 := by
  intro x e
  unfold Memory.advance at e
  dsimp only at e
  split at e
  · cases e; exact ⟨.refl _, h.owned⟩
  split at e
  · cases e; exact ⟨.refl _, h.owned⟩
  rename_i i o ho
  have ho : m.lists[i]? = some o := by
    obtain ⟨k, -, ho⟩ := Option.bind_eq_some_iff.1 ho
    obtain ⟨o', ho, e⟩ := Option.map_eq_some_iff.1 ho
    cases e; exact ho
  split at e
  · cases e; exact ⟨(close_never h i).any, (close_fit h i 16).1.owned⟩
  split at e
  · cases e; exact ⟨.refl _, h.owned⟩
  obtain ⟨y | y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  · exact ⟨(close_never h i).any, (close_fit h i 16).1.owned⟩
  · exact ⟨(pass_step h ho ey).1.mono (fun _ _ c => c) fun _ _ c => ⟨⟨_, rfl⟩, c.2⟩, (pass_step h ho ey).2⟩
/-- The ends of Respond. -/
theorem rest_cases (s : list.Signer) (b) : ((b.length < 10 ∨ ∀ i ∈ m.find (shortName b), m.lists[i]? = none) ∧ ∃ e, m.rest s b = (.error e, m)) ∨
    ∃ i ∈ m.find (shortName b), ∃ o ∈ m.lists[i]?, (∃ e, m.rest s b = (.error e, m.close s.share.group.profile i 16)) ∨
      o.index ∧ b.length = 11 + keyBytes s.share.group.profile ∧ Accepts o (byteAt b 10) (b.drop 11) ∧
        m.rest s b = (.ok (o.rests[byteAt b 10]?.getD []), m.close s.share.group.profile i (byteAt b 10 + 1)) := by
  unfold Memory.rest
  dsimp only
  split
  · exact .inl ⟨.inl ‹_›, _, rfl⟩
  split
  · rename_i ho
    exact .inl ⟨.inr fun i hi => by simpa [show m.find _ = some i from hi] using ho, _, rfl⟩
  rename_i i o ho
  obtain ⟨k, hk, ho⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨o', ho, ⟨⟩⟩ := Option.map_eq_some_iff.1 ho
  refine .inr ⟨i, hk, o, ho, ?_⟩
  split
  · exact .inl ⟨_, rfl⟩
  rename_i c
  split
  · exact .inr ⟨by_contra fun z => c (.inr z), by_contra fun z => c (.inl z), ‹_›, rfl⟩
  · exact .inl ⟨_, rfl⟩
theorem rest_step {s : list.Signer} (h : FitMemory s.share.group.profile j m) (b) : let f := move (∃ y, (m.rest s b).1 = .ok y) .Listed .Free
    Fol f f m.store (m.rest s b).2.store ∧ FitMemory s.share.group.profile j (m.rest s b).2 := by
  obtain ⟨-, _, e⟩ | ⟨i, -, o, -, ⟨_, e⟩ | ⟨-, -, -, e⟩⟩ := rest_cases (m := m) s b <;> rw [e]
  exacts [⟨.refl _, h⟩, close_step h i 16 (by omega), close_step h i _ fun _ => ⟨_, rfl⟩]
/-- What follows the entries that show, close or spend. -/
theorem sign_cases {aes s b A w} : ∀ x ∈ m.sign aes s A b w, let m' := (m.settle s.share.group.profile 1024 b).2
    x.2 = m' ∨ (∃ c, x ∈ m'.advance aes s c) ∨ (∃ c, x = m'.rest s c) ∨ (∃ a ∈ A, ∃ c i y, m'.start aes s a c w i = .ok y ∧ x.2 = y.2) ∨
      ∃ c, x.2 = m'.closeNamed s.share.group.profile c := by
  intro x e
  unfold Memory.sign at e
  split at e <;> rename_i es <;> rw [es]
  · cases e; exact .inl rfl
  · cases e; exact .inl rfl
  split at e
  · exact .inr (.inl ⟨_, e⟩)
  split at e
  · cases e; exact .inl rfl
  split at e
  · cases e; exact .inr (.inr (.inl ⟨_, rfl⟩))
  split at e <;> cases e
  · rename_i y ey
    cases A with
    | none => cases ey
    | some A => exact .inr (.inr (.inr (.inl ⟨A, rfl, _, _, y, ey, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, rfl⟩)))
theorem sign_step {aes s b A w} (h : FitMemory s.share.group.profile s.share.me.val m) : ∀ x ∈ m.sign aes s A b w,
    Fol Loose Unmasked m.store x.2.store := by
  intro x e
  obtain ⟨a, f⟩ := settle_step 1024 h b
  refine a.trans comp_loose comp_unmasked ?_
  obtain e | ⟨c, e⟩ | ⟨c, rfl⟩ | ⟨A, -, c, i, y, ey, e⟩ | ⟨c, e⟩ := sign_cases x e
  · rw [e]; exact .refl _
  · exact (advance_step f x e).1.mono (fun _ _ c => c.elim) (by rintro _ _ ⟨-, rfl, -⟩; simp)
  · exact (rest_step f c).1.mono free_sent (by rintro _ _ ⟨-, rfl, -⟩; simp)
  · rw [e]; exact (start_step f.owned ey).1.mono (by rintro _ _ ⟨-, rfl, rfl⟩; exact ⟨nofun, nofun⟩) (by rintro _ _ ⟨-, rfl, -⟩; simp)
  · rw [e]; exact (closeNamed_step f _).1.any

theorem modify_set {α : Type} (l : List α) (f : α → α) {i} (hi : i < l.length) : l.modify i f = l.set i (f l[i]) :=
  List.ext_getElem (by simp) fun n _ _ => by
    by_cases c : i = n
    · subst c; simp
    · simp [List.getElem_modify, List.getElem_set, c]
theorem approve_eq (s A d) : m.approve s A d = (.error .Order, m) ∨ A.key = (s.share.group.kid, s.share.group.tr) ∧
    ∃ i, ∃ o ∈ m.lists[i]?, o.Lacks d A.signers.val (bytes A.mu.val) ∧ m.approve s A d = (.ok (), ⟨m.store, m.lists.set i { o with waits := false }⟩) := by
  unfold Memory.approve
  split
  · rename_i i e
    obtain ⟨hi, c, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    split
    · exact .inr ⟨‹_›, i, m.lists[i], List.getElem?_eq_getElem hi, by simpa using c, by rw [modify_set _ _ hi]⟩
    · exact .inl rfl
  · exact .inl rfl
theorem decline_eq (d) : (m.decline p d).2 = m ∨ ∃ i, (m.decline p d).2 = m.close p i 16 := by
  unfold Memory.decline
  split
  exacts [.inr ⟨_, rfl⟩, .inl rfl]
theorem approve_fit (h : FitMemory p j m) (s A d) : FitMemory p j (m.approve s A d).2 ∧ (m.approve s A d).2.store = m.store := by
  obtain e | ⟨-, i, o, ho, -, e⟩ := approve_eq (m := m) s A d <;> rw [e]
  · exact ⟨h, rfl⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ho
  have same {β : Type} (f : Opened → β) (hf : f { m.lists[i] with waits := false } = f m.lists[i]) :
      (m.lists.set i { m.lists[i] with waits := false }).map f = m.lists.map f := by
    rw [List.map_set, hf, ← List.getElem_map f (h := by simpa using hi), List.set_getElem_self]
  have mem : ∀ o' ∈ m.lists.set i { m.lists[i] with waits := false }, ∃ o ∈ m.lists, o' = { o with waits := o'.waits } := fun o' ho' => by
    rcases List.mem_or_eq_of_mem_set ho' with c | rfl
    exacts [⟨o', c, rfl⟩, ⟨_, List.getElem_mem hi, rfl⟩]
  refine ⟨⟨h.store, ⟨by simpa using h.lists.1, fun o' ho' => ?_⟩, fun o' ho' => ?_, ⟨?_, fun o' ho' => ?_⟩, fun t => ⟨?_, fun o' ho' => ?_⟩⟩, rfl⟩
  · obtain ⟨o, c, e⟩ := mem o' ho'
    have f := h.lists.2 o c
    rw [e]; exact ⟨f.signers, f.points, f.picks, f.numbers, f.accept, f.steps, f.rests⟩
  · obtain ⟨o, c, e⟩ := mem o' ho'
    rw [e]; exact h.owned.names o c
  · rw [List.flatMap_def, same _ rfl, ← List.flatMap_def]; exact h.owned.attempts.1
  · obtain ⟨o, c, e⟩ := mem o' ho'
    rw [e]; exact h.owned.attempts.2 o c
  · rw [List.flatMap_def, same _ rfl, ← List.flatMap_def]; exact (h.owned.kits t).1
  · obtain ⟨o, c, e⟩ := mem o' ho'
    rw [e]; exact (h.owned.kits t).2 o c

theorem rules_holds : Rules := fun _ _ _ h b =>
  ⟨⟨(entry_step h b).1.follows, (entry_step h b).2⟩, fun hit => ⟨(closeAll_step h hit).1.follows, (closeAll_step h hit).2⟩,
    ⟨(closeNamed_step h b).1.follows, (closeNamed_step h b).2⟩, fun _ _ _ _ e => ⟨(start_step h.owned e).1.follows, (start_step h.owned e).2⟩,
    fun x e => ⟨(advance_step h x e).1.follows, (advance_step h x e).2⟩, fun _ _ x e => (sign_step h x e).follows⟩

theorem batch_congr (s : Store) {g g'} (e : ∀ h ∈ s, g <+: bytes h.digest.val ↔ g' <+: bytes h.digest.val) : s.batch g = s.batch g' := by
  unfold Store.batch
  induction s with
  | nil => rfl
  | cons h s ih => simp only [List.findIdx?_cons, e h (.head _), ih fun x hx => e x (.tail _ hx)]
theorem held_dropped_self {s : Store} (a : Apart s) {g : Common.Bytes} (hg : g.length = 64) : (dropped s g).held g = none := by
  induction s with
  | nil => rfl
  | cons h s ih =>
    have a := List.nodup_cons.1 a
    by_cases c : g <+: bytes h.digest.val
    · rw [dropped_cons, if_pos c, held_eq_find, List.find?_eq_none]
      intro x hx cx
      exact a.1 (List.mem_map.2 ⟨x, hx, bytes_eq.1 ((whole_eq hg (by simpa using cx)).symm.trans (whole_eq hg c))⟩)
    · rw [dropped_cons, if_neg c, held_cons, if_neg c, ih a.2]

theorem Fol.gone {A K s s'} (f : Fol A K s s') (a : Apart s) {x : Ident} (hx : x.1.length = 64) :
    (s.attemptMark x = none → s'.attemptMark x = none) ∧ (s.kitMark x = none → s'.kitMark x = none) := by
  rw [attemptMark_eq, attemptMark_eq, kitMark_eq, kitMark_eq]
  rcases e : s'.held x.1 with _ | h'
  · simp
  obtain ⟨c, hm⟩ := held_prefix e
  obtain ⟨h, hh, l, -⟩ := sub_mem f h' hm
  have eh : s.held x.1 = some h := by
    rcases e : s.held x.1 with _ | g
    · rw [held_eq_find, List.find?_eq_none] at e
      exact absurd (by simpa [← l.names.1] using c) (e h hh)
    · obtain ⟨d, hg⟩ := held_prefix e
      rw [a.unique hg hh (bytes_eq.1 ((whole_eq hx d).symm.trans (l.names.1 ▸ whole_eq hx c)))]
  rw [eh]
  simp only [Option.map_some, Option.bind_some]
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rcases ea : h'.attempts.val[x.2]? with _ | _ | y
    · rfl
    · rfl
    · obtain ⟨_, q, -⟩ := l.attempts _ _ ea
      simp [q] at n
  · rcases ea : h'.kits.val[x.2]? with _ | _ | y
    · rfl
    · rfl
    · obtain ⟨_, q, -⟩ := l.kits _ _ ea
      simp [q] at n
theorem forget_spends (A B : List Opened) (s : Store) (h : Owned p ⟨s, A ++ B⟩) (n : ∀ o ∈ A, o.positions.length ≤ 16) (a : Apart s) :
    ∀ o ∈ A, ∀ x ∈ o.positions, (A.foldl (forget p 16) s).attemptMark x.1 = none ∧ (Three p → (A.foldl (forget p 16) s).kitMark x.2 = none) := by
  induction A generalizing s with
  | nil => simp
  | cons o A ih =>
    have len := n o (.head _)
    have a' : Apart (forget p 16 s o) := (forget_fol h 16 (c := True) fun _ _ _ => trivial).apart a
    intro o' ho x hx
    rcases List.mem_cons.1 ho with rfl | ho
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hz : (o'.positions[i], i) ∈ o'.positions.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by simp)
      have al : Apart (left p 16 s o') := (left_fol h 16 (c := True) fun _ _ _ => trivial).apart a
      have nm := h.names o' (.head _) _ hx
      have f := (forget_all A B _ (forget_owned h 16) fun y hy => n y (.tail _ hy)).1
      exact ⟨(f.gone a' nm.1).1 ((attemptMark_sweep_eq al nm.1).trans ((left_attempt_in h 16 hz).trans (if_pos (by simp only []; omega)))),
        fun t => (f.gone a' nm.2).2 ((kitMark_sweep_eq al nm.2).trans ((left_kit_in h 16 t hz).trans (if_pos (by simp only []; omega))))⟩
    · exact ih _ (forget_owned h 16) (fun y hy => n y (.tail _ hy)) a' o' ho x hx
theorem spends_holds : Spends := by
  intro aes s m p h ap
  refine ⟨fun i keep o ho x hx => ?_, fun A b w i x e o ho => ?_, fun hit o ho c => forget_spends (m.lists.filter hit) (m.lists.filter (¬ hit ·)) m.store
    (h.owned.perm (by simpa using List.filter_append_perm (fun o => decide (hit o)) m.lists))
    (fun o ho => (h.lists.2 o (List.mem_of_mem_filter ho)).picks.2.1) ap o (List.mem_filter.2 ⟨ho, by simpa using c⟩), fun x kind g hg => ?_⟩
  · have ow : Owned p ⟨m.store, o :: m.lists.eraseIdx i⟩ := h.owned.perm (perm_at ho)
    have al : Apart (left p keep m.store o) := (left_fol ow keep (c := True) fun _ _ _ => trivial).apart ap
    have n := ow.names o (.head _) _ (mem_zip hx).1
    have e : (m.close p i keep).store = (left p keep m.store o).sweep := by rw [Memory.close, show m.lists[i]? = some o from ho]; rfl
    rw [e]
    exact ⟨(attemptMark_sweep_eq al n.1).trans (left_attempt_in ow keep hx), fun t => (kitMark_sweep_eq al n.2).trans (left_kit_in ow keep t hx)⟩
  · obtain ⟨coin, L, o', -, n, nl, fc, f, rfl, -, -, e⟩ := start_ok e
    rw [e] at ho ⊢
    obtain rfl : o' = o := by simpa using ho
    refine ⟨fc, fun c => freeCoin_spent m.store o'.coin ?_⟩
    have c := freeCoin_sweep ((listed_fol _ _ nl ⟨fun y hy => (attemptMark_coin ..).trans (f.1 y hy), f.2.1,
      fun t => ⟨fun y hy => (kitMark_coin ..).trans ((f.2.2 t).1 y hy), (f.2.2 t).2⟩⟩).apart ((fol_coin (A := Never) (K := Never) ..).apart ap)) n c
    rwa [fold_keep (·.FreeCoin o'.coin) _ fun s a => propext (by
      unfold Memory.listed; split <;> simp only [freeCoin_markKit, freeCoin_markAttempt])] at c
  · intro m' y un
    have f := (closeAll_step h (Named p x kind)).1
    have a1 := f.apart ap
    have ny : y.1.length = 64 := by simp [y]
    have e : m' = (hit (m.closeAll p (Named p x kind)).store y kind).sweep := by
      show (hit _ x kind).sweep = _
      unfold hit
      rw [batch_congr _ (g' := y.1) fun h1 h2 => ?_]
      obtain ⟨h0, hm, l, -⟩ := sub_mem f h1 h2
      rw [l.names.1]
      exact ⟨fun c => by rw [un h0 hm c], fun c => whole_eq ny c ▸ (held_prefix hg).1⟩
    have a2 : Apart (hit (m.closeAll p (Named p x kind)).store y kind) := (fol_hit (A := Never) (K := Never) _ y kind).apart a1
    have gone : kind = 3 → (hit (m.closeAll p (Named p x kind)).store y kind).held y.1 = none := fun c => by
      subst c; exact held_dropped_self a1 ny
    rw [e]
    refine ⟨fun c => ?_, fun c => ?_, fun c d => ?_⟩
    · rw [← Option.map_eq_none_iff (f := (·.1.mark))]
      refine (attemptMark_sweep_eq a2 ny).trans ?_
      rcases c with rfl | c
      · exact (attemptMark_markAttempt _ ny ny none).trans (by simp)
      · rw [attemptMark_eq, gone c]; rfl
    · rw [← Option.map_eq_none_iff (f := (·.1.2))]
      refine (kitMark_sweep_eq a2 ny).trans ?_
      rcases c with rfl | c
      · exact (kitMark_markKit _ ny ny none).trans (by simp)
      · rw [kitMark_eq, gone c]; rfl
    · have d := freeCoin_sweep a2 ny d
      rcases c with rfl | c
      · exact freeCoin_spent _ y d
      · rw [freeCoin_iff, gone c] at d; cases d

end Refine.Frazil.Holder
