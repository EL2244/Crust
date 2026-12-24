import MoulinTables.Proof.Two.Wire.Locks.Rare.KeepsShape

/-! # The invariant holds along the run -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {B : Board R} {S : Side R} {O : Offs R} {j : p.Party} {v : View p} {J : Job R}

variable (C C') in
structure Inv (B : Board R) (S : Side R) (O : Offs R) : Prop where
  link : Link C' S O
  formed : ∀ l, B.bases l ≠ none → Formed l
  mine : ∀ j n u, B.last j n = some u → j ∈ u.list.signers
  chain : ∀ j w, j ∈ B.who (.step w) → ∃ u, B.last j w.list.coin = some u ∧ w.steps.sum ≤ u.steps.sum ∧ w.steps.length ≤ u.steps.length
  once : ∀ j w w', j ∈ B.who (.step w) → j ∈ B.who (.step w') → w.list.coin = w'.list.coin → w.steps.length = w'.steps.length → w = w'
  xs : ∀ a, O.xs a ≠ none → ∃ w i, w.list.signers \ C ⊆ B.who (.step w) ∧ Released w i ∧ i < w.list.positions.length ∧ attemptAt w i = a ∧
    B.claimed a = some w.list
  es : ∀ n l, l ∉ C' → O.es n l ≠ none → ∃ w, w.steps.length = 1 ∧ w.list.coin = n ∧ l ∈ w.list.signers ∧ w.list.signers \ C ⊆ B.who (.step w)

theorem before_list (v : View p) : (before v).list = v.list := by unfold before; split_ifs <;> rfl
theorem Formed.inj {l : Listing p} (h : Formed l) {v w : View p} (hv : v.list = l) (hw : w.list = l) {i k : ℕ} (hi : i < l.positions.length)
    (hk : k < l.positions.length) (e : attemptAt v i = attemptAt w k) : i = k := by
  simp only [attemptAt, hv, hw, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] at e
  exact (List.Nodup.getElem_inj_iff h.2 (hi := by simpa using hi) (hj := by simpa using hk)).1 (by simpa using e)
section Step
variable (h : Inv C C' B S O) (a : B.Allows C (.send j (.step v) J))
include h a
theorem Inv.signer : j ∈ v.list.signers \ C := mem_sdiff.2 ⟨before_list v ▸ h.mine _ _ _ a.2.2.2.2.2.2.1, a.1⟩
theorem Inv.form : Formed v.list := h.formed _ (by rw [a.2.2.2.2.2.2.2.2.1]; nofun)
/-- Views on which the party has sent before end where this view starts. -/
theorem Inv.earlier {w : View p} (hw : j ∈ B.who (.step w)) (e : w.list.coin = v.list.coin) : w.steps.sum ≤ sent v ∧ w.steps.length < v.steps.length := by
  obtain ⟨u, x, y, z⟩ := h.chain j w hw
  obtain ⟨ne, l, d, -⟩ := a.2.2.2.2.2
  obtain rfl : u = before v := Option.some.inj (x.symm.trans (e ▸ l))
  rw [d] at y z
  have := List.length_pos_iff.2 ne
  exact ⟨y, by rw [List.length_dropLast] at z; omega⟩
/-- An attempt is answered once. -/
theorem Inv.new_xs {i : ℕ} (o : J.Opens C B.toNotes j v i) : O.xs (attemptAt v i) = none := by_contra fun n => by
  obtain ⟨w, k, c, r, lt, e, cl⟩ := h.xs _ n
  have := a.2.2.2.2.2.2.2.2.2.2.2.2.2 (attemptAt v i) ⟨.inr o.2.1, v, J, .inl ⟨rfl, rfl⟩, i, o.1.2, o.2.2, rfl⟩
  have same : w.list = v.list := Option.some.inj (cl.symm.trans (this.resolve_left (by rw [cl]; nofun)))
  obtain rfl : k = i := (h.form a).inj same rfl (same ▸ lt) (o.1.2.trans_le a.2.2.2.2.2.2.2.2.2.1) e
  have := (h.earlier a (c (same ▸ h.signer a)) (by rw [same])).1
  have := r.2; have := o.1.1; omega
/-- A key `ξ` shows on one first view. -/
theorem Inv.new_es (sub : C ⊆ C') (last : (v.list.signers \ C).erase j ⊆ B.who (.step v)) (one : v.steps.length = 1) {l : p.Party}
    (hl : l ∈ v.list.signers) (hC : l ∉ C') : O.es v.list.coin l = none := by_contra fun n => by
  obtain ⟨w, len, coin, m, c⟩ := h.es _ l hC n
  have lw := c (mem_sdiff.2 ⟨m, fun x => hC (sub x)⟩)
  by_cases e : l = j
  · have := (h.earlier a (e ▸ lw) coin).2; omega
  · obtain rfl := h.once l w v lw (last (mem_erase.2 ⟨e, mem_sdiff.2 ⟨hl, fun x => hC (sub x)⟩⟩)) coin (len.trans one.symm)
    exact a.2.1 (c (h.signer a))
end Step

theorem after_cases (O : Offs R) (B : Board R) (x : Post R) : after C O B x = O ∨ ∃ j v J, x = .send j (.step v) J ∧ Ends C B j v J := by
  cases x with
  | send j l J =>
    cases l with
    | step v => by_cases e : Ends C B j v J; exacts [.inr ⟨j, v, J, rfl, e⟩, .inl (if_neg e)]
    | _ => exact .inl rfl
  | _ => exact .inl rfl
theorem Inv.keeps_xs (h : Inv C C' B S O) (x : Post R) {a : Name} (n : O.xs a ≠ none) : (after C O B x).xs a = O.xs a := by
  rcases after_cases (C := C) O B x with e | ⟨j, v, J, rfl, e⟩
  · rw [e]
  · simp only [after, if_pos e]
    exact dif_neg fun ⟨i, o, q⟩ => n (q ▸ h.new_xs e.1.1 o)
theorem Inv.keeps_es (h : Inv C C' B S O) (sub : C ⊆ C') (x : Post R) {n l} (hl : l ∉ C') (d : O.es n l ≠ none) : (after C O B x).es n l = O.es n l := by
  rcases after_cases (C := C) O B x with e | ⟨j, v, J, rfl, e⟩
  · rw [e]
  · simp only [after, if_pos e]
    exact if_neg fun ⟨a, b, c⟩ => d (b ▸ h.new_es e.1.1 sub e.2 a c hl)

/-! ## The record after a message -/
theorem named_fold (J : Job R) (L : List Position) (S : Side R) (a : Name) (h : S.named a ≠ none ∨ ∃ x ∈ L, x.attempt = a) :
    (L.foldl (fun S x => S.name x.attempt (J.setting.named (.attempt x.attempt))) S).named a ≠ none := by
  induction L generalizing S with
  | nil => exact h.resolve_right nofun
  | cons x L ih =>
    refine ih _ ?_
    by_cases e : a = x.attempt
    · exact .inl (by simp [Side.name, e])
    · exact h.imp (fun n => by simpa [Side.name, e] using n) fun ⟨y, m, q⟩ => ⟨y, (List.mem_cons.1 m).resolve_left fun z => e (z ▸ q.symm), q⟩
theorem opened_naming (J : Job R) (l : Label p) (S : Side R) : (S.naming J l).opened = S.opened ∧ (S.naming J l).log = S.log := by
  have key (L : List Position) (S : Side R) :
      (L.foldl (fun S x => S.name x.attempt (J.setting.named (.attempt x.attempt))) S).opened = S.opened ∧
      (L.foldl (fun S x => S.name x.attempt (J.setting.named (.attempt x.attempt))) S).log = S.log := by
    induction L generalizing S with
    | nil => exact ⟨rfl, rfl⟩
    | cons x L ih => exact ih _
  cases l; exacts [⟨rfl, rfl⟩, key _ S, key _ S]
theorem shown_knows {a x b} {c : Key p} (h : c.Shown (R := R) a x b) (n : S.named a ≠ none) : S.Knows c := by
  cases c <;> first | exact h.elim | exact h.1 ▸ n

theorem Inv.link_step (F : Locks.Fine (R := R) C C' ε) (h : Inv C C' B S O) (a : B.Allows C (.send j (.step v) J) ∧ ¬ B.broken) {M : Notes R}
    (hw : M.who = update B.who (.step v) (insert j (B.who (.step v)))) (ha : M.answers = (opening C J B.toNotes j (.step v)).answers) :
    Link C' ((S.naming J (.step v)).closing C J M (.step v)) (after C O B (.send j (.step v) J)) := by
  have last : v.list.signers \ C ⊆ M.who (.step v) ↔ (v.list.signers \ C).erase j ⊆ B.who (.step v) := by
    rw [hw, update_self, subset_insert_iff]
  by_cases e : (v.list.signers \ C).erase j ⊆ B.who (.step v)
  swap
  · rw [Side.closing, if_neg (last.not.2 e), after, if_neg fun c : Ends C B j v J => e c.2]
    exact fun c hc => (opened_naming J _ S).1 ▸ h.link c hc
  have E : Ends C B j v J := ⟨a, e⟩
  have ans (i : Fin 16) : M.answers v i = if J.Opens C B.toNotes j v i then some (J.number v i, J.answer v i) else none := by
    rw [ha]; simp only [opening, Job.answered, update_self]; rfl
  have lt {i : ℕ} (o : J.Opens C B.toNotes j v i) : i < v.list.positions.length := o.1.2.trans_le a.1.2.2.2.2.2.2.2.2.2.1
  have new {i : Fin 16} (o : J.Opens C B.toNotes j v i) :
      (after C O B (.send j (.step v) J)).xs (attemptAt v i) = some (residues (J.number v i), (J.answer v i).isSome) := by
    have x : ∃ k : Fin 16, J.Opens C B.toNotes j v k ∧ attemptAt v k = attemptAt v i := ⟨i, o, rfl⟩
    simp only [after, if_pos E, dif_pos x]
    rw [show x.choose = i from Fin.ext ((h.form a.1).inj rfl rfl (lt x.choose_spec.1) (lt o) x.choose_spec.2)]
  intro c hc
  rw [Side.closing, if_pos (last.2 e)]
  simp only [Side.open, (opened_naming J _ S).1, Set.mem_union, Set.mem_setOf_eq, shows]
  constructor
  · rintro (x | ⟨⟨l, hl, rfl, one, coin⟩ | ⟨i, y, hy, s⟩, -⟩)
    · rcases (h.link c hc).1 x with ⟨n, l, rfl, z⟩ | ⟨b, y, z, s⟩
      · exact .inl ⟨n, l, rfl, (h.keeps_es F.sub _ (hc n l rfl) (by rw [z]; nofun)).trans z⟩
      · exact .inr ⟨b, y, (h.keeps_xs _ (by rw [Option.mem_def.1 z]; nofun)).trans z, s⟩
    · refine .inl ⟨_, l, rfl, ?_⟩
      simp only [after, if_pos E, one, hl, and_self, if_true, coin, sub_self]
    · rw [Option.mem_def, ans] at hy
      split_ifs at hy with o
      obtain rfl := Option.some.inj hy
      exact .inr ⟨_, _, new o, s⟩
  · rintro (⟨n, l, rfl, z⟩ | ⟨b, y, z, s⟩)
    · simp only [after, if_pos E] at z
      split_ifs at z with q
      · exact .inr ⟨.inl ⟨l, q.2.2, by rw [q.2.1], q.1, (F.rings.enc (sub_eq_zero.1 (Option.some.inj z))).symm⟩, trivial⟩
      · exact .inl ((h.link _ hc).2 (.inl ⟨n, l, rfl, z⟩))
    · by_cases q : ∃ i : Fin 16, J.Opens C B.toNotes j v i ∧ attemptAt v i = b
      · obtain ⟨i, o, rfl⟩ := q
        obtain rfl := Option.some.inj ((new o).symm.trans z)
        refine .inr ⟨.inr ⟨i, _, by rw [Option.mem_def, ans, if_pos o], s⟩, shown_knows s (named_fold J _ S _ (.inr ⟨_, List.getElem_mem (lt o), ?_⟩))⟩
        rw [attemptAt, List.getD_eq_getElem _ _ (lt o)]
      · refine .inl ((h.link _ hc).2 (.inr ⟨b, y, ?_, s⟩))
        simpa only [after, if_pos E, dif_neg q] using z

theorem Inv.send (F : Locks.Fine (R := R) C C' ε) (h : Inv C C' B S O) {l : Label p} (a : B.Allows C (.send j l J) ∧ ¬ B.broken) {M : Notes R}
    (hw : M.who = update B.who l (insert j (B.who l))) (ha : M.answers = (opening C J B.toNotes j l).answers) :
    Inv C C' (B.note C M j l J) ((S.naming J l).closing C J M l) (after C O B (.send j l J)) := by
  have grow (k : Label p) : B.who k ⊆ M.who k := by
    rw [hw]; by_cases e : k = l
    · subst e; rw [update_self]; exact subset_insert _ _
    · rw [update_of_ne e]
  cases l with
  | commit b =>
    have w (u : View p) : M.who (.step u) = B.who (.step u) := by rw [hw, update_of_ne (by simp)]
    exact ⟨h.link, h.formed, h.mine, fun k u x => h.chain k u (w u ▸ x),
      fun k u u' x y => h.once k u u' (w u ▸ x) (w u' ▸ y), fun b n => let ⟨u, i, x, y⟩ := h.xs b n; ⟨u, i, x.trans (grow _), y⟩,
      fun n l hl d => let ⟨u, x, y, z, t⟩ := h.es n l hl d; ⟨u, x, y, z, t.trans (grow _)⟩⟩
  | list l =>
    have w (u : View p) : M.who (.step u) = B.who (.step u) := by rw [hw, update_of_ne (by simp)]
    obtain ⟨m, -, -, len, nd, no, -⟩ := a.1.2.2.2.2.2
    have la (k n) : (B.note C M j (.list l) J).last k n = if k = j ∧ n = l.coin then some { list := l } else B.last k n := by
      simp only [Board.note, update_apply]; split_ifs <;> simp_all [update_apply]
    refine ⟨fun c hc => (opened_naming J (.list l) S).1 ▸ h.link c hc, fun l' x => ?_, fun k n u x => ?_, fun k u x => ?_,
      fun k u u' x y => h.once k u u' (w u ▸ x) (w u' ▸ y), fun b n => let ⟨u, i, x, y⟩ := h.xs b n; ⟨u, i, x.trans (grow _), y⟩,
      fun n l hl d => let ⟨u, x, y, z, t⟩ := h.es n l hl d; ⟨u, x, y, z, t.trans (grow _)⟩⟩
    · by_cases e : l' = l
      · exact e ▸ ⟨len, nd⟩
      · exact h.formed l' (by simpa only [Board.note, update_of_ne e] using x)
    · rw [la] at x; split_ifs at x with e
      · obtain rfl := Option.some.inj x; exact e.1 ▸ m
      · exact h.mine k n u x
    · obtain ⟨u', y, z⟩ := h.chain k u (w u ▸ x)
      exact ⟨u', by rw [la, if_neg fun e => by rw [e.1, e.2, no] at y; cases y]; exact y, z⟩
  | step v =>
    have la (k n) : (B.note C M j (.step v) J).last k n = if k = j ∧ n = v.list.coin then some v else B.last k n := by
      simp only [Board.note, update_apply]; split_ifs <;> simp_all [update_apply]
    have w {k : p.Party} {u : View p} (x : k ∈ M.who (.step u)) : k ∈ B.who (.step u) ∨ k = j ∧ u = v := by
      rw [hw] at x; by_cases e : u = v
      · subst e; rw [update_self] at x; exact (mem_insert.1 x).symm.imp_right (⟨·, rfl⟩)
      · rw [update_of_ne (by simpa using e)] at x; exact .inl x
    have le : sent v ≤ v.steps.sum := a.1.2.2.2.2.2.2.2.2.2.2.1.le
    have cl {b L} (x : B.claimed b = some L) : (B.note C M j (.step v) J).claimed b = some L := by
      simp only [Board.note]; split_ifs with e
      · exact ((a.1.2.2.2.2.2.2.2.2.2.2.2.2.2 b e).resolve_left (by rw [x]; nofun)).symm.trans x
      · exact x
    have full (e : (v.list.signers \ C).erase j ⊆ B.who (.step v)) : v.list.signers \ C ⊆ M.who (.step v) := by
      rw [hw, update_self, subset_insert_iff]; exact e
    refine ⟨h.link_step F a hw ha, h.formed, fun k n u x => ?_, fun k u x => ?_, fun k u u' x y e e' => ?_, fun b n => ?_, fun n l hl d => ?_⟩
    · rw [la] at x; split_ifs at x with e
      · obtain rfl := Option.some.inj x; exact e.1 ▸ (mem_sdiff.1 (h.signer a.1)).1
      · exact h.mine k n u x
    · rw [la]; split_ifs with e
      · refine ⟨v, rfl, ?_⟩
        rcases w x with y | ⟨-, rfl⟩
        · have := h.earlier a.1 (e.1 ▸ y) e.2; omega
        · exact ⟨le_rfl, le_rfl⟩
      · exact h.chain k u ((w x).resolve_right fun y => e ⟨y.1, by rw [y.2]⟩)
    · rcases w x with x₁ | ⟨q₁, t₁⟩ <;> rcases w y with y₁ | ⟨q, t⟩
      · exact h.once k u u' x₁ y₁ e e'
      · rw [t] at e e'; have := (h.earlier a.1 (q ▸ x₁) e).2; omega
      · rw [t₁] at e e'; have := (h.earlier a.1 (q₁ ▸ y₁) e.symm).2; omega
      · rw [t₁, t]
    · by_cases q : O.xs b = none
      · have E : Ends C B j v J := by_contra fun c => n (by rwa [after, if_neg c])
        obtain ⟨i, o, rfl⟩ : ∃ i : Fin 16, J.Opens C B.toNotes j v i ∧ attemptAt v i = b :=
          by_contra fun c => n (by simpa only [after, if_pos E, dif_neg c] using q)
        exact ⟨v, i, full E.2, o.1, o.1.2.trans_le a.1.2.2.2.2.2.2.2.2.2.1, rfl,
          if_pos ⟨.inr o.2.1, v, J, .inl ⟨rfl, rfl⟩, i, o.1.2, o.2.2, rfl⟩⟩
      · obtain ⟨u, i, x, y, z, t, c⟩ := h.xs b q
        exact ⟨u, i, x.trans (grow _), y, z, t, cl c⟩
    · by_cases q : O.es n l = none
      · have E : Ends C B j v J := by_contra fun c => d (by rwa [after, if_neg c])
        have c : v.steps.length = 1 ∧ n = v.list.coin ∧ l ∈ v.list.signers := by_contra fun c => d (by simpa only [after, if_pos E, if_neg c] using q)
        exact ⟨v, c.1, c.2.1.symm, c.2.2, full E.2⟩
      · obtain ⟨u, x, y, z, t⟩ := h.es n l hl q
        exact ⟨u, x, y, z, t.trans (grow _)⟩

theorem leaves_mono {Q α : Type} {A : Q → Type} {P P' : α → Prop} {x : Prog Q A α} (h : Leaves P x) (m : ∀ a, P a → P' a) : Leaves P' x := by
  have := leaves_then h fun a e => (show Leaves P' (pure a : Prog Q A α) from m a e)
  rwa [bind_pure] at this
theorem kept_of (blind : Blind) : Kept' := fun p R C C' ε F => by
  refine ⟨fun t O => Inv C C' t.1 t.2 O, ⟨fun c _ => ?_, nofun, nofun, nofun, nofun, fun _ n => absurd rfl n, fun _ _ _ n => absurd rfl n⟩,
    fun x ⟨B, S⟩ O h => leaves_mono (follows x B S) fun r e => ?_, fun x ⟨B, S⟩ O h b hb n => ?_, fun x ⟨B, S⟩ O h c f => ?_,
    fun x ⟨B, S⟩ O h ω => ?_⟩
  · simp [Offs.Opens]
  · rcases e with ⟨n, e⟩ | ⟨c, e₁, e₂⟩ | ⟨j, l, J, M, rfl, a, hw, ha, e⟩
    · have : after C O B x = O := (after_cases O B x).resolve_right fun ⟨_, _, _, q, E⟩ => n (q ▸ E.1)
      rw [e, this]; exact ⟨{ h with }, .inl rfl⟩
    · have : after C O B x = O := (after_cases O B x).resolve_right fun ⟨_, _, _, q, _⟩ => by rw [q] at c; cases c
      rw [this, e₁]
      rcases e₂ with e₂ | ⟨g, e₂, n, m⟩ <;> rw [e₂]
      · exact ⟨h, .inl rfl⟩
      · refine ⟨{ h with }, .inr ⟨c, rfl, g, rfl, fun o => n ((h.link _ fun _ _ q => ?_).2 o), m⟩⟩
        rw [q] at m; exact m
    · rw [e]
      refine ⟨h.send F a hw ha, .inl ?_⟩
      refine Eq.trans ?_ (opened_naming J l S).2
      cases l with
      | step v => simp only [Side.closing]; split_ifs <;> rfl
      | _ => rfl
  · cases b with
    | gate m l => exact congrArg (Option.map _) (h.keeps_es F.sub x (n := m) (l := l) hb fun q => n (Option.map_eq_none_iff.2 q))
    | lab a g | beta a g => exact congrArg (Option.map _) (h.keeps_xs x (a := a) fun q => n (Option.map_eq_none_iff.2 q))
  · have key {a} {P : Residues p × Bool → Prop} : (∃ y ∈ O.xs a, P y) → ∃ y ∈ (after C O B x).xs a, P y := fun ⟨y, m, q⟩ =>
      ⟨y, (h.keeps_xs x (by rw [Option.mem_def.1 m]; nofun)).trans m, q⟩
    cases c with
    | seed | turn => exact f.imp_right key
    | pair => exact f.imp_right (Or.imp_right key)
  · rw [fix_full, fix_full]; exact blind p R C C' ε B S O x ω F h.link h.formed

end MoulinTables.Two.Wire.Locks.Rare
