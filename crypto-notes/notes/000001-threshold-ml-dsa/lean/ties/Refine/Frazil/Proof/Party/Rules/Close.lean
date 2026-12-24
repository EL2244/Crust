import Refine.Frazil.Proof.Party.Rules.After
/-! # Lists that close -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.stock (Held Ready Mark)
open Common (Bytes)
variable {p : Profile} {j : ℕ} {m : Memory}

def freed (fr : Prop) : Option Mark := if fr then some .Free else none
theorem leave_eq (fr : Prop) (s : Store) (x : Ident × Ident) : leave p fr s x =
    if Three p then (s.markAttempt x.1 (freed fr)).markKit x.2 (if s.kitMark x.2 = some .Masked then none else freed fr)
    else s.markAttempt x.1 (freed fr) := rfl
theorem attemptMark_leave (fr : Prop) (s : Store) {x : Ident × Ident} {y : Ident} (hx : x.1.1.length = 64) (hy : y.1.length = 64) :
    (leave p fr s x).attemptMark y = if y = x.1 then (s.attemptMark y).bind fun _ => freed fr else s.attemptMark y := by
  rw [leave_eq]
  by_cases t : Three p <;> simp only [t, if_true, if_false, attemptMark_markKit, attemptMark_markAttempt s hx hy] <;> split <;> simp_all
theorem kitMark_leave (t : Three p) (fr : Prop) (s : Store) {x : Ident × Ident} {y : Ident} (hx : x.2.1.length = 64) (hy : y.1.length = 64) :
    (leave p fr s x).kitMark y = if y = x.2 then (s.kitMark y).bind fun a => if a = .Masked then none else freed fr
      else s.kitMark y := by
  rw [leave_eq]
  simp only [if_pos t, kitMark_markKit _ hx hy, kitMark_markAttempt]
  split
  · subst y; cases s.kitMark x.2 <;> simp
  · rfl
theorem zip_keys {α β : Type} (f : α → β) (l : List α) (n : ℕ) : (l.zipIdx n).map (fun a => f a.1) = l.map f := by
  rw [show (fun a : α × ℕ => f a.1) = f ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]
theorem zip_fst {α β : Type} (l : List (α × β)) : l.zipIdx.map (fun a => a.1.1) = l.map (·.1) := zip_keys (·.1) l 0
theorem zip_snd {α β : Type} (l : List (α × β)) : l.zipIdx.map (fun a => a.1.2) = l.map (·.2) := zip_keys (·.2) l 0
theorem mem_zip {α : Type} {l : List α} {a : α × ℕ} (h : a ∈ l.zipIdx) : a.1 ∈ l ∧ a.2 < l.length := by
  have := List.mem_zipIdx_iff_getElem?.1 h
  exact ⟨List.mem_of_getElem? this, (List.getElem?_eq_some_iff.1 this).1⟩

theorem Owned.perm {s : Store} {L L' : List Opened} (h : Owned p ⟨s, L⟩) (e : L'.Perm L) : Owned p ⟨s, L'⟩ :=
  ⟨fun o ho => h.names o (e.subset ho), ⟨(e.flatMap_right _).nodup_iff.2 h.attempts.1, fun o ho => h.attempts.2 o (e.subset ho)⟩,
    fun t => ⟨(e.flatMap_right _).nodup_iff.2 (h.kits t).1, fun o ho => (h.kits t).2 o (e.subset ho)⟩⟩

/-- The memory after the positions are left, before the sweep. -/
def left (p : Profile) (keep : ℕ) (s : Store) (o : Opened) : Store := o.positions.zipIdx.foldl (fun s x => leave p (keep ≤ x.2) s x.1) s
section
variable {s : Store} {o : Opened} {L : List Opened} (h : Owned p ⟨s, o :: L⟩) (keep : ℕ)
include h
theorem Owned.first : (o.positions.map (·.1)).Nodup ∧ (L.flatMap (·.positions.map (·.1))).Nodup ∧
    ∀ o' ∈ L, ∀ x ∈ o'.positions, x.1 ∉ o.positions.map (·.1) := by
  have := h.attempts.1
  simp only [List.flatMap_cons, List.nodup_append] at this
  exact ⟨this.1, this.2.1, fun o' ho x hx c => this.2.2 _ c _ (List.mem_flatMap.2 ⟨o', ho, List.mem_map_of_mem hx⟩) rfl⟩
theorem Owned.second (t : Three p) : (o.positions.map (·.2)).Nodup ∧ (L.flatMap (·.positions.map (·.2))).Nodup ∧
    ∀ o' ∈ L, ∀ x ∈ o'.positions, x.2 ∉ o.positions.map (·.2) := by
  have := (h.kits t).1
  simp only [List.flatMap_cons, List.nodup_append] at this
  exact ⟨this.1, this.2.1, fun o' ho x hx c => this.2.2 _ c _ (List.mem_flatMap.2 ⟨o', ho, List.mem_map_of_mem hx⟩) rfl⟩
theorem left_attempt_out {y : Ident} (hy : y.1.length = 64) (n : y ∉ o.positions.map (·.1)) : (left p keep s o).attemptMark y = s.attemptMark y :=
  fold_out Store.attemptMark _ (·.1.1) (fun a v => v.bind fun _ => freed (keep ≤ a.2))
    (fun s _ _ hx hy => attemptMark_leave _ s hx hy) _ (fun a ha => (h.names o (.head _) _ (mem_zip ha).1).1) s hy (by rwa [zip_fst])
theorem left_attempt_in {x} (hx : x ∈ o.positions.zipIdx) :
    (left p keep s o).attemptMark x.1.1 = if x.2 < keep then none else some .Free := by
  rw [left, fold_in Store.attemptMark _ (·.1.1) (fun a v => v.bind fun _ => freed (keep ≤ a.2))
    (fun s _ _ hx hy => attemptMark_leave _ s hx hy) _ (fun a ha => (h.names o (.head _) _ (mem_zip ha).1).1)
    (by rw [zip_fst]; exact h.first.1) s hx, h.attempts.2 o (.head _) _ (mem_zip hx).1]
  by_cases c : x.2 < keep <;> simp [c, freed, not_le.2, not_lt.1]
theorem left_kit_out (t : Three p) {y : Ident} (hy : y.1.length = 64) (n : y ∉ o.positions.map (·.2)) :
    (left p keep s o).kitMark y = s.kitMark y :=
  fold_out Store.kitMark _ (·.1.2) (fun a v => v.bind fun k => if k = .Masked then none else freed (keep ≤ a.2))
    (fun s _ _ hx hy => kitMark_leave t _ s hx hy) _ (fun a ha => (h.names o (.head _) _ (mem_zip ha).1).2) s hy (by rwa [zip_snd])
theorem left_kit_in (t : Three p) {x} (hx : x ∈ o.positions.zipIdx) :
    (left p keep s o).kitMark x.1.2 = if x.2 < max keep o.picks.length then none else some .Free := by
  rw [left, fold_in Store.kitMark _ (·.1.2) (fun a v => v.bind fun k => if k = .Masked then none else freed (keep ≤ a.2))
    (fun s _ _ hx hy => kitMark_leave t _ s hx hy) _ (fun a ha => (h.names o (.head _) _ (mem_zip ha).1).2)
    (by rw [zip_snd]; exact (h.second t).1) s hx, (h.kits t).2 o (.head _) _ hx]
  by_cases c : x.2 < keep <;> by_cases d : x.2 < o.picks.length <;> simp [c, d, freed, not_le.2, not_lt.1]
theorem forget_owned : Owned p ⟨forget p keep s o, L⟩ := by
  refine ⟨fun o' ho => h.names o' (.tail _ ho), ⟨h.first.2.1, fun o' ho x hx => attemptMark_sweep ?_⟩,
    fun t => ⟨(h.second t).2.1, fun o' ho x hx => kitMark_sweep ?_⟩⟩
  · exact (left_attempt_out h keep (h.names o' (.tail _ ho) x hx).1 (h.first.2.2 o' ho x hx)).trans (h.attempts.2 o' (.tail _ ho) x hx)
  · exact (left_kit_out h keep t (h.names o' (.tail _ ho) _ (mem_zip hx).1).2 ((h.second t).2.2 o' ho _ (mem_zip hx).1)).trans
      ((h.kits t).2 o' (.tail _ ho) x hx)
theorem left_fol {c : Prop} (hc : ∀ i < o.positions.length, keep ≤ i → c) :
    Fol (move c .Listed .Free) (move c .Listed .Free) s (left p keep s o) := by
  have cm : Comp (move c .Listed .Free) (move c .Listed .Free) (move c .Listed .Free) := comp_move (by simp)
  refine fol_fold cm cm _ (fun s (l : List ((Ident × Ident) × ℕ)) => (∀ x ∈ l, (x.1.1.1.length = 64 ∧ x.1.2.1.length = 64) ∧ (keep ≤ x.2 → c) ∧
      s.attemptMark x.1.1 = some .Listed ∧ (Three p → s.kitMark x.1.2 = some .Listed ∨ s.kitMark x.1.2 = some .Masked)) ∧
      (l.map (·.1.1)).Nodup ∧ (Three p → (l.map (·.1.2)).Nodup)) ?_ _ s
    ⟨fun x hx => ⟨h.names o (.head _) _ (mem_zip hx).1, hc _ (mem_zip hx).2, h.attempts.2 o (.head _) _ (mem_zip hx).1, fun t => ?_⟩,
      by rw [zip_fst]; exact h.first.1, fun t => by rw [zip_snd]; exact (h.second t).1⟩
  · rintro s a l ⟨h1, h2, h3⟩
    obtain ⟨n, k, ma, mk⟩ := h1 a (.head _)
    simp only [List.map_cons, List.nodup_cons] at h2 h3
    have fa : Fol (move c .Listed .Free) (move c .Listed .Free) s (s.markAttempt a.1.1 (freed (keep ≤ a.2))) :=
      fol_markAttempt _ _ _ fun b hb d hd => by
        unfold freed at hd
        split at hd
        · exact .inr ⟨k ‹_›, Option.some.inj (hb.symm.trans ma), (Option.some.inj hd).symm⟩
        · cases hd
    refine ⟨?_, fun x hx => ?_, h2.2, fun t => (h3 t).2⟩
    · rw [leave_eq]
      by_cases t : Three p <;> simp only [t, if_true, if_false]
      · refine fa.trans cm cm (fol_markKit _ _ _ fun b hb d hd => ?_)
        rw [kitMark_markAttempt] at hb
        rcases mk t with e | e
        · rw [e, if_neg (by simp), freed] at hd
          split at hd
          · exact .inr ⟨k ‹_›, Option.some.inj (hb.symm.trans e), (Option.some.inj hd).symm⟩
          · cases hd
        · rw [if_pos e] at hd; cases hd
      · exact fa
    · obtain ⟨n', k', ma', mk'⟩ := h1 x (.tail _ hx)
      refine ⟨n', k', ?_, fun t => ?_⟩
      · rw [attemptMark_leave _ _ n.1 n'.1, if_neg fun e : x.1.1 = a.1.1 => h2.1 (e ▸ List.mem_map_of_mem hx), ma']
      · rw [kitMark_leave t _ _ n.2 n'.2, if_neg fun e : x.1.2 = a.1.2 => (h3 t).1 (e ▸ List.mem_map_of_mem hx)]
        exact mk' t
  · rw [(h.kits t).2 o (.head _) x hx]
    split <;> simp
theorem forget_fol {c : Prop} (hc : ∀ i < o.positions.length, keep ≤ i → c) :
    Fol (move c .Listed .Free) (move c .Listed .Free) s (forget p keep s o) :=
  (left_fol h keep hc).trans (comp_move (by simp)) (comp_move (by simp)) (fol_sweep _)
end

abbrev Never : Rel := fun _ _ => False
theorem Fol.never {a b s s'} (x : Fol (move False a b) (move False a b) s s') : Fol Never Never s s' :=
  x.mono (fun _ _ h => h.1) fun _ _ h => h.1
theorem Fol.any {A K s s'} (x : Fol Never Never s s') : Fol A K s s' := x.mono (fun _ _ h => h.elim) fun _ _ h => h.elim
theorem free_sent {c : Prop} (a b : Mark) (h : move c .Listed .Free a b) : a ≠ .Sent ∧ b ≠ .Sent := by
  obtain ⟨-, rfl, rfl⟩ := h; simp

theorem perm_at {α : Type} {l : List α} {i : ℕ} {o : α} (e : l[i]? = some o) : (o :: l.eraseIdx i).Perm l := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact List.getElem_cons_eraseIdx_perm h
theorem close_step (h : FitMemory p j m) (i keep : ℕ) {c : Prop} (hc : keep < 16 → c) :
    Fol (move c .Listed .Free) (move c .Listed .Free) m.store (m.close p i keep).store ∧ FitMemory p j (m.close p i keep) := by
  unfold Memory.close
  rcases e : m.lists[i]? with _ | o
  · exact ⟨.refl _, h⟩
  · have ow : Owned p ⟨m.store, o :: m.lists.eraseIdx i⟩ := h.owned.perm (perm_at e)
    have n := (h.lists.2 o (List.mem_of_getElem? e)).picks.2.1
    have f := forget_fol ow keep (c := c) fun i hi hk => hc (by omega)
    exact ⟨f, f.fit free_sent h.store, ⟨(List.length_eraseIdx_le ..).trans h.lists.1,
      fun o' ho => h.lists.2 o' (List.mem_of_mem_eraseIdx ho)⟩, forget_owned ow keep⟩
theorem close_never (h : FitMemory p j m) (i : ℕ) : Fol Never Never m.store (m.close p i 16).store :=
  (close_step h i 16 (c := False) (by omega)).1.never
theorem forget_all (A B : List Opened) (s : Store) (h : Owned p ⟨s, A ++ B⟩) (n : ∀ o ∈ A, o.positions.length ≤ 16) :
    Fol Never Never s (A.foldl (forget p 16) s) ∧ Owned p ⟨A.foldl (forget p 16) s, B⟩ := by
  induction A generalizing s with
  | nil => exact ⟨.refl _, h⟩
  | cons o A ih =>
    have := n o (.head _)
    obtain ⟨a, b⟩ := ih _ (forget_owned h 16) fun o' ho => n o' (.tail _ ho)
    exact ⟨(forget_fol h 16 (c := False) fun i _ _ => by omega).never.trans comp_never comp_never a, b⟩
theorem closeAll_step (h : FitMemory p j m) (hit : Opened → Prop) :
    Fol Never Never m.store (m.closeAll p hit).store ∧ FitMemory p j (m.closeAll p hit) := by
  obtain ⟨a, b⟩ := forget_all (m.lists.filter hit) (m.lists.filter (¬ hit ·)) m.store
    (h.owned.perm (by simpa using List.filter_append_perm (fun o => decide (hit o)) m.lists))
    fun o ho => (h.lists.2 o (List.mem_of_mem_filter ho)).picks.2.1
  exact ⟨a, a.fit (by simp) h.store, ⟨(List.length_filter_le ..).trans h.lists.1, fun o ho => h.lists.2 o (List.mem_of_mem_filter ho)⟩, b⟩
theorem closeNamed_step (h : FitMemory p j m) (b : Bytes) :
    Fol Never Never m.store (m.closeNamed p b).store ∧ FitMemory p j (m.closeNamed p b) := by
  unfold Memory.closeNamed
  dsimp only
  split
  · rcases m.find _ with _ | i
    · exact ⟨.refl _, h⟩
    · exact ⟨close_never h i, (close_step h i 16 (c := True) fun _ => trivial).2⟩
  · exact ⟨.refl _, h⟩

end Refine.Frazil.Holder
