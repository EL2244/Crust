import MoulinTables.Proof.Wire.Locks.Views

/-! # What the rules of the board keep: chains of views, one release of a kit, and the keys that are open -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} (C : Finset p.Party)

/-- All honest signers have sent on the view. -/
def Complete (B : Board R) (v : View p) (J : Job R) : Prop := B.jobs (.step v) = some J ∧ v.list.signers \ C ⊆ B.who (.step v)
/-- What the rules ask of a view and its job. -/
structure Formed (v : View p) (J : Job R) : Prop where
  card : #v.list.signers = p.T
  short : v.list.positions.length ≤ 16
  nodup : v.list.items.Nodup
  fine : J.Fine v.list
  steps : v.steps ≠ []
  fits : (v.steps.map (·.2)).sum ≤ v.list.positions.length
  chals : J.setting.chals.length = (v.steps.map (·.2)).sum
  replies : (v.steps.flatMap (·.1)).length = done v
/-- The invariant of a board `B` with the open keys `U`. -/
structure Inv (B : Board R) (U : Set (Key p)) : Prop where
  opened : ∀ c, c ∈ U ↔ ∃ v J, Complete C B v J ∧ c ∈ shows J v
  job : ∀ l J, B.jobs l = some J → ∃ j, j ∈ B.who l
  listed : ∀ j l, j ∈ B.who (.list l) → j ∈ l.signers \ C ∧ #l.signers = p.T ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
    (∃ J, B.jobs (.list l) = some J ∧ B.bases l = some J ∧ J.setting.chals = [] ∧ J.Fine l) ∧
    ∃ w, B.last j l.coin = some w ∧ w.list = l
  stepped : ∀ j v, j ∈ B.who (.step v) → j ∈ v.list.signers \ C ∧ j ∈ B.who (labelOf (before v)) ∧ j ∈ B.who (.list v.list) ∧
    (∃ J, B.jobs (.step v) = some J ∧ Formed v J ∧ B.bases v.list = some J.base ∧
      ∀ J' ∈ B.jobs (labelOf (before v)), J'.setting.chals = J.setting.chals.take (done v)) ∧
    (∃ w, B.last j v.list.coin = some w ∧ w.list = v.list ∧ w.toss = v.toss ∧ v.steps <+: w.steps) ∧
    ∀ i, Masked v i → (position v i).kit ∈ B.masked j
  lasts : ∀ j n w, B.last j n = some w → w.list.coin = n ∧ j ∈ B.who (labelOf w) ∧ (w.steps = [] → w = { list := w.list })
  once : ∀ j v v' i i', j ∈ B.who (.step v) → j ∈ B.who (.step v') → Masked v i → Masked v' i' → (position v i).kit = (position v' i').kit → v = v' ∧ i = i'
/-- The open keys after a message. -/
def after (B : Board R) (U : Set (Key p)) (j : p.Party) (J : Job R) : Label p → Set (Key p)
  | .step v => if v.list.signers \ C ⊆ insert j (B.who (.step v)) then U ∪ {c ∈ shows J v | c.In v} else U
  | _ => U
variable {C} {B : Board R} {U : Set (Key p)} {v v' : View p} {J J' : Job R} {j g : p.Party} {i i' : ℕ}

theorem Inv.start : Inv C ({} : Board R) ∅ :=
  ⟨fun _ => ⟨nofun, fun ⟨_, _, c, _⟩ => nomatch c.1⟩, nofun, nofun, nofun, nofun, nofun⟩
theorem Formed.lt (f : Formed v J) (r : Released v i) : i < 16 ∧ kitOf v i = (position v i).kit := by
  have : i < 16 := r.2.trans_le ((done_le_total v).trans (f.fits.trans f.short))
  exact ⟨this, by simp [kitOf, Fin.ofNat, Nat.mod_eq_of_lt this]⟩
theorem Formed.shows_in (f : Formed v J) {c : Key p} (h : c ∈ shows J v) : c.In v := by
  cases c with
  | gate n l => exact h.1
  | guard κ l => exact ⟨⟨sent v, (f.lt ⟨le_rfl, h.2.2.1⟩).1⟩, h.1.symm⟩
  | rej κ l | acc κ l => obtain ⟨-, i, r, e, -⟩ := h; exact ⟨⟨i, (f.lt r).1⟩, e⟩
theorem Inv.formed' (h : Inv C B U) (a : B.Allows C (.send j (.step v) J)) : Formed v J ∧ j ∈ v.list.signers \ C ∧
    j ∈ B.who (labelOf (before v)) ∧ j ∈ B.who (.list v.list) := by
  obtain ⟨-, -, -, ne, la, -, ba, fits, ch, -, re, -⟩ := a
  have w := (h.lasts _ _ _ la).2.1
  have l : j ∈ B.who (.list v.list) := by
    by_cases z : (before v).steps = []
    · rwa [labelOf, if_pos z, before_list] at w
    · rw [labelOf_step z] at w; simpa using (h.stepped _ _ w).2.2.1
  obtain ⟨a, b, c, d, ⟨J', -, e, -, f⟩, -⟩ := h.listed _ _ l
  obtain rfl : J' = J.base := Option.some.inj (e.symm.trans ba)
  exact ⟨⟨b, c, d, f, ne, fits, ch, re⟩, a, w, l⟩
theorem Inv.formed (h : Inv C B U) (a : B.Allows C (.send j (.step v) J)) : Formed v J ∧ j ∈ v.list.signers \ C :=
  ⟨(h.formed' a).1, (h.formed' a).2.1⟩
/-- A message keeps the invariant, whatever else the notes hold. -/
theorem Inv.send (h : Inv C B U) {l : Label p} (a : B.Allows C (.send j l J)) {M : Notes R} (hM : M.who = update B.who l (insert j (B.who l))) :
    Inv C (B.note M j l J) (after C B U j J l) := by
  set B' := B.note M j l J with hB
  have who (k l') : k ∈ B'.who l' ↔ k ∈ B.who l' ∨ (l' = l ∧ k = j) := by
    have : B'.who = M.who := by cases l <;> rfl
    rw [this, hM]; by_cases e : l' = l
    · subst e; simp [or_comm]
    · simp [e]
  have jobs : B'.jobs = update B.jobs l (some J) := by cases l <;> rfl
  have up {l' J'} (e : B.jobs l' = some J') : B'.jobs l' = some J' := by
    rw [jobs]; by_cases z : l' = l
    · subst z; rcases a.2.2.1 with y | y <;> simp_all
    · rwa [update_of_ne z]
  have dn {l' J' k} (w : k ∈ B.who l') (e : B'.jobs l' = some J') (t : ∃ J'', B.jobs l' = some J'') : B.jobs l' = some J' := by
    obtain ⟨J'', t⟩ := t; rw [up t] at e; exact e ▸ t
  have had {l' k} (w : k ∈ B.who (labelOf l')) : ∃ J'', B.jobs (labelOf l') = some J'' := by
    unfold labelOf at w ⊢; split_ifs at w ⊢
    · obtain ⟨J'', t, -⟩ := (h.listed _ _ w).2.2.2.2.1; exact ⟨_, t⟩
    · obtain ⟨J'', t, -⟩ := (h.stepped _ _ w).2.2.2.1; exact ⟨_, t⟩
  have op (c) : (∃ v J', Complete C B' v J' ∧ c ∈ shows J' v) ↔
      c ∈ U ∨ ∃ v, l = .step v ∧ v.list.signers \ C ⊆ insert j (B.who l) ∧ c ∈ shows J v := by
    rw [h.opened]
    refine ⟨fun ⟨v, J', c₁, s⟩ => ?_, fun x => x.elim (fun ⟨v, J', c₁, s⟩ => ⟨v, J', ⟨up c₁.1, fun k hk => (who _ _).2 (.inl (c₁.2 hk))⟩, s⟩)
      fun ⟨v, e, c₁, s⟩ => ⟨v, J, ⟨by rw [jobs, e, update_self], fun k hk => (who _ _).2 (by simpa [e, or_comm] using c₁ hk)⟩, s⟩⟩
    by_cases e : Label.step v = l
    · subst e
      obtain rfl : J = J' := by simpa [jobs] using c₁.1
      exact .inr ⟨v, rfl, fun k hk => by simpa [or_comm] using (who _ _).1 (c₁.2 hk), s⟩
    · exact .inl ⟨v, J', ⟨by simpa [jobs, e] using c₁.1, fun k hk => by simpa [e] using (who _ _).1 (c₁.2 hk)⟩, s⟩
  have job (l' J') (e : B'.jobs l' = some J') : ∃ k, k ∈ B'.who l' := by
    by_cases z : l' = l
    · exact ⟨j, (who _ _).2 (.inr ⟨z, rfl⟩)⟩
    · obtain ⟨k, hk⟩ := h.job l' J' (by simpa [jobs, z] using e); exact ⟨k, (who _ _).2 (.inl hk)⟩
  have once {k v v' i i'} (x : k ∈ B.who (.step v)) (y : k ∈ B.who (.step v')) := h.once k v v' i i' x y
  cases l with
  | commit n =>
    have w₁ (k l') : k ∈ B'.who (.list l') ↔ k ∈ B.who (.list l') := by simp [who]
    have w₂ (k v) : k ∈ B'.who (.step v) ↔ k ∈ B.who (.step v) := by simp [who]
    refine ⟨fun c => by simp [op, after], job, fun k l' x => ?_, fun k v x => ?_, fun k n w e => ?_, fun k v v' i i' x y => once ((w₂ ..).1 x) ((w₂ ..).1 y)⟩
    · obtain ⟨x₁, x₂, x₃, x₄, ⟨J', y, z⟩, x₅⟩ := h.listed k l' ((w₁ ..).1 x); exact ⟨x₁, x₂, x₃, x₄, ⟨J', up y, z⟩, x₅⟩
    · obtain ⟨x₁, x₂, x₃, ⟨J', y, z₁, z₂, z₃⟩, x₅⟩ := h.stepped k v ((w₂ ..).1 x)
      exact ⟨x₁, (who ..).2 (.inl x₂), (who ..).2 (.inl x₃), ⟨J', up y, z₁, z₂, fun J'' e => z₃ J'' (dn x₂ e (had x₂))⟩, x₅⟩
    · obtain ⟨x₁, x₂, x₃⟩ := h.lasts k n w e; exact ⟨x₁, (who ..).2 (.inl x₂), x₃⟩
  | list l =>
    obtain ⟨hj, -, -, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := a
    have w₂ (k v) : k ∈ B'.who (.step v) ↔ k ∈ B.who (.step v) := by simp [who]
    have ba {l' J'} (e : B.bases l' = some J') : B'.bases l' = some J' := by
      show update B.bases l (some J) l' = _
      by_cases z : l' = l
      · subst z; rcases a₈ with y | y <;> simp_all
      · rwa [update_of_ne z]
    have la (k n) : B'.last k n = if k = j ∧ n = l.coin then some { list := l } else B.last k n := by
      show update B.last j (update (B.last j) l.coin (some { list := l })) k n = _
      by_cases z : k = j <;> simp [z, update_apply]
    have lu {k n w} (e : B.last k n = some w) : B'.last k n = some w := by
      rw [la, if_neg]; exact e; rintro ⟨rfl, rfl⟩; rw [a₅] at e; cases e
    refine ⟨fun c => by simp [op, after], job, fun k l' x => ?_, fun k v x => ?_, fun k n w e => ?_, fun k v v' i i' x y => once ((w₂ ..).1 x) ((w₂ ..).1 y)⟩
    · rcases (who ..).1 x with x | ⟨e, rfl⟩
      · obtain ⟨x₁, x₂, x₃, x₄, ⟨J', y, z, z'⟩, w, x₅, x₆⟩ := h.listed k l' x; exact ⟨x₁, x₂, x₃, x₄, ⟨J', up y, ba z, z'⟩, w, lu x₅, x₆⟩
      · cases e
        exact ⟨mem_sdiff.2 ⟨a₁, hj⟩, a₂, a₃, a₄, ⟨J, by simp [jobs], update_self l _ B.bases, a₆, a₇⟩, _, by rw [la, if_pos ⟨rfl, rfl⟩], rfl⟩
    · obtain ⟨x₁, x₂, x₃, ⟨J', y, z₁, z₂, z₃⟩, ⟨w, x₅, x₆⟩, x₇⟩ := h.stepped k v ((w₂ ..).1 x)
      exact ⟨x₁, (who ..).2 (.inl x₂), (who ..).2 (.inl x₃), ⟨J', up y, z₁, ba z₂, fun J'' e => z₃ J'' (dn x₂ e (had x₂))⟩, ⟨w, lu x₅, x₆⟩, x₇⟩
    · rw [la] at e; split_ifs at e with z
      · obtain ⟨rfl, rfl⟩ := z; cases e; exact ⟨rfl, (who ..).2 (.inr ⟨by simp [labelOf], rfl⟩), fun _ => rfl⟩
      · obtain ⟨x₁, x₂, x₃⟩ := h.lasts k n w e; exact ⟨x₁, (who ..).2 (.inl x₂), x₃⟩
  | step v =>
    obtain ⟨f, hj, wb, wl⟩ := h.formed' a
    obtain ⟨-, fresh, -, ne, a₁, -, a₂, -, -, a₃, -, -, a₄⟩ := a
    have w₁ (k l') : k ∈ B'.who (.list l') ↔ k ∈ B.who (.list l') := by simp [who]
    have la (k n) : B'.last k n = if k = j ∧ n = v.list.coin then some v else B.last k n := by
      show update B.last j (update (B.last j) v.list.coin (some v)) k n = _
      by_cases z : k = j <;> simp [z, update_apply]
    have ma {k κ} (e : κ ∈ B.masked k) : κ ∈ B'.masked k := by
      show κ ∈ update B.masked j _ k
      by_cases z : k = j
      · subst z; rw [update_self]; exact .inl e
      · rwa [update_of_ne z]
    have old {v' i i'} (y : j ∈ B.who (.step v')) (m : Masked v i) (m' : Masked v' i') : (position v i).kit ≠ (position v' i').kit :=
      fun e => a₄ i m (e ▸ (h.stepped _ _ y).2.2.2.2.2 i' m')
    refine ⟨fun c => ?_, job, fun k l' x => ?_, fun k u x => ?_, fun k n w e => ?_, fun k u u' i i' x y m m' e => ?_⟩
    · rw [op, after]; split_ifs with z
      · exact or_congr_right ⟨fun x => ⟨v, rfl, z, x.1⟩, fun ⟨_, e, _, s⟩ => by cases e; exact ⟨s, f.shows_in s⟩⟩
      · exact ⟨.inl, fun x => x.elim id fun ⟨_, e, y, _⟩ => by cases e; exact absurd y z⟩
    · obtain ⟨x₁, x₂, x₃, x₄, ⟨J', y, z⟩, w, x₅, x₆⟩ := h.listed k l' ((w₁ ..).1 x)
      refine ⟨x₁, x₂, x₃, x₄, ⟨J', up y, z⟩, ?_⟩
      rw [la]; split_ifs with c
      · obtain ⟨rfl, c⟩ := c; rw [c, a₁] at x₅; cases x₅; exact ⟨v, rfl, by simpa using x₆⟩
      · exact ⟨w, x₅, x₆⟩
    · rcases (who ..).1 x with x | ⟨e, rfl⟩
      · obtain ⟨x₁, x₂, x₃, ⟨J', y, z₁, z₂, z₃⟩, ⟨w, x₅, x₆, x₇, x₈⟩, x₉⟩ := h.stepped k u x
        refine ⟨x₁, (who ..).2 (.inl x₂), (who ..).2 (.inl x₃), ⟨J', up y, z₁, z₂, fun J'' e => z₃ J'' (dn x₂ e (had x₂))⟩, ?_, fun i m => ma (x₉ i m)⟩
        rw [la]; split_ifs with c
        · obtain ⟨rfl, c⟩ := c; rw [c, a₁] at x₅; cases x₅
          have z : (before v).steps ≠ [] := fun z => z₁.steps (List.prefix_nil.1 (z ▸ x₈))
          exact ⟨v, rfl, by simpa using x₆, (before_toss z).symm.trans x₇, x₈.trans (Ext.before z).steps⟩
        · exact ⟨w, x₅, x₆, x₇, x₈⟩
      · cases e
        refine ⟨hj, (who ..).2 (.inl wb), (who ..).2 (.inl wl), ⟨J, by simp [jobs], f, a₂, fun J'' e => a₃ J'' (dn wb e (had wb))⟩,
          ⟨v, by rw [la, if_pos ⟨rfl, rfl⟩], rfl, rfl, List.prefix_rfl⟩, fun i m => ?_⟩
        show _ ∈ update B.masked k _ k
        rw [update_self]; exact .inr ⟨i, m, rfl⟩
    · rw [la] at e; split_ifs at e with z
      · obtain ⟨rfl, rfl⟩ := z; cases e; exact ⟨rfl, (who ..).2 (.inr ⟨labelOf_step ne, rfl⟩), fun z => absurd z ne⟩
      · obtain ⟨x₁, x₂, x₃⟩ := h.lasts k n w e; exact ⟨x₁, (who ..).2 (.inl x₂), x₃⟩
    · rcases (who ..).1 x with x' | ⟨e₁, e₀⟩ <;> rcases (who ..).1 y with y' | ⟨e₂, e₃⟩
      · exact once x' y' m m' e
      · cases e₂; exact absurd e.symm (old (e₃ ▸ x') m' m)
      · cases e₁; exact absurd e (old (e₀ ▸ y') m m')
      · cases e₁; cases e₂; exact ⟨rfl, kit_inj f.nodup (m.2.trans_le f.fits) (m'.2.trans_le f.fits) e⟩
/-- The invariant reads neither the sums nor the values that were set. -/
theorem Inv.congr (h : Inv C B U) {B' : Board R} (w : B'.who = B.who) (e : B'.jobs = B.jobs) (b : B'.bases = B.bases) (l : B'.last = B.last)
    (m : B'.masked = B.masked) : Inv C B' U :=
  ⟨by simpa only [Complete, w, e] using h.opened, by simpa only [w, e] using h.job, by simpa only [w, e, b, l] using h.listed,
    by simpa only [w, e, b, l, m] using h.stepped, by simpa only [w, l] using h.lasts, by simpa only [w] using h.once⟩
/-- The sender has sent on the view, or may send on it now. -/
def At (C : Finset p.Party) (B : Board R) (j : p.Party) (v : View p) (J : Job R) : Prop :=
  (j ∈ B.who (.step v) ∧ B.jobs (.step v) = some J) ∨ B.Allows C (.send j (.step v) J)
theorem At.facts (h : Inv C B U) (a : At C B j v J) : Formed v J ∧ j ∈ v.list.signers \ C ∧ j ∈ B.who (labelOf (before v)) ∧
    B.bases v.list = some J.base ∧ ∀ J' ∈ B.jobs (labelOf (before v)), J'.setting.chals = J.setting.chals.take (done v) := by
  rcases a with ⟨w, e⟩ | a
  · obtain ⟨x₁, x₂, -, ⟨J', y, z⟩, -⟩ := h.stepped j v w
    obtain rfl : J' = J := Option.some.inj (y.symm.trans e)
    exact ⟨z.1, x₁, x₂, z.2⟩
  · obtain ⟨f, x₁, x₂, -⟩ := h.formed' a
    exact ⟨f, x₁, x₂, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.2.1⟩
theorem Inv.at (h : Inv C B U) (w : j ∈ B.who (.step v)) : ∃ J, At C B j v J ∧ B.jobs (.step v) = some J :=
  let ⟨J, e, _⟩ := (h.stepped j v w).2.2.2.1; ⟨J, .inl ⟨w, e⟩, e⟩
/-- The jobs of two views agree on what the earlier one reads. -/
def Along (w : View p) (J' J : Job R) : Prop := J'.base = J.base ∧ J'.setting.chals = J.setting.chals.take (total w)
/-- The party has sent on each earlier view, on a job that agrees. -/
theorem At.down (h : Inv C B U) (a : At C B j v J) {w : View p} (e : Ext w (before v)) :
    j ∈ B.who (.step w) ∧ ∃ J', B.jobs (.step w) = some J' ∧ Along w J' J := by
  induction v using views_ind generalizing J with
  | h v ih =>
    obtain ⟨f, -, x, ba, ch⟩ := a.facts h
    have ne : (before v).steps ≠ [] := fun z => e.ne (List.prefix_nil.1 (z ▸ e.steps))
    rw [labelOf_step ne] at x ch
    obtain ⟨J₁, a₁, e₁⟩ := h.at x
    have b₁ : J₁.base = J.base := Option.some.inj (((a₁.facts h).2.2.2.1.symm.trans (by rw [before_list])).trans ba)
    rcases e.cases with rfl | e'
    · exact ⟨x, J₁, e₁, b₁, by rw [total_before]; exact ch _ e₁⟩
    · obtain ⟨y, J', y₁, y₂, y₃⟩ := ih f.steps a₁ e'
      refine ⟨y, J', y₁, y₂.trans b₁, ?_⟩
      rw [y₃, ch _ e₁, List.take_take, min_eq_left (by simpa using e.total_le)]
theorem At.up (h : Inv C B U) (w : j ∈ B.who (.step v)) (e : B.jobs (.step v) = some J) {u : View p} (x : Ext u v) :
    j ∈ B.who (.step u) ∧ ∃ J', B.jobs (.step u) = some J' ∧ Along u J' J := x.cases.elim (fun z => by
  subst z; exact ⟨w, J, e, rfl, (List.take_of_length_le (At.facts h (.inl ⟨w, e⟩)).1.chals.le).symm⟩) (At.down h (.inl ⟨w, e⟩))
theorem Along.number {w : View p} (a : Along w J' J) (e : Ext w v) {k : ℕ} (hk : k < total w) : J'.number w k = J.number v k := by
  have x : J'.values = J.values := congrArg (·.values) a.1
  simp only [Job.number, x, e.position, a.2, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
theorem Along.passes {w : View p} (a : Along w J' J) (e : Ext w v) (f : Formed w J') {k : ℕ} (hk : k < done w) : J'.Passes w k ↔ J.Passes v k := by
  have x : J'.values = J.values := congrArg (·.values) a.1
  simp only [Job.Passes, x, e.position, e.reported (f.replies ▸ hk)]
theorem Along.coin {w : View p} (a : Along w J' J) : J'.coin = J.coin := congrArg (·.coin) a.1
/-- Two views of a party on one coin lie on one chain. -/
theorem Inv.linear (h : Inv C B U) (a : At C B j v J) (a' : j ∈ B.who (.step v')) (e : v.list.coin = v'.list.coin) : Ext v v' ∨ Ext v' v := by
  obtain ⟨-, -, -, ⟨_, -, f', -⟩, ⟨w', l', x'⟩, -⟩ := h.stepped j v' a'
  rcases a with ⟨a, -⟩ | a
  · obtain ⟨-, -, -, ⟨_, -, f, -⟩, ⟨w, l, x⟩, -⟩ := h.stepped j v a
    obtain rfl : w = w' := Option.some.inj (l.symm.trans (e ▸ l'))
    exact (List.prefix_or_prefix_of_prefix x.2.2 x'.2.2).imp (fun z => ⟨x.1.symm.trans x'.1, x.2.1.symm.trans x'.2.1, z, f.steps⟩)
      fun z => ⟨x'.1.symm.trans x.1, x'.2.1.symm.trans x.2.1, z, f'.steps⟩
  · obtain rfl : before v = w' := Option.some.inj (a.2.2.2.2.1.symm.trans (e ▸ l'))
    exact .inr (Ext.trans ⟨x'.1.symm, x'.2.1.symm, x'.2.2, f'.steps⟩ (.before fun z => f'.steps (List.prefix_nil.1 (z ▸ x'.2.2))))
theorem ext_same (e : Ext v v' ∨ Ext v' v) (r : Released v i) (r' : Released v' i) : v = v' :=
  e.elim (fun e => e.same (.refl fun z => e.ne (List.prefix_nil.1 (z ▸ e.steps))) r r')
    fun e => (e.same (.refl fun z => e.ne (List.prefix_nil.1 (z ▸ e.steps))) r' r).symm
/-- A party releases a kit in one view and at one position. -/
theorem Inv.released (h : Inv C B U) (a : At C B j v J) (a' : j ∈ B.who (.step v')) (r : Released v i) (r' : Released v' i')
    (e : (position v i).kit = (position v' i').kit) : v = v' ∧ i = i' := by
  have x := (a.facts h).2.2.1
  have x' := (h.stepped j v' a').2.1
  rw [labelOf_before (by have := r.2; omega)] at x; rw [labelOf_before (by have := r'.2; omega)] at x'
  obtain ⟨y, rfl⟩ := h.once j _ _ i i' x x' (released_iff.1 r) (released_iff.1 r') (by simpa using e)
  exact ⟨ext_same (h.linear a a' (by rw [← before_list v, y, before_list])) r r', rfl⟩
/-- A party sends its first bodies on a coin in one view. -/
theorem Inv.first (h : Inv C B U) (a : At C B j v J) (a' : j ∈ B.who (.step v')) (e : v.list.coin = v'.list.coin) (r : sent v = 0 ∧ 0 < done v)
    (r' : sent v' = 0 ∧ 0 < done v') : v = v' := ext_same (i := 0) (h.linear a a' e) ⟨r.1.le, r.2⟩ ⟨r'.1.le, r'.2⟩
/-- The keys in the chain of `g` at position `i`. -/
def chainKeys (v : View p) (i : ℕ) (g : p.Party) : Set (Key p) :=
  {c | c = .gate v.list.coin g ∨ (g ∈ keepers v.list.signers ∧ ∃ n ∈ firsts v, c = .guard (kitOf v n) g) ∨ ∃ n < i, c = .rej (kitOf v n) g}
theorem Complete.up (h : Inv C B U) (c : Complete C B v J) {w : View p} (e : Ext w v) : ∃ J', Complete C B w J' ∧ Along w J' J ∧ Formed w J' := by
  obtain ⟨j, hj⟩ := h.job _ _ c.1
  obtain ⟨x, J', y, z⟩ := At.up h hj c.1 e
  exact ⟨J', ⟨y, fun k hk => (At.up h (c.2 (e.list ▸ hk)) c.1 e).1⟩, z, (At.facts h (.inl ⟨x, y⟩)).1⟩
theorem Along.true {w : View p} (a : Along w J' J) (e : Ext w v) (f : Formed w J') {k : ℕ} (hk : k < done w) :
    reported w k = J'.number w k ↔ reported v k = J.number v k := by
  rw [e.reported (f.replies ▸ hk), a.number e (hk.trans_le (done_le_total w))]
theorem keepers_sub {S : Finset p.Party} : keepers S ⊆ S := filter_subset _ _
/-- At a live position of a complete view the chain of each signer is open. -/
theorem Inv.chain_open (h : Inv C B U) (c : Complete C B v J) (r : Released v i) (l : J.Live v i) (hg : g ∈ v.list.signers) :
    chainKeys v i g ⊆ U := by
  rintro _ (rfl | ⟨k, n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> rw [h.opened]
  · obtain ⟨w, e, r'⟩ := exists_released (v := v) (k := 0) (by have := r.2; omega)
    obtain ⟨J', c', a, f⟩ := c.up h e
    exact ⟨w, J', c', by rw [e.list], e.list ▸ hg, Nat.le_zero.1 r'.1, r'.2, by rw [e.toss, a.coin]; exact l.1⟩
  · obtain ⟨w, e, s, rfl⟩ := mem_firsts.1 hn
    obtain ⟨J', c', a, f⟩ := c.up h e
    exact ⟨w, J', c', by rw [← e.kitOf, (f.lt ⟨le_rfl, s⟩).2], e.list ▸ k, s, fun m r' => (a.true e f r'.2).2 (l.2.1 m (r'.2.trans_le e.done_le))⟩
  · obtain ⟨w, e, r'⟩ := exists_released (hn.trans r.2)
    obtain ⟨J', c', a, f⟩ := c.up h e
    exact ⟨w, J', c', e.list ▸ hg, n, r', by rw [← e.kitOf, (f.lt r').2], ⟨by rw [e.toss, a.coin]; exact l.1,
      fun m hm => (a.true e f hm).2 (l.2.1 m (hm.trans_le e.done_le)), fun m hm => (a.passes e f (hm.trans r'.2)).not.2 (l.2.2 m (hm.trans hn))⟩,
      (a.passes e f r'.2).not.2 (l.2.2 n hn)⟩
/-- A complete view that releases a kit of an honest signer is the view of this signer. -/
theorem Inv.own (h : Inv C B U) (a : At C B j v J) (r : Released v i) (c : Complete C B v' J') (hj : j ∈ v'.list.signers) (r' : Released v' i')
    (e : (position v' i').kit = (position v i).kit) : v' = v ∧ i' = i ∧ J' = J := by
  have w := c.2 (mem_sdiff.2 ⟨hj, (mem_sdiff.1 (a.facts h).2.1).2⟩)
  obtain ⟨rfl, rfl⟩ := h.released a w r r' e.symm
  exact ⟨rfl, rfl, a.elim (fun a => Option.some.inj (c.1.symm.trans a.2)) fun a => absurd w a.2.1⟩
/-- The accept seed of an honest signer is open only after a pass at its own position. -/
theorem Inv.of_acc (h : Inv C B U) (a : At C B j v J) (r : Released v i) (o : .acc (position v i).kit j ∈ U) :
    Complete C B v J ∧ J.Live v i ∧ J.Passes v i := by
  obtain ⟨v', J', c, hj, i', r', e, x⟩ := (h.opened _).1 o
  obtain ⟨rfl, rfl, rfl⟩ := h.own a r c hj r' e
  exact ⟨c, x⟩
theorem Inv.of_rej (h : Inv C B U) (a : At C B j v J) (r : Released v i) (o : .rej (position v i).kit j ∈ U) :
    Complete C B v J ∧ J.Live v i ∧ ¬ J.Passes v i := by
  obtain ⟨v', J', c, hj, i', r', e, x⟩ := (h.opened _).1 o
  obtain ⟨rfl, rfl, rfl⟩ := h.own a r c hj r' e
  exact ⟨c, x⟩
theorem Inv.of_guard (h : Inv C B U) (a : At C B j v J) (s : sent v < done v) (o : .guard (position v (sent v)).kit j ∈ U) :
    Complete C B v J ∧ ∀ i, Released v i → reported v i = J.number v i := by
  obtain ⟨v', J', c, e, hj, s', x⟩ := (h.opened _).1 o
  obtain ⟨rfl, -, rfl⟩ := h.own a ⟨le_rfl, s⟩ c (keepers_sub hj) ⟨le_rfl, s'⟩ e.symm
  exact ⟨c, x⟩
theorem Inv.of_gate (h : Inv C B U) (a : At C B j v J) (s : sent v = 0 ∧ 0 < done v) (o : .gate v.list.coin j ∈ U) :
    Complete C B v J ∧ v.toss = J.coin := by
  obtain ⟨v', J', c, e, hj, s₁, s₂, x⟩ := (h.opened _).1 o
  have w := c.2 (mem_sdiff.2 ⟨hj, (mem_sdiff.1 (a.facts h).2.1).2⟩)
  obtain rfl := h.first a w e s ⟨s₁, s₂⟩
  obtain rfl : J' = J := a.elim (fun a => Option.some.inj (c.1.symm.trans a.2)) fun a => absurd w a.2.1
  exact ⟨c, x⟩
/-- The chain of an honest keeper is open only then. -/
theorem Inv.of_chain (h : Inv C B U) (a : At C B g v J) (k : g ∈ keepers v.list.signers) (r : Released v i) (o : chainKeys v i g ⊆ U) :
    Complete C B v J ∧ J.Live v i := by
  obtain ⟨f, hg, -⟩ := a.facts h
  have s : sent v < done v := r.1.trans_lt r.2
  have c := (h.of_guard a s ((f.lt ⟨le_rfl, s⟩).2 ▸ o (.inr (.inl ⟨k, _, mem_firsts.2 ⟨v, .refl f.steps, s, rfl⟩, rfl⟩)))).1
  have at' {w J'} (e : Ext w v) (c' : Complete C B w J') : At C B g w J' := .inl ⟨c'.2 (e.list ▸ hg), c'.1⟩
  refine ⟨c, ?_, fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨w, e, r'⟩ := exists_released (v := v) (k := 0) (by omega)
    obtain ⟨J', c', x, -⟩ := c.up h e
    rw [← e.toss, ← x.coin]; exact (h.of_gate (at' e c') ⟨Nat.le_zero.1 r'.1, r'.2⟩ (e.list ▸ o (.inl rfl))).2
  · obtain ⟨w, e, r'⟩ := exists_released hm
    obtain ⟨J', c', x, f'⟩ := c.up h e
    have s' : sent w < done w := r'.1.trans_lt r'.2
    exact (x.true e f' r'.2).1 ((h.of_guard (at' e c') s' (by
      rw [← (f'.lt ⟨le_rfl, s'⟩).2, e.kitOf]; exact o (.inr (.inl ⟨k, _, mem_firsts.2 ⟨w, e, s', rfl⟩, rfl⟩)))).2 m r')
  · obtain ⟨w, e, r'⟩ := exists_released (hm.trans r.2)
    obtain ⟨J', c', x, f'⟩ := c.up h e
    exact (x.passes e f' r'.2).not.1 (h.of_rej (at' e c') r' (by rw [← (f'.lt r').2, e.kitOf]; exact o (.inr (.inr ⟨m, hm, rfl⟩)))).2.2
/-- A view on which an honest signer may still send is not complete. -/
theorem not_complete (a : B.Allows C (.send j (.step v) J)) (hj : j ∈ v.list.signers \ C) : ¬ Complete C B v J' := fun c => a.2.1 (c.2 hj)
/-- The guesses of a call of the right shape are at the keys of the chain. -/
theorem guesses_keys {i : Fin 16} {k : Chain R} (s : Shaped (.body v i g k)) (c : Key p) :
    (∃ x ∈ guesses (.body v i g k), x.1 = c) ↔ c ∈ chainKeys v i g := by
  have zip {α : Type} {l : List ℕ} {l' : List α} (e : l.length ≤ l'.length) {n : ℕ} (hn : n ∈ l) : ∃ y, (n, y) ∈ l.zip l' := by
    have : n ∈ (l.zip l').map Prod.fst := by rwa [List.map_fst_zip e]
    obtain ⟨⟨_, y⟩, hy, rfl⟩ := List.mem_map.1 this; exact ⟨y, hy⟩
  simp only [guesses, List.mem_cons, List.mem_append, List.mem_map, chainKeys, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, rfl⟩
    · exact .inl rfl
    · refine .inr (.inl ⟨by_contra fun z => ?_, x.1, (List.of_mem_zip hx).1, rfl⟩)
      have := s.1; rw [if_neg z, List.length_eq_zero_iff] at this; simp [this] at hx
    · exact .inr (.inr ⟨x.1, List.mem_range.1 (List.of_mem_zip hx).1, rfl⟩)
  · rintro (rfl | ⟨z, n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact ⟨_, .inl rfl, rfl⟩
    · obtain ⟨y, hy⟩ := zip (l' := k.2.1) (by rw [s.1, if_pos z]) hn; exact ⟨_, .inr (.inl ⟨_, hy, rfl⟩), rfl⟩
    · obtain ⟨y, hy⟩ := zip (l' := k.2.2) (by rw [s.2, List.length_range]) (List.mem_range.2 hn); exact ⟨_, .inr (.inr ⟨_, hy, rfl⟩), rfl⟩
/-- There is exactly one keeper apart. -/
theorem exists_apart {C' : Finset p.Party} (hf : #C' = p.f) {S : Finset p.Party} (hS : p.f + 1 ≤ #S) : ∃ g, {g ∈ S | Apart C' S g} = {g} := by
  have card : p.f + 1 ≤ #(keepers S) := by
    have : (range (p.f + 1)).card ≤ #(keepers S) := card_le_card_of_injOn
      (fun n => if h : n < #S then S.orderEmbOfFin rfl ⟨n, h⟩ else S.orderEmbOfFin rfl ⟨0, by omega⟩) (fun n hn => ?_) fun n hn m hm e => ?_
    · simpa using this
    · have hn : n < p.f + 1 := by simpa using hn
      have lt : n < #S := by omega
      simp only [dif_pos lt, keepers, coe_filter, Set.mem_setOf_eq, orderEmbOfFin_mem, true_and]
      refine le_trans (card_le_card_of_injOn (t := range n) (fun l => if h : l ∈ S then ((S.orderIsoOfFin rfl).symm ⟨l, h⟩).val else 0)
        (fun l hl => ?_) fun l hl l' hl' e => ?_) (by simp; omega)
      · obtain ⟨h₁, h₂⟩ := mem_filter.1 hl
        simp only [dif_pos h₁, coe_range, Set.mem_Iio]
        have : (S.orderIsoOfFin rfl).symm ⟨l, h₁⟩ < ⟨n, lt⟩ := (S.orderIsoOfFin rfl).lt_iff_lt.1 (by rw [OrderIso.apply_symm_apply]; exact h₂)
        exact this
      · simp only [dif_pos (mem_filter.1 hl).1, dif_pos (mem_filter.1 hl').1] at e
        exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective (Fin.ext e))
    · have hn : n < #S := by have : n < p.f + 1 := by simpa using hn
                             omega
      have hm : m < #S := by have : m < p.f + 1 := by simpa using hm
                             omega
      simpa [dif_pos hn, dif_pos hm] using e
  have ne : (keepers S \ C').Nonempty := card_pos.1 (by have := le_card_sdiff C' (keepers S); omega)
  refine ⟨(keepers S \ C').min' ne, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨keepers_sub (mem_sdiff.1 (min'_mem _ ne)).1, min'_mem _ ne,
    fun l hl => min'_le _ l hl⟩, fun g hg => le_antisymm ((mem_filter.1 hg).2.2 _ (min'_mem _ ne)) (min'_le _ _ (mem_filter.1 hg).2.1)⟩⟩

end MoulinTables.Wire.Locks
