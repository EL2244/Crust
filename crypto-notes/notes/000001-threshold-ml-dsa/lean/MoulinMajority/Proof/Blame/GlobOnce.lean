import MoulinMajority.Proof.Blame.GlobOwes
import MoulinMajority.Proof.Invariants.Take
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {E E' : Party G → ℕ → Prop} {s s' : State G} {c : ℕ} {a b : OnlineRun G}

def OnlineRun.Owes (a : OnlineRun G) (b : Bool) : Prop := ∀ k ∈ a.wait, ∀ r l, MoulinMajority.Owes a.own.1 (k r l) b
def State.Sole (s : State G) (c : ℕ) (j : Party G) (no : ℕ) : Prop := (∀ y ∈ s.stored, y.1 = j → y.2.1.runNo ≠ no) ∧
  ∀ c' a', s.runs[c']? = some a' → c' ≠ c → a'.party = j → a'.own.1 = no → OnlineRun.Owes a' false
structure State.Once (E : Party G → ℕ → Prop) (s : State G) : Prop where
  runs : ∀ a ∈ s.runs, E a.party a.own.1
  recs : ∀ y ∈ s.stored, E y.1 y.2.1.runNo
  owes : ∀ c a, s.runs[c]? = some a → OnlineRun.Owes a false ∨ (OnlineRun.Owes a true ∧ s.Sole c a.party a.own.1)
  single : ∀ j key y y', (j, key, y) ∈ s.stored → (j, key, y') ∈ s.stored → y = y'
  reports : ∀ x ∈ s.reports, (G.members x.2.committee).Nonempty

theorem OnlineRun.owes_none (h : a.wait = none) (b : Bool) : Owes a b := fun k hk => by rw [h] at hk; cases hk
theorem State.Once.mono (h : s.Once E) (e : ∀ j no, E j no → E' j no) : s.Once E' :=
  ⟨fun a ha => e _ _ (h.runs a ha), fun y hy => e _ _ (h.recs y hy), h.owes, h.single, h.reports⟩
theorem State.Once.put (h : s.Once E) (e1 : s'.stored = s.stored) (e2 : s'.reports = s.reports) (hb : s'.runs[c]? = some b)
    (other : ∀ c' ≠ c, s'.runs[c']? = s.runs[c']?) (hE : E b.party b.own.1)
    (ho : OnlineRun.Owes b false ∨ (OnlineRun.Owes b true ∧ s.Sole c b.party b.own.1)) : s'.Once E := by
  refine ⟨fun a ha => ?_, e1 ▸ h.recs, fun c' a ha => ?_, e1 ▸ h.single, e2 ▸ h.reports⟩
  · obtain ⟨c', hc⟩ := List.mem_iff_getElem?.1 ha
    by_cases e : c' = c
    · subst e; cases hb.symm.trans hc; exact hE
    · exact h.runs a (List.mem_of_getElem? ((other c' e).symm.trans hc))
  · by_cases e : c' = c
    · subst e; cases hb.symm.trans ha
      exact ho.imp_right fun h' => ⟨h'.1, e1 ▸ h'.2.1, fun c'' a' ha' n => h'.2.2 c'' a' ((other c'' n).symm.trans ha') n⟩
    · have ha' := (other c' e).symm.trans ha
      rcases h.owes c' a ha' with h' | h'
      · exact .inl h'
      by_cases same : b.party = a.party ∧ b.own.1 = a.own.1 ∧ ¬ OnlineRun.Owes b false
      · exact .inl ((ho.resolve_left same.2.2).2.2 c' a ha' e same.1.symm same.2.1.symm)
      refine .inr ⟨h'.1, e1 ▸ h'.2.1, fun c'' a' ha'' n e₁ e₂ => ?_⟩
      by_cases e' : c'' = c
      · subst e'; cases hb.symm.trans ha''
        exact by_contra fun n => same ⟨e₁, e₂, n⟩
      · exact h'.2.2 c'' a' ((other c'' e').symm.trans ha'') n e₁ e₂
theorem State.Once.did (h : s.Once E) (ha : s.runs[c]? = some a) (hw : a.wait = none) {x : Ask} {o : Bool}
    (hx : x.May G a.own.1 o) (sole : o = true → s.Sole c a.party a.own.1) :
    (s.did g a x).Once E ∧ ((o && !x.stores) = true → (s.did g a x).Sole c a.party a.own.1) := by
  cases x with
  | store key share =>
    obtain ⟨h1, h2⟩ := sole hx.1
    refine ⟨⟨h.runs, fun y hy => ?_, fun c' a' ha' => ?_, fun j k y y' hy hy' => ?_, h.reports⟩, by simp [Ask.stores]⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact hx.2 ▸ h.runs a (List.mem_of_getElem? ha)
      · exact h.recs y hy
    · by_cases e : c' = c
      · subst e; cases ha.symm.trans ha'; exact .inl (OnlineRun.owes_none hw _)
      by_cases same : a'.party = a.party ∧ a'.own.1 = a.own.1
      · exact .inl (h2 c' a' ha' e same.1 same.2)
      refine (h.owes c' a' ha').imp_right fun h' => ⟨h'.1, fun y hy e₁ e₂ => ?_, h'.2.2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact same ⟨e₁.symm, e₂.symm.trans hx.2⟩
      · exact h'.2.1 y hy e₁ e₂
    · rcases List.mem_cons.1 hy with e | hy <;> rcases List.mem_cons.1 hy' with e' | hy'
      · cases e; cases e'; rfl
      · cases e; exact absurd hx.2 (h1 _ hy' rfl)
      · cases e'; exact absurd hx.2 (h1 _ hy rfl)
      · exact h.single j k y y' hy hy'
  | report key =>
    exact ⟨⟨h.runs, h.recs, h.owes, h.single, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx) (h.reports y)⟩,
      fun e => sole (Bool.and_eq_true_iff.1 e).1⟩
  | _ => exact ⟨⟨h.runs, h.recs, h.owes, h.single, h.reports⟩, fun e => sole (Bool.and_eq_true_iff.1 e).1⟩
theorem State.Once.ends {p : PostCommit G (Option ReadyBatch)} {o : Bool} (h : s.Once E) (ha : s.runs[c]? = some a) (hw : a.wait = none)
    (hp : Owes a.own.1 p o) (sole : o = true → s.Sole c a.party a.own.1) : (s.ends g c a p).2.Once E := by
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  induction p generalizing s o with
  | fail => exact h
  | done v =>
    refine h.put (c := c) (b := { a with result := v }) rfl rfl ?_ (fun c' n => ?_) (h.runs a (List.mem_of_getElem? ha))
      (.inl (OnlineRun.owes_none hw _))
    · exact (List.getElem?_modify_eq ..).trans (by rw [show (s.called g a (.done v)).runs = s.runs from rfl, ha]; rfl)
    · exact List.getElem?_modify_ne _ _ n.symm
  | send f k _ =>
    refine h.put (c := c) rfl rfl (List.getElem?_set_self lt) (fun c' n => List.getElem?_set_ne n.symm)
      (h.runs a (List.mem_of_getElem? ha)) ?_
    have ow : OnlineRun.Owes (a.send f (f.body a.own.2) k s.tags).1 o := fun k' hk => by cases hk; exact hp
    cases o
    · exact .inl ow
    · exact .inr ⟨ow, sole rfl⟩
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h.did (g := g) ha hw hp.1 sole
    exact ih _ h1 (by rw [did_runs]; exact ha) (hp.2 _) h2 (by rw [did_runs]; exact lt)

theorem State.Once.add (h : s.Once E) (hE : E a.party a.own.1) (hw : a.wait = none) : (s.add a).Once E :=
  h.put rfl rfl (add_get s a) (fun c' n => by
    rcases lt_or_gt_of_ne n with n | n
    · exact List.getElem?_append_left n
    · rw [List.getElem?_eq_none n.le, List.getElem?_eq_none (by simp [State.add]; omega)]) hE (.inl (OnlineRun.owes_none hw _))
theorem State.Once.enter (h : s.Once E) (e : Entry G) (ok : e.transcript.task.Ok) (new : ¬ E e.party e.runNo) (le : ∀ j no, E j no → E' j no)
    (hE : E' e.party e.runNo) : ∀ r ∈ (fixed g (State.enter realHooks e s)).support, r.2.Once E' := by
  intro r hr
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [show (realHooks : Hooks G X) = plainHooks fun _ => drawWideMask from rfl, fixed_settle g _ _ _ (add_get ..),
    PMF.mem_support_pure_iff] at hr
  subst hr
  refine ((h.mono le).add (a := e.run s u) hE rfl).ends (add_get ..) rfl (owes_entry e ok) fun _ =>
    ⟨fun y hy e₁ e₂ => new ?_, fun c' a' ha' n e₁ e₂ => absurd ?_ new⟩
  · have := h.recs y hy
    rwa [e₁, e₂] at this
  · have lt : c' < s.runs.length := by
      have := (List.getElem?_eq_some_iff.1 ha').1
      simp only [State.add, List.length_append, List.length_singleton] at this
      omega
    have := h.runs a' (List.mem_of_getElem? ((List.getElem?_append_left lt).symm.trans ha'))
    rwa [e₁, e₂] at this
theorem State.Once.answer (h : s.Once E) (x : OnlineMove G) : ∀ r ∈ (fixed g (State.answer realHooks x s)).support, r.2.Once E := by
  have same {β : Type} {y : β} {s' : State G} (h : s'.Once E) : ∀ r ∈ (fixed g (pure (y, s') : X _)).support, r.2.Once E :=
    fun r hr => by rw [Up.fixed_pure, PMF.mem_support_pure_iff] at hr; rwa [hr]
  have goes {c a p o} {s' : State G} (h : s'.Once E) (ha : s'.runs[c]? = some a) (hw : a.wait = none) (hp : Owes a.own.1 p o)
      (sole : o = true → s'.Sole c a.party a.own.1) : ∀ r ∈ (fixed g (State.settle realHooks c p s')).support, r.2.Once E := fun r hr => by
    rw [show (realHooks : Hooks G X) = plainHooks fun _ => drawWideMask from rfl, fixed_settle g _ _ _ ha, PMF.mem_support_pure_iff] at hr
    exact hr ▸ h.ends ha hw hp sole
  cases x with
  | ora z => exact same h
  | look => exact same h
  | next c r p =>
    rw [answer_next]; split
    · exact same h
    rename_i a ha
    have put : (s.put c (a.took r)).Once E := h.put rfl rfl (put_get ha _) (fun c' n => List.getElem?_set_ne n.symm)
      (h.runs a (List.mem_of_getElem? ha)) (.inl (OnlineRun.owes_none rfl _))
    split
    · exact same h
    · exact same put
    rename_i P hP
    obtain ⟨k, f, b, hk, -, -, rfl⟩ := take_inr.1 hP
    rcases h.owes c a ha with h' | h'
    · exact goes put (put_get ha _) rfl (h' k hk _ _) nofun
    · exact goes put (put_get ha _) rfl (h'.1 k hk _ _) fun _ =>
        ⟨h'.2.1, fun c' a' ha' n => h'.2.2 c' a' ((List.getElem?_set_ne n.symm).symm.trans ha') n⟩
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same h
    rename_i a ha
    split
    · split_ifs
      · rename_i pool _ _
        have put : (s.put c (a.left pool ts)).Once E := h.put rfl rfl (put_get ha _) (fun c' n => List.getElem?_set_ne n.symm)
          (h.runs a (List.mem_of_getElem? ha)) (h.owes c a ha)
        have add := put.add (a := a.wave ts msg) (h.runs a (List.mem_of_getElem? ha)) rfl
        exact goes ⟨add.runs, add.recs, add.owes, add.single, add.reports⟩ (waved_get ..) rfl
          ((owes_signing _ _ _ _ _).map _) nofun
      · exact same h
    · exact same h
end MoulinMajority
