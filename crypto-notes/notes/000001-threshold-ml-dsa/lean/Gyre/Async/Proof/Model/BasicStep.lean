import Gyre.Async.Statement.Model.Step

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Basic

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

@[simp] theorem none_apply (g : Flag) : Faults.none g = false := rfl

theorem running_some {s : State P A} {pid : ℕ} {x : Proc P A} :
    s.running pid = some x ↔ s.procs[pid]? = some x ∧ x.up = true := by
  unfold State.running
  cases s.procs[pid]? with
  | none => simp
  | some y =>
    simp only [Option.filter, Option.some.injEq]
    constructor
    · intro h1
      split at h1
      · cases h1
        exact ⟨rfl, by assumption⟩
      · cases h1
    · rintro ⟨rfl, h2⟩
      simp [h2]

structure Later (x x' : Proc P A) : Prop where
  party : x'.party = x.party
  life : x'.life = x.life
  mem : ∀ y ∈ x.mem, y ∈ x'.mem
  logs : ∀ w, x.logs w <+: x'.logs w
  stopped : x.up = false → x' = x

theorem Later.refl (x : Proc P A) : Later x x :=
  ⟨rfl, rfl, fun _ h => h, fun _ => List.prefix_refl _, fun _ => rfl⟩

theorem later_of_running {x x' : Proc P A} (hup : x.up = true) (hp : x'.party = x.party) (hl : x'.life = x.life)
    (hm : ∀ y ∈ x.mem, y ∈ x'.mem) (hg : ∀ w, x.logs w <+: x'.logs w) : Later x x' :=
  ⟨hp, hl, hm, hg, fun h => absurd (h.symm.trans hup) Bool.false_ne_true⟩

theorem set_later {l : List (Proc P A)} {pid : ℕ} {x0 x1 : Proc P A} (h0 : l[pid]? = some x0)
    (h01 : Later x0 x1) {a : ℕ} {x : Proc P A} (hx : l[a]? = some x) :
    ∃ x', (l.set pid x1)[a]? = some x' ∧ Later x x' := by
  by_cases e : pid = a
  · subst e
    rw [h0] at hx
    cases hx
    exact ⟨x1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h0).1, h01⟩
  · exact ⟨x, by rw [List.getElem?_set_ne e]; exact hx, Later.refl x⟩

section step

variable {c : Ctx K A P} {F : Faults} {act : Act P A} {s s' : State P A}

theorem add_procs (pid : ℕ) (x : Proc P A) (r : Res P A) :
    (s.add pid x r).procs = s.procs.set pid { x with mem := r.facts ++ x.mem } := rfl

theorem add_later {pid : ℕ} {x0 : Proc P A} (r : Res P A) (h0 : s.running pid = some x0) {a : ℕ}
    {x : Proc P A} (hx : s.procs[a]? = some x) : ∃ x', (s.add pid x0 r).procs[a]? = some x' ∧ Later x x' := by
  obtain ⟨h0, hup⟩ := running_some.1 h0
  rw [add_procs]
  exact set_later (x1 := { x0 with mem := r.facts ++ x0.mem }) h0
    (later_of_running hup rfl rfl (fun _ h => List.mem_append_right _ h) (fun _ => List.prefix_refl _)) hx

theorem step_later (h : c.step F act s = some s') {a : ℕ} {x : Proc P A} (hx : s.procs[a]? = some x) :
    ∃ x', s'.procs[a]? = some x' ∧ Later x x' := by
  cases act with
  | start p life =>
    simp only [Ctx.step] at h
    split at h
    · cases h
    · obtain rfl := Option.some.inj h
      exact ⟨x, by dsimp only; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx,
        Later.refl x⟩
  | stop pid =>
    simp only [Ctx.step, Option.map_eq_some_iff] at h
    obtain ⟨x0, h0, rfl⟩ := h
    obtain ⟨h0, hup⟩ := running_some.1 h0
    exact set_later (x1 := { x0 with up := false }) h0
      (later_of_running hup rfl rfl (fun _ h => h) (fun _ => List.prefix_refl _)) hx
  | approve pid y =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      exact add_later _ h0 hx
    · cases h
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x0, h0, r, _, rfl⟩ := h
    exact add_later _ h0 hx
  | arrive pid idx =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, y, _, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      exact add_later _ h0 hx
    · cases h
  | inject pid q m =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      exact add_later _ h0 hx
    · cases h
  | read pid w e =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      obtain ⟨h0, hup⟩ := running_some.1 h0
      refine set_later (x1 := { x0 with logs := fun w' => if w' = w then x0.logs w ++ [e] else x0.logs w' }) h0
        (later_of_running hup rfl rfl (fun _ h => h) fun w' => ?_) hx
      dsimp only
      split
      · rename_i hw
        subst hw
        exact List.prefix_append _ _
      · exact List.prefix_refl _
    · cases h

theorem step_length_eq (h : c.step F act s = some s') (hact : ∀ p life, act ≠ .start p life) :
    s'.procs.length = s.procs.length := by
  cases act with
  | start p life => exact absurd rfl (hact p life)
  | stop pid =>
    simp only [Ctx.step, Option.map_eq_some_iff] at h
    obtain ⟨x0, h0, rfl⟩ := h
    simp
  | approve pid y =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      simp [State.add]
    · cases h
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x0, h0, r, _, rfl⟩ := h
    simp [State.add]
  | arrive pid idx =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, y, _, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      simp [State.add]
    · cases h
  | inject pid q m =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      simp [State.add]
    · cases h
  | read pid w e =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      simp
    · cases h

theorem step_new (h : c.step F act s = some s') {a : ℕ} {x' : Proc P A} (hn : s.procs[a]? = none)
    (hx' : s'.procs[a]? = some x') :
    a = s.procs.length ∧ c.cor x'.party = false ∧ x'.mem = [] ∧ x'.up = true ∧
      (∀ w, x'.logs w = []) ∧ (F Flag.lifeNotFresh = false → x'.life = a) := by
  have ha : s.procs.length ≤ a := List.getElem?_eq_none_iff.1 hn
  cases act with
  | start p life =>
    simp only [Ctx.step] at h
    split at h
    · cases h
    · rename_i hc
      obtain rfl := Option.some.inj h
      dsimp only at hx'
      rw [List.getElem?_append_right ha] at hx'
      have hlt := (List.getElem?_eq_some_iff.1 hx').1
      simp only [List.length_singleton] at hlt
      have e : a = s.procs.length := by omega
      subst e
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hx'
      subst hx'
      refine ⟨rfl, by simpa using hc, rfl, rfl, fun _ => rfl, fun hf => ?_⟩
      simp [hf]
  | _ =>
    have h1 := step_length_eq h (by intro p life e; cases e)
    have h2 := (List.getElem?_eq_some_iff.1 hx').1
    omega

def Adds (c : Ctx K A P) (F : Faults) (s : State P A) (pid : ℕ) (x : Proc P A) (fs : List (Fact P A)) :
    Act P A → Prop
  | .approve a t => a = pid ∧ (F Flag.approveAnyCommittee || c.looseCommittee F t || c.mayApprove t) = true ∧
      fs = [.ok t]
  | .loc a b => a = pid ∧ ∃ r, c.act F (c.auth s) x b = some r ∧ fs = r.facts
  | .arrive a idx => a = pid ∧ ∃ m, s.net[idx]? = some m ∧ m.x.1 = x.party ∧ fs = c.take F (c.auth s) x m.p m.x.2
  | .inject a q m => a = pid ∧ (F Flag.injectAny || c.cor q) = true ∧ fs = c.take F (c.auth s) x q m
  | _ => False

def RowStep (c : Ctx K A P) (F : Faults) (s : State P A) (a : ℕ) (act : Act P A) (x x' : Proc P A) : Prop :=
  x' = x ∨ (act = .stop a ∧ x.up = true ∧ x' = { x with up := false }) ∨
    (x.up = true ∧ ∃ fs, x' = { x with mem := fs ++ x.mem } ∧ Adds c F s a x fs act) ∨
    ∃ w e, act = .read a w e ∧ x.up = true ∧ (F Flag.readUntested || c.valid F (c.auth s) w (x.logs w) e) = true ∧
      x' = { x with logs := fun w' => if w' = w then x.logs w ++ [e] else x.logs w' }

theorem step_row (h : c.step F act s = some s') {a : ℕ} {x x' : Proc P A} (hx : s.procs[a]? = some x)
    (hx' : s'.procs[a]? = some x') : RowStep c F s a act x x' := by
  have same : ∀ {pid : ℕ} {v : Proc P A}, s'.procs = s.procs.set pid v → pid ≠ a → RowStep c F s a act x x' := by
    intro pid v hp e
    rw [hp, List.getElem?_set_ne e, hx] at hx'
    exact Or.inl (Option.some.inj hx').symm
  have addc : ∀ {pid : ℕ} {x0 : Proc P A} {r : Res P A}, s.running pid = some x0 →
      s'.procs = (s.add pid x0 r).procs → (pid = a → Adds c F s a x0 r.facts act) →
      RowStep c F s a act x x' := by
    intro pid x0 r h0 hp hA
    obtain ⟨h0', hup⟩ := running_some.1 h0
    by_cases e : pid = a
    · subst e
      rw [h0'] at hx
      cases hx
      rw [hp, add_procs, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h0').1] at hx'
      exact Or.inr (Or.inr (Or.inl ⟨hup, r.facts, (Option.some.inj hx').symm, hA rfl⟩))
    · exact same (hp.trans (add_procs _ _ _)) e
  cases act with
  | start p life =>
    simp only [Ctx.step] at h
    split at h
    · cases h
    · obtain rfl := Option.some.inj h
      dsimp only at hx'
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1, hx] at hx'
      exact Or.inl (Option.some.inj hx').symm
  | stop pid =>
    simp only [Ctx.step, Option.map_eq_some_iff] at h
    obtain ⟨x0, h0, rfl⟩ := h
    obtain ⟨h0', hup⟩ := running_some.1 h0
    by_cases e : pid = a
    · subst e
      rw [h0'] at hx
      cases hx
      dsimp only at hx'
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h0').1] at hx'
      exact Or.inr (Or.inl ⟨rfl, hup, (Option.some.inj hx').symm⟩)
    · exact same rfl e
  | approve pid t =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, h⟩ := h
    split at h
    · rename_i hm
      obtain rfl := Option.some.inj h
      exact addc h0 rfl fun e => ⟨e, hm, rfl⟩
    · cases h
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x0, h0, r, hr, rfl⟩ := h
    exact addc h0 rfl fun e => ⟨e, r, hr, rfl⟩
  | arrive pid idx =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, m, hm, h⟩ := h
    split at h
    · rename_i hq
      obtain rfl := Option.some.inj h
      exact addc h0 rfl fun e => ⟨e, m, hm, hq, rfl⟩
    · cases h
  | inject pid q m =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, h⟩ := h
    split at h
    · rename_i hq
      obtain rfl := Option.some.inj h
      exact addc h0 rfl fun e => ⟨e, hq, rfl⟩
    · cases h
  | read pid w e =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, h0, h⟩ := h
    split at h
    · rename_i hv
      obtain rfl := Option.some.inj h
      obtain ⟨h0', hup⟩ := running_some.1 h0
      by_cases e' : pid = a
      · subst e'
        rw [h0'] at hx
        cases hx
        dsimp only at hx'
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h0').1] at hx'
        exact Or.inr (Or.inr (Or.inr ⟨w, e, rfl, hup, hv, (Option.some.inj hx').symm⟩))
      · exact same rfl e'
    · cases h

theorem mem_origin (h : c.step F act s = some s') {a : ℕ} {x' : Proc P A} (hx' : s'.procs[a]? = some x')
    {y : Fact P A} (hy : y ∈ x'.mem) :
    (∃ x, s.procs[a]? = some x ∧ y ∈ x.mem) ∨ ∃ x fs, s.running a = some x ∧ Adds c F s a x fs act ∧ y ∈ fs := by
  cases hn : s.procs[a]? with
  | none =>
    rw [(step_new h hn hx').2.2.1] at hy
    cases hy
  | some x =>
    rcases step_row h hn hx' with rfl | ⟨_, _, rfl⟩ | ⟨hup, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
    · exact Or.inl ⟨_, rfl, hy⟩
    · exact Or.inl ⟨x, rfl, hy⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact Or.inr ⟨x, fs, running_some.2 ⟨hn, hup⟩, hA, hy⟩
      · exact Or.inl ⟨x, rfl, hy⟩
    · exact Or.inl ⟨x, rfl, hy⟩

theorem logs_origin (h : c.step F act s = some s') {a w : ℕ} {x x' : Proc P A} (hx : s.procs[a]? = some x)
    (hx' : s'.procs[a]? = some x') {e : Entry P A} (he : e ∈ x'.logs w) :
    e ∈ x.logs w ∨ (act = .read a w e ∧ x.up = true ∧
      (F Flag.readUntested || c.valid F (c.auth s) w (x.logs w) e) = true) := by
  rcases step_row h hx hx' with rfl | ⟨_, _, rfl⟩ | ⟨_, fs, rfl, _⟩ | ⟨w0, e0, rfl, hup, hv, rfl⟩
  · exact Or.inl he
  · exact Or.inl he
  · exact Or.inl he
  · dsimp only at he
    split at he
    · rename_i hw
      subst hw
      rcases List.mem_append.1 he with he | he
      · exact Or.inl he
      · rw [List.mem_singleton] at he
        subst he
        exact Or.inr ⟨rfl, hup, hv⟩
    · exact Or.inl he

theorem step_fields (h : c.step F act s = some s') :
    (∀ pid b, act ≠ .loc pid b) → s'.net = s.net ∧ s'.sigs = s.sigs := by
  cases act with
  | start p life =>
    simp only [Ctx.step] at h
    split at h
    · cases h
    · obtain rfl := Option.some.inj h
      exact fun _ => ⟨rfl, rfl⟩
  | stop pid =>
    simp only [Ctx.step, Option.map_eq_some_iff] at h
    obtain ⟨x0, _, rfl⟩ := h
    exact fun _ => ⟨rfl, rfl⟩
  | approve pid t =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, _, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      exact fun _ => ⟨by simp [State.add], by simp [State.add]⟩
    · cases h
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x0, _, r, _, rfl⟩ := h
    exact fun hn => absurd rfl (hn pid b)
  | arrive pid idx =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, _, m, _, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      exact fun _ => ⟨by simp [State.add], by simp [State.add]⟩
    · cases h
  | inject pid q m =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, _, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      exact fun _ => ⟨by simp [State.add], by simp [State.add]⟩
    · cases h
  | read pid w e =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x0, _, h⟩ := h
    split at h
    · obtain rfl := Option.some.inj h
      exact fun _ => ⟨rfl, rfl⟩
    · cases h

theorem net_origin (h : c.step F act s = some s') : ∃ l, s'.net = s.net ++ l ∧ ∀ y ∈ l, ∃ b x r,
    act = .loc y.pid b ∧ s.running y.pid = some x ∧ c.act F (c.auth s) x b = some r ∧ y.p = x.party ∧
      y.x ∈ r.posts := by
  cases act with
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x0, h0, r, hr, rfl⟩ := h
    refine ⟨r.posts.map fun y => (⟨pid, x0.party, y⟩ : Ev P (P × Msg P A)), rfl, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact ⟨b, x0, r, rfl, h0, hr, rfl, hz⟩
  | _ =>
    refine ⟨[], ?_, by simp⟩
    rw [(step_fields h (by intro pid b e; cases e)).1, List.append_nil]

theorem sigs_origin (h : c.step F act s = some s') : ∃ l, s'.sigs = l ++ s.sigs ∧ ∀ y ∈ l, ∃ b x r,
    act = .loc y.pid b ∧ s.running y.pid = some x ∧ c.act F (c.auth s) x b = some r ∧ y.p = x.party ∧
      y.x ∈ r.sigs := by
  cases act with
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x0, h0, r, hr, rfl⟩ := h
    refine ⟨r.sigs.map fun y => (⟨pid, x0.party, y⟩ : Ev P (Signed P A)), rfl, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact ⟨b, x0, r, rfl, h0, hr, rfl, hz⟩
  | _ =>
    refine ⟨[], ?_, by simp⟩
    rw [(step_fields h (by intro pid b e; cases e)).2, List.nil_append]

theorem had_step (h : c.step F act s = some s') {y : Fact P A} (hy : s.Had y) : s'.Had y := by
  obtain ⟨x, hx, hyx⟩ := hy
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨x', hx', hl⟩ := step_later h ha
  exact ⟨x', List.mem_of_getElem? hx', hl.mem y hyx⟩

theorem signedBy_step (h : c.step F act s = some s') {p : P} {b : Signed P A} (hb : s.SignedBy p b) :
    s'.SignedBy p b := by
  obtain ⟨l, hl, _⟩ := sigs_origin h
  obtain ⟨y, hy, e⟩ := hb
  exact ⟨y, by rw [hl]; exact List.mem_append_right _ hy, e⟩

theorem step_loc {pid : ℕ} {b : Local P A} (h : c.step F (.loc pid b) s = some s') :
    ∃ x r, s.running pid = some x ∧ c.act F (c.auth s) x b = some r ∧ s' = s.add pid x r := by
  simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, r, hr, rfl⟩ := h
  exact ⟨x, r, hx, hr, rfl⟩

theorem add_self {pid : ℕ} {x : Proc P A} (r : Res P A) (h : s.running pid = some x) :
    (s.add pid x r).procs[pid]? = some { x with mem := r.facts ++ x.mem } := by
  rw [add_procs, List.getElem?_set_self (List.getElem?_eq_some_iff.1 (running_some.1 h).1).1]

end step

section reach

variable (c : Ctx K A P) (F : Faults)

theorem reach_step {s s' : State P A} {act : Act P A} (hs : c.Reachable F s) (h : c.step F act s = some s') :
    c.Reachable F s' :=
  Relation.ReflTransGen.tail hs ⟨act, h⟩

theorem reach_induct {Q : State P A → Prop} (h0 : Q State.init)
    (hs : ∀ s s' act, c.Reachable F s → Q s → c.step F act s = some s' → Q s') :
    ∀ σ, c.Reachable F σ → Q σ := by
  intro σ hσ
  induction hσ with
  | refl => exact h0
  | tail hr hst ih =>
    obtain ⟨act, hact⟩ := hst
    exact hs _ _ act hr ih hact

theorem reach_induct_with {I Q : State P A → Prop} (hI : ∀ σ, c.Reachable F σ → I σ) (h0 : Q State.init)
    (hs : ∀ s s' act, c.Reachable F s → I s → I s' → Q s → c.step F act s = some s' → Q s') :
    ∀ σ, c.Reachable F σ → Q σ :=
  reach_induct c F h0 fun s s' act hr hq hst => hs s s' act hr (hI s hr) (hI s' (reach_step c F hr hst)) hq hst

def RowsOk (σ : State P A) : Prop :=
  ∀ a (x : Proc P A), σ.procs[a]? = some x → c.cor x.party = false ∧ (F Flag.lifeNotFresh = false → x.life = a)

theorem shape_reach : ∀ σ, c.Reachable F σ → RowsOk c F σ := by
  refine reach_induct c F (fun a x h => by simp [State.init] at h) fun s s' act _ hs h a x' hx' => ?_
  cases hn : s.procs[a]? with
  | none =>
    obtain ⟨_, hc, _, _, _, hl⟩ := step_new h hn hx'
    exact ⟨hc, hl⟩
  | some x =>
    obtain ⟨x1, hx1, hl⟩ := step_later h hn
    rw [hx'] at hx1
    cases hx1
    obtain ⟨h1, h2⟩ := hs a x hn
    exact ⟨by rw [hl.party]; exact h1, fun hf => hl.life.trans (h2 hf)⟩

theorem life_index {σ : State P A} (hσ : c.Reachable Faults.none σ) {a : ℕ} {x : Proc P A}
    (hx : σ.procs[a]? = some x) : x.life = a :=
  (shape_reach c Faults.none σ hσ a x hx).2 rfl

theorem proc_honest {σ : State P A} (hσ : c.Reachable F σ) {x : Proc P A} (hx : x ∈ σ.procs) :
    c.cor x.party = false := by
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
  exact (shape_reach c F σ hσ a x ha).1

end reach

end Basic

end Gyre.Async
