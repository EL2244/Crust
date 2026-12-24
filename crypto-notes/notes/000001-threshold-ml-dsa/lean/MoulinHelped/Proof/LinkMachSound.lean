import MoulinHelped.Proof.LinkMachActs
noncomputable section
namespace MoulinHelped.Linking.Mch
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Linking.Keep
variable {G : Setup} {α β : Type} (k : Kit G) (g : Fix')

theorem bare_ora (z : Ora) (w : GameState G) : (StepCall.move (.online (.ora z))).answer w = .ask z fun y => .ret (y, w) := rfl
theorem bare_count (w : GameState G) : (StepCall.move .look).answer w = pure ((w.1.tags, w.1.runs.length), w) := rfl
theorem bare_look (w : GameState G) : (StepCall.move (.online .look)).answer w = pure ((w.2.tags,
  w.2.runs.map (·.log.head?.elim .other (·.1.step)), w.2.stored.map fun y => (y.1, y.2.1)), w) := rfl
theorem bare_peek (o) (c r) (w : GameState G) : At o (fun y => y.2 = w) ((StepCall.move (.online (.peek c r))).answer w) := by
  refine at_map (at_bind (p := State.answer realHooks (.peek c r) w.2) (P := fun y : Step × State G => y.2 = w.2) ?_ fun y h => at_pure (Prod.ext rfl h))
  simp only [State.answer]
  split
  exacts [at_map fun _ _ => rfl, at_pure rfl]
theorem cl_eq {σ σ' : Low' G} (h : σ'.2 = σ.2) : (cl σ').2 = (cl σ).2 := by unfold cl; rw [h]
theorem cl_two {σ σ' : Low' G} (h : cl σ' = cl σ) : σ'.1 = σ.1 ∧ (cl σ').2 = (cl σ).2 := ⟨congrArg (·.1) h, congrArg (·.2) h⟩
theorem goes (ok : k.Ok) (x : Vault G) (σ : Low' G) :
    At g (fun r => Goes k g x (cl σ) r.1 (cl r.2)) ((x.answer false).serve (low k) σ) := by
  have one (y : StepCall G) (σ' : Low' G) (e : cl σ' = cl σ) :
      At g (fun r => (cl r.2).2 = (cl σ).2 ∧ Moves g y σ.1 r.1 r.2.1) ((bare y).serve (low k) σ') := by
    rw [bare, serve_one]
    exact (low_bare k g y σ').mono fun r h => ⟨(cl_eq h.1).trans (cl_two e).2, (cl_two e).1 ▸ h.2⟩
  have inner {γ δ : Type} {q : Low G γ} {f : γ → Low G δ} {P : δ × Low' G → Prop} (u : Only Inner q) (σ' : Low' G) (e : cl σ' = cl σ)
      (h : ∀ a σ', cl σ' = cl σ → At g P ((f a).serve (low k) σ')) : At g P ((q >>= f).serve (low k) σ') := by
    rw [serve_bind']; exact at_bind (low_inner k g ok u σ') fun r e' => h _ _ (e'.trans e)
  rcases x with z | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩ | ⟨l, c, ts, msg⟩ | ⟨c, r⟩ | l
  · refine (one (.move (.online (.ora z))) σ rfl).mono fun r h => Prod.ext ?_ h.1
    have := h.2; unfold Moves at this; rw [bare_ora] at this
    exact congrArg (·.2) ((PMF.mem_support_pure_iff _ _).1 this)
  · refine (serve_map ..) ▸ at_map ((one _ σ rfl).mono fun r h => ?_)
    have := h.2; unfold Moves at this; rw [bare_count] at this
    have := (PMF.mem_support_pure_iff _ _).1 this
    exact ⟨Prod.ext (congrArg (·.2) this) h.1, congrArg (·.1.2) this⟩
  · refine (serve_map ..) ▸ at_map ((one _ σ rfl).mono fun r h => ?_)
    have := h.2; unfold Moves at this; rw [bare_look] at this
    have := (PMF.mem_support_pure_iff _ _).1 this
    exact ⟨Prod.ext (congrArg (·.2) this) h.1, congrArg (·.1.2) this⟩
  · exact one (.move (.start j t)) σ rfl
  · exact one (.move (.online (.sign c ts msg))) σ rfl
  · simp only [Vault.answer, Goes]
    rcases l.runBelow with e | e
    · simp only [Sum.elim_inl]
      refine inner (only_mapM fun j => only_seq (only_map _ (only_arc ..)) (only_arc ..)) σ rfl fun named σ₁ e₁ => ?_
      split_ifs
      all_goals
        refine inner (by first | exact only_mapM fun _ => only_safely rfl | exact only_pure _) σ₁ e₁ fun d σ₂ e₂ => ?_
        refine inner (by first | exact only_safely rfl | exact only_pure _) σ₂ e₂ fun v σ₃ e₃ => ?_
        exact (one (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) v) _ e₃).mono fun _ h => ⟨h.1, _, _, _, h.2⟩
    · simp only [Sum.elim_inr]
      split_ifs
      · exact inner (only_pads ..) σ rfl fun v σ₁ e₁ => (one (.fastNext e r (v + l.extra)) _ e₁).mono fun _ h => ⟨h.1, _, h.2⟩
      · exact one (.next e r p) σ rfl
  · simp only [Vault.answer, Goes]
    rcases l.runBelow with e | e
    · simp only [Sum.elim_inl]
      rw [serve_bind']
      refine at_bind (one _ σ rfl) fun r₁ h => ?_
      split
      · rename_i keys d u
        refine (low_inner k g ok (only_seq (only_map _ (only_seeds ..)) (only_keys ..)) _).mono fun r e₂ => ?_
        exact ⟨(cl_two e₂).2.trans h.1, _, (cl_two e₂).1 ▸ h.2, fun _ => by rw [u]⟩
      · exact at_pure ⟨h.1, _, h.2, fun u => by cases u⟩
    · exact at_pure ⟨rfl, rfl, rfl⟩
  · exact low_inner k g ok (only_seeds ..) σ
  · show At _ _ ((safely x).serve _ _)
    rw [safely, serve_one]
    exact (low_sec k g ok x σ).mono fun r h => ⟨h.1, h.2.1, h.2.2.trans (note_clean ..).symm⟩
  · exact inner (only_pads ..) σ rfl fun v σ₁ e₁ => (one (.fastSign c ts msg v) _ e₁).mono fun _ h => ⟨h.1, _, h.2⟩
  · exact (one (.move (.online (.peek c r))) σ rfl).mono fun y h => Prod.ext (bare_peek _ c r _ _ h.2) h.1
  · exact low_inner k g ok (only_repad ..) σ
def view (σ : Mach G) : Mach G := (cl σ.1, σ.2)
theorem watch_clean (μ : Watch G) (z : GameState G) (s : HiddenStore G) (x : Vault G) (y) : μ.note z (clean s) x y = μ.note z s x y := by
  have : μ.Places z (clean s) x y = μ.Places z s x y := by cases x <;> rfl
  unfold Watch.note; rw [this]
theorem does (ok : k.Ok) (x : Vault G) (σ : Mach G) : At g (fun r => Does k g x (view σ) r.1 (view r.2)) (hostM k x σ) :=
  at_map ((goes k g ok x σ.1).mono fun _ h => ⟨h, (watch_clean ..).symm⟩)
theorem hit_stays (μ : Watch G) (z s) (x : Vault G) (y) (h : μ.hit) : (μ.note z s x y).hit := by
  rcases x with z | _ | _ | _ | _ | ⟨l, r, p⟩ | l | _ | ⟨x, free⟩ | _ | _ | _ <;> try exact h
  · simp only [Watch.note]
    rcases l.runBelow with e | e
    · simp only [Sum.elim_inl]; split_ifs <;> exact h
    · exact h
  · cases x <;> first | exact h | simp [Watch.note, h]
theorem log_grows (l : Log) (s : HiddenStore G) (x : SecretCall G) (y) :
    l.hashes ⊆ (l.note k s x y).hashes ∧ (¬ s.cts.Nodup → (l.note k s x y).bad = l.bad) := by
  have op (b y) : l.hashes ⊆ (l.open s b y).hashes ∧ (¬ s.cts.Nodup → (l.open s b y).bad = l.bad) := by
    cases b
    exacts [⟨List.Subset.refl _, fun n => by simp [Log.open, n]⟩, ⟨List.Subset.refl _, fun _ => rfl⟩]
  cases x <;> try exact ⟨List.Subset.refl _, fun _ => rfl⟩
  · exact ⟨List.subset_append_left .., fun _ => rfl⟩
  · simp only [Log.note]
    split
    · exact op ..
    · split_ifs
      exacts [⟨List.Subset.refl _, fun _ => rfl⟩, ⟨List.Subset.refl _, fun n => by simp [n]⟩]
  · exact op ..
theorem cts_grow {s s' : HiddenStore G} {x : SecretCall G} {y} (h : Acts k g s x y s') : s'.cts = s.cts ∨ (∃ c, x = .enc c) ∧ s.cts <+: s'.cts := by
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (c | key) | ⟨c, ct, n, x, y⟩ | ⟨c, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, c⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩
  case enc.inl =>
    rcases h with h | ⟨ct, -, -, h⟩
    exacts [.inl (congrArg _ h.2), .inr ⟨⟨_, rfl⟩, h ▸ List.prefix_append ..⟩]
  case enc.inr =>
    rcases h with h | ⟨ct, -, -, b, h⟩
    exacts [.inl (congrArg _ h.2), .inl (h ▸ rfl)]
  case pair =>
    have := h.2; split at this
    · obtain ⟨b, rfl⟩ := this; exact .inl rfl
    · subst this; split_ifs <;> exact .inl rfl
  case run =>
    have := h.2; split at this
    · obtain ⟨b, rfl⟩ := this; exact .inl rfl
    · subst this; exact .inl rfl
  case seed => exact .inl (h.2 ▸ rfl)
  case tag => exact .inl ((show s' = _ from h) ▸ rfl)
  all_goals first | exact .inl (congrArg HiddenStore.cts h.1) | exact .inl (congrArg HiddenStore.cts h)
def Out (σ : Mach G) : Prop := σ.1.2.2.Clash ∨ σ.2.hit ∨ ¬ σ.1.2.1.cts.Nodup ∧ σ.1.2.2.bad = false
theorem low_grows {x : Vault G} {σ σ' : Mach G} {y} (h : Does k g x σ y σ') : σ.1.2.2.hashes ⊆ σ'.1.2.2.hashes ∧
    (¬ σ.1.2.1.cts.Nodup → σ'.1.2.2.bad = σ.1.2.2.bad) ∧
    (σ'.1.2.1.cts = σ.1.2.1.cts ∨ IsEnc x ∧ σ'.1.2.2 = σ.1.2.2 ∧ σ.1.2.1.cts <+: σ'.1.2.1.cts) := by
  have same (e : σ'.1.2 = σ.1.2) : σ.1.2.2.hashes ⊆ σ'.1.2.2.hashes ∧ (¬ σ.1.2.1.cts.Nodup → σ'.1.2.2.bad = σ.1.2.2.bad) ∧
      (σ'.1.2.1.cts = σ.1.2.1.cts ∨ IsEnc x ∧ σ'.1.2.2 = σ.1.2.2 ∧ σ.1.2.1.cts <+: σ'.1.2.1.cts) :=
    e ▸ ⟨List.Subset.refl _, fun _ => rfl, .inl rfl⟩
  have := h.1
  cases x <;> first | exact same (congrArg _ this) | exact same (congrArg _ this.1) | exact same this.1 | skip
  refine ⟨this.2.2 ▸ (log_grows ..).1, this.2.2 ▸ (log_grows ..).2, (cts_grow k g this.2.1).imp_right ?_⟩
  rintro ⟨⟨c, rfl⟩, u⟩
  exact ⟨⟨c, _, rfl⟩, this.2.2, u⟩
theorem stays {x : Vault G} {σ σ' : Mach G} {y} (h : Does k g x σ y σ') (e : Out σ) : Out σ' := by
  obtain ⟨u1, u2, u3⟩ := low_grows k g h
  rcases e with ⟨a, ma, b, mb, e⟩ | e | e
  · exact .inl ⟨a, u1 ma, b, u1 mb, e⟩
  · exact .inr (.inl (h.2 ▸ hit_stays _ _ _ _ _ e))
  · exact .inr (.inr ⟨fun n => e.1 (u3.elim (· ▸ n) fun u => n.sublist u.2.2.sublist), (u2 e.1).trans e.2⟩)
theorem at_out (ok : k.Ok) (p : Prog (Vault G) Vault.Reply β) (σ : Mach G) (e : Out (view σ)) :
    At g (fun r => Out (view r.2)) (p.serve (hostM k) σ) := by
  induction p generalizing σ with
  | ret a => exact at_pure e
  | draw p f ih => exact at_draw fun b => ih b σ e
  | ask x f ih => exact at_bind (does k g ok x σ) fun r h => ih r.1 r.2 (stays k g h e)
theorem at_runs (ok : k.Ok) {P : β → Mach G → Prop} (p : Prog (Vault G) Vault.Reply β) (σ : Mach G) (n : ¬ Excused (view σ))
    (u : Runs k g P p (view σ)) : At g (fun r => Out (view r.2) ∨ P r.1 (view r.2) ∧ ¬ Excused (view r.2)) (p.serve (hostM k) σ) := by
  induction p generalizing σ with
  | ret a => exact at_pure (.inr ⟨u, n⟩)
  | draw p f ih => exact at_draw fun b => ih b σ n (u b)
  | ask x f ih =>
    refine at_bind (does k g ok x σ) fun r h => ?_
    by_cases e : Excused (view r.2)
    · refine (at_out k g ok _ _ ?_).mono fun _ => .inl
      rcases e with e | e | e
      · rcases (low_grows k g h).2.2 with c | c
        exacts [(n (.inl (c ▸ e))).elim, .inr (.inr ⟨e, c.2.1 ▸ u.1 c.1⟩)]
      exacts [.inl e, .inr (.inl e)]
    · exact ih r.1 r.2 e (u.2 _ _ h e)
end MoulinHelped.Linking.Mch
namespace MoulinHelped.Linking.Keep
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Linking.Mch
theorem sound : Sound := fun all G k α last ok A => by
  rw [mach_eq, Hop.chance_on, chance_zero _ _ fun g => ?_]; · rfl
  obtain ⟨Inv, start, calm, step⟩ := all G k g ok
  let Fine (s : Wires G) (σ : Mach G) := Mch.Out (view σ) ∨ Inv s (view σ) ∧ ¬ Excused (view σ)
  have walk (p : Prog (ByteMove G) ByteMove.Reply α) : ∀ s σ, Fine s σ →
      At g (fun r => Fine r.1.2 r.2) ((p.serve (Wires.answer k) s).serve (hostM k) σ) := by
    induction p with
    | ret a => exact fun s σ h => at_pure h
    | draw p f ih => exact fun s σ h => at_draw fun b => ih b s σ h
    | ask x f ih =>
      intro s σ h
      refine (serve_bind' ..) ▸ at_bind (P := fun r => Fine r.1.2 r.2) ?_ fun r h => ih r.1.1 r.1.2 r.2 h
      rcases h with h | h
      exacts [(at_out k g ok _ _ h).mono fun _ => .inl, at_runs k g ok _ _ h.2 (step x s _ h.1 h.2)]
  refine at_bind (P := fun y => Fine { pk := y.1 } y.2) (at_map (at_map (at_map (at_any fun x => .inr ⟨start _ x, ?_⟩)))) fun y h => ?_
  · simp [Excused, view, cl, clean, Log.Clash]
  rw [wire_run, Mch.serve_map]
  refine at_bind (P := fun r => ∃ s, Fine s r.2) (at_map ((walk _ _ _ h).mono fun _ u => ⟨_, u⟩)) fun r ⟨s, h⟩ =>
    at_map (at_any fun b => decide_eq_false_iff_not.2 fun u => ?_)
  rcases h with (h | h | h) | h
  · exact u.2.1 h
  · exact u.2.2 h
  · exact u.1.elim (fun v => by rw [show r.2.1.2.2.bad = false from h.2] at v; cases v) fun v => h.1 v.2
  · have := calm _ _ h.1; simp only [Calm, view, cl] at this; simp [this] at u
end MoulinHelped.Linking.Keep
