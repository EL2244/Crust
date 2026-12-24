-- Counterpart under static corruption: `MoulinHelped.Proof.LinkMachSound`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachActs
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Mch
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.OnBytes.Linking.Keep
variable {G : Setup} {α β : Type} (k : Kit G) (g : Fix')

theorem bare_ora (z : Ora) (w : Stand G) : (StepCall.move (.online (.ora z))).answer w = .ask z fun y => .ret (y, w) := rfl
theorem bare_count (w : Stand G) : (StepCall.move .look).answer w = pure ((w.w.tags, w.w.runs.length), w) := rfl
theorem bare_look (w : Stand G) : (StepCall.move (.online .look)).answer w = pure ((w.s.tags,
  w.s.runs.map (·.log.head?.elim .other (·.1.step)), w.s.stored.map fun y => (y.1, y.2.1)), w) := rfl
theorem bare_peek (o) (c r) (w : Stand G) : At o (fun y => y.2 = w) ((StepCall.move (.online (.peek c r))).answer w) := by
  simp only [StepCall.answer, Stand.answer, Stand.move, host, answer, mode]
  refine at_map (at_map (at_bind (P := fun y => y.2 = w.s) ?_ fun y h => at_pure ?_))
  · simp only [State.answer]
    split
    exacts [at_map fun _ _ => rfl, at_pure rfl]
  · rw [h]
theorem sends_stays {c : ℕ} {y : List ℕ × Bytes ⊕ Broadcast G} {z : Stand G} {b : Bool} {z' : Stand G} (h : Keep.Moves g (.sends c y) z b z') : z' = z := by
  unfold Keep.Moves at h
  simp only [StepCall.answer] at h
  rw [Common.Hop.fixed_map] at h
  obtain ⟨r, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact (congrArg Prod.snd e).symm
theorem cl_eq {σ σ' : Low' G} (h : σ'.2 = σ.2) : (cl σ').2 = (cl σ).2 := by unfold cl; rw [h]
theorem cl_two {σ σ' : Low' G} (h : cl σ' = cl σ) : σ'.1 = σ.1 ∧ (cl σ').2 = (cl σ).2 := ⟨congrArg (·.1) h, congrArg (·.2) h⟩
theorem goes (ok : k.Ok) (x : Vault G) (σ : Low' G) :
    At g (fun r => Goes k g x (cl σ) r.1 (cl r.2)) ((x.answer false).serve (low k) σ) := by
  have one (y : StepCall G) (σ' : Low' G) (e : cl σ' = cl σ) :
      At g (fun r => (cl r.2).2 = (cl σ).2 ∧ Keep.Moves g y σ.1 r.1 r.2.1) ((bare y).serve (low k) σ') := by
    rw [bare, serve_one]
    exact (low_bare k g y σ').mono fun r h => ⟨(cl_eq h.1).trans (cl_two e).2, (cl_two e).1 ▸ h.2⟩
  have after {c' : ℕ} {y' : List ℕ × Bytes ⊕ Broadcast G} {r₁ : Bool × Low' G} (h₁ : (cl r₁.2).2 = (cl σ).2 ∧ Keep.Moves g (.sends c' y') σ.1 r₁.1 r₁.2.1) : cl r₁.2 = cl σ :=
    Prod.ext (sends_stays g h₁.2) h₁.1
  have inner {γ δ : Type} {q : Low G γ} {f : γ → Low G δ} {P : δ × Low' G → Prop} (u : Only Inner q) (σ' : Low' G) (e : cl σ' = cl σ)
      (h : ∀ a σ', cl σ' = cl σ → At g P ((f a).serve (low k) σ')) : At g P ((q >>= f).serve (low k) σ') := by
    rw [serve_bind']; exact at_bind (low_inner k g ok u σ') fun r e' => h _ _ (e'.trans e)
  rcases x with z | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩ | ⟨l, c, ts, msg⟩ | ⟨c, r⟩ | l | ⟨h, P, F, links, rounds⟩
  · refine (one (.move (.online (.ora z))) σ rfl).mono fun r h => Prod.ext ?_ h.1
    have := h.2; unfold Keep.Moves at this; rw [bare_ora] at this
    exact congrArg (·.2) ((PMF.mem_support_pure_iff _ _).1 this)
  · refine (serve_map ..) ▸ at_map ((one _ σ rfl).mono fun r h => ?_)
    have := h.2; unfold Keep.Moves at this; rw [bare_count] at this
    have := (PMF.mem_support_pure_iff _ _).1 this
    exact ⟨Prod.ext (congrArg (·.2) this) h.1, congrArg (·.1.2) this⟩
  · refine (serve_map ..) ▸ at_map ((one _ σ rfl).mono fun r h => ?_)
    have := h.2; unfold Keep.Moves at this; rw [bare_look] at this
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
        rcases l.wide with _ | x
        · exact (one (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) 0) _ e₂).mono fun _ h => ⟨h.1, _, _, _, h.2⟩
        · simp only [wideStep, Bool.false_eq_true, if_false]
          refine inner (only_safely rfl) σ₂ e₂ fun v σ₃ e₃ => ?_
          exact (one (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) v) _ e₃).mono fun _ h => ⟨h.1, _, _, _, h.2⟩
    · simp only [Sum.elim_inr]
      split_ifs
      · simp only [Link.round, Bool.false_eq_true, if_false]
        rw [LawfulMonad.bind_assoc, serve_bind']
        refine at_bind (one (.sends e (.inr r)) σ rfl) fun r₁ h₁ => ?_
        have e₁ := after h₁
        split_ifs
        · exact inner (only_pads ..) r₁.2 e₁ fun v σ₁ e₂ => (one (.fastNext e r (v + l.extra)) _ e₂).mono fun _ h => ⟨h.1, _, h.2⟩
        · rw [pure_bind]; exact (one (.fastNext e r (0 + l.extra)) _ e₁).mono fun _ h => ⟨h.1, _, h.2⟩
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
  · simp only [Vault.answer, Link.round, Bool.false_eq_true, if_false]
    rw [LawfulMonad.bind_assoc, serve_bind']
    refine at_bind (one (.sends c (.inl (ts, msg))) σ rfl) fun r₁ h₁ => ?_
    have e₁ := after h₁
    split_ifs
    · exact inner (only_pads ..) r₁.2 e₁ fun v σ₁ e₂ => (one (.fastSign c ts msg v) _ e₂).mono fun _ h => ⟨h.1, _, h.2⟩
    · rw [pure_bind]; exact (one (.fastSign c ts msg 0) _ e₁).mono fun _ h => ⟨h.1, _, h.2⟩
  · exact (one (.move (.online (.peek c r))) σ rfl).mono fun y h => Prod.ext (bare_peek _ c r _ _ h.2) h.1
  · exact low_inner k g ok (only_repad ..) σ
  · have drop (P : List (Party G)) : ∀ σ : Low' G, At g (fun r => r.2 = (dropAll σ.1 P, σ.2))
        ((P.mapM fun j => (j, ·) <$> bare (.fall j) : Low G _).serve (low k) σ) := by
      induction P with
      | nil => exact fun σ => at_pure rfl
      | cons j P ih =>
        intro σ
        rw [List.mapM_cons, serve_bind', serve_map, bare, serve_one]
        refine at_bind (at_map (U := fun r => r.2 = (if σ.1.May j then σ.1.without j else σ.1, σ.2)) ((low_bare k g (.fall j) σ).mono fun r h => ?_)) fun r e => ?_
        · have := (PMF.mem_support_pure_iff _ _).1 h.2
          refine Prod.ext ?_ h.1
          show r.2.1 = _
          rw [show r.2.1 = _ from congrArg (·.2) this]; split_ifs <;> rfl
        · rw [serve_bind']
          exact at_bind (ih r.2) fun r' e' => at_pure (by rw [e', e]; rfl)
    simp only [Vault.answer]
    rw [serve_bind']
    refine at_bind (drop P σ) fun r e => ?_
    rw [serve_map, safely, serve_one, e]
    exact at_map ((low_sec k g ok (.fall h [] []) _).mono fun r h => ⟨h.1, h.2.1, h.2.2⟩)
theorem clean_shown (s : HiddenStore G) : (clean s).shownPairs.map (·.1) = s.shownPairs.map (·.1) := by
  simp [clean, List.map_map, Function.comp_def]
def view (σ : Mach G) : Mach G := (cl σ.1, σ.2)
theorem watch_clean (μ : Watch G) (z : Stand G) {s : HiddenStore G} (u : Sourced s) (x : Vault G) (y) : μ.note z (clean s) x y = μ.note z s x y := by
  have : μ.Places z (clean s) x y = μ.Places z s x y := by
    cases x with
    | fall => simp only [Watch.Places, clean_falling, u.naming]; rfl
    | step => simp only [Watch.Places, Watch.Pads, Watch.Fresh, Open, clean_shown]; rfl
    | fastSign => simp only [Watch.Places, Watch.Pads, Open, clean_shown]; rfl
    | owed => simp only [Watch.Places, Watch.Seals, Open, clean_shown]; rfl
    | sec x _ => cases x with
      | commitHash _ b => cases b <;> rfl
      | _ => rfl
    | _ => rfl
  unfold Watch.note; rw [this]
  cases x with
  | fall => simp only [u.naming]
  | sec x _ => cases x <;> rfl
  | _ => rfl
theorem does (ok : k.Ok) (x : Vault G) (σ : Mach G) (u : Sourced σ.1.2.1) :
    At g (fun r => Does k g x (view σ) r.1 (view r.2) ∧ Sourced r.2.1.2.1) (hostM k x σ) :=
  at_map fun r m => ⟨⟨goes k g ok x σ.1 r m, (watch_clean _ _ u ..).symm⟩, low_sourced k g σ.1 u r m⟩
theorem hit_stays (μ : Watch G) (z s) (x : Vault G) (y) (h : μ.hit) : (μ.note z s x y).hit := by
  rcases x with z | _ | _ | _ | _ | ⟨l, r, p⟩ | l | _ | ⟨x, free⟩ | _ | _ | _ | _ <;> try exact h
  · simp only [Watch.note]
    rcases l.runBelow with e | e
    · simp only [Sum.elim_inl]; split_ifs <;> exact h
    · exact h
  · cases x <;> first | exact h | simp [Watch.note, h]
theorem fine_try {l l' : Log} {s : HiddenStore G} (h ct) (e : l'.tried = l.tried) : (l'.try (s.dec k h ct) h ct).Fine s ↔ l.Fine s := by
  refine and_congr_right fun _ => forall₂_congr fun x m => not_congr ?_
  simp only [Log.try, e]
  split_ifs with c
  · refine List.mem_append.trans (or_iff_left fun q => ?_)
    obtain ⟨q1, q2⟩ := Prod.mk.inj (List.mem_singleton.1 q)
    have : x = (h, ct) := Prod.ext (Fin.ext q1) q2
    unfold HiddenStore.dec at c
    rcases w : s.cts.idxOf? (h, ct) with _ | n
    · exact List.idxOf?_eq_none_iff.1 w (this ▸ m)
    · rw [w] at c; cases c
  · rfl
theorem log_grows (l : Log) (s : HiddenStore G) (x : SecretCall G) (y) :
    l.hashes ⊆ (l.note k s x y).hashes ∧ (¬ l.Fine s → (l.note k s x y).bad = l.bad) ∧ ((l.note k s x y).Fine s ↔ l.Fine s) := by
  have op (b y) : l.hashes ⊆ (l.open s b y).hashes ∧ (¬ l.Fine s → (l.open s b y).bad = l.bad) ∧ (l.open s b y).tried = l.tried := by
    unfold Log.open
    rcases b.getLeft?.filter (· ∉ s.shownKems) with _ | c
    exacts [⟨List.Subset.refl _, fun _ => rfl, rfl⟩, ⟨List.Subset.refl _, fun n => by simp [n], rfl⟩]
  cases x <;> try exact ⟨List.Subset.refl _, fun _ => rfl, Iff.rfl⟩
  · exact ⟨List.subset_append_left .., fun _ => rfl, Iff.rfl⟩
  · simp only [Log.note]
    split
    · exact ⟨(op ..).1, (op ..).2.1, fine_try k _ _ (op ..).2.2⟩
    · split_ifs
      · exact ⟨List.Subset.refl _, fun _ => rfl, fine_try k _ _ rfl⟩
      · exact ⟨(op ..).1, fun n => by simpa [Log.try, n] using (op ..).2.1 n, fine_try k _ _ (op ..).2.2⟩
  · exact ⟨(op ..).1, (op ..).2.1, fine_try k _ _ (op ..).2.2⟩
theorem cts_grow {s s' : HiddenStore G} {x : SecretCall G} {y} (h : Acts k g s x y s') : s'.cts = s.cts ∨ (∃ c, x = .enc c) ∧ s.cts <+: s'.cts := by
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (c | key) | ⟨c, ct, n, x, y⟩ | ⟨c, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, c⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩ | _ | _
  case enc.inl =>
    rcases h with h | ⟨ct, -, -, o, -, -, -, h⟩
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
  case fall => obtain ⟨P, rfl, -⟩ := h; exact .inl rfl
  case source => exact .inl ((show s' = _ from h) ▸ rfl)
  case seed => exact .inl (h.2 ▸ rfl)
  case tag => exact .inl ((show s' = _ from h) ▸ rfl)
  all_goals first | exact .inl (congrArg HiddenStore.cts h.1) | exact .inl (congrArg HiddenStore.cts h)
def Out (σ : Mach G) : Prop := σ.1.2.2.Clash ∨ σ.2.hit ∨ ¬ σ.1.2.2.Fine σ.1.2.1 ∧ σ.1.2.2.bad = false
theorem fine_of {l : Log} {s s' : HiddenStore G} (e : s.cts <+: s'.cts) (h : l.Fine s') : l.Fine s :=
  ⟨h.1.sublist e.sublist, fun x m => h.2 x (e.subset m)⟩
theorem fine_same {l : Log} {s s' : HiddenStore G} (e : s'.cts = s.cts) : l.Fine s' ↔ l.Fine s := by unfold Log.Fine; rw [e]
theorem low_grows {x : Vault G} {σ σ' : Mach G} {y} (h : Does k g x σ y σ') : σ.1.2.2.hashes ⊆ σ'.1.2.2.hashes ∧
    (¬ σ.1.2.2.Fine σ.1.2.1 → σ'.1.2.2.bad = σ.1.2.2.bad) ∧
    ((σ'.1.2.2.Fine σ'.1.2.1 ↔ σ.1.2.2.Fine σ.1.2.1) ∨ IsEnc x ∧ σ'.1.2.2 = σ.1.2.2 ∧ σ.1.2.1.cts <+: σ'.1.2.1.cts) := by
  have same (e : σ'.1.2 = σ.1.2) : σ.1.2.2.hashes ⊆ σ'.1.2.2.hashes ∧ (¬ σ.1.2.2.Fine σ.1.2.1 → σ'.1.2.2.bad = σ.1.2.2.bad) ∧
      ((σ'.1.2.2.Fine σ'.1.2.1 ↔ σ.1.2.2.Fine σ.1.2.1) ∨ IsEnc x ∧ σ'.1.2.2 = σ.1.2.2 ∧ σ.1.2.1.cts <+: σ'.1.2.1.cts) :=
    e ▸ ⟨List.Subset.refl _, fun _ => rfl, .inl Iff.rfl⟩
  have := h.1
  cases x <;> first | exact same (congrArg _ this) | exact same (congrArg _ this.1) | exact same this.1 | skip
  · refine ⟨this.2.2 ▸ (log_grows ..).1, this.2.2 ▸ (log_grows ..).2.1, (cts_grow k g this.2.1).imp (fun e => ?_) ?_⟩
    · rw [fine_same e, this.2.2]; exact (log_grows ..).2.2
    · rintro ⟨⟨c, rfl⟩, u⟩
      exact ⟨⟨c, _, rfl⟩, this.2.2, u⟩
  · obtain ⟨-, ⟨P, e, -⟩, e'⟩ := this
    refine ⟨e' ▸ List.Subset.refl _, fun _ => by rw [e'], .inl ?_⟩
    rw [e']; exact fine_same (by rw [e])
theorem stays {x : Vault G} {σ σ' : Mach G} {y} (h : Does k g x σ y σ') (e : Out σ) : Out σ' := by
  obtain ⟨u1, u2, u3⟩ := low_grows k g h
  rcases e with ⟨a, ma, b, mb, e⟩ | e | e
  · exact .inl ⟨a, u1 ma, b, u1 mb, e⟩
  · exact .inr (.inl (h.2 ▸ hit_stays _ _ _ _ _ e))
  · exact .inr (.inr ⟨fun n => e.1 (u3.elim (·.1 n) fun u => fine_of u.2.2 (u.2.1 ▸ n)), (u2 e.1).trans e.2⟩)
theorem at_out (ok : k.Ok) (p : Prog (Vault G) Vault.Reply β) (σ : Mach G) (w : Sourced σ.1.2.1) (e : Out (view σ)) :
    At g (fun r => Sourced r.2.1.2.1 ∧ Out (view r.2)) (p.serve (hostM k) σ) := by
  induction p generalizing σ with
  | ret a => exact at_pure ⟨w, e⟩
  | draw p f ih => exact at_draw fun b => ih b σ w e
  | ask x f ih => exact at_bind (does k g ok x σ w) fun r h => ih r.1 r.2 h.2 (stays k g h.1 e)
theorem at_runs (ok : k.Ok) {P : β → Mach G → Prop} (p : Prog (Vault G) Vault.Reply β) (σ : Mach G) (w : Sourced σ.1.2.1) (n : ¬ Excused (view σ))
    (u : Runs k g P p (view σ)) :
    At g (fun r => Sourced r.2.1.2.1 ∧ (Out (view r.2) ∨ P r.1 (view r.2) ∧ ¬ Excused (view r.2))) (p.serve (hostM k) σ) := by
  induction p generalizing σ with
  | ret a => exact at_pure ⟨w, .inr ⟨u, n⟩⟩
  | draw p f ih => exact at_draw fun b => ih b σ w n (u b)
  | ask x f ih =>
    refine at_bind (does k g ok x σ w) fun r ⟨h, w'⟩ => ?_
    by_cases e : Excused (view r.2)
    · refine (at_out k g ok _ _ w' ?_).mono fun _ => And.imp_right .inl
      rcases e with e | e | e
      · rcases (low_grows k g h).2.2 with c | c
        exacts [(n (.inl fun f => e (c.2 f))).elim, .inr (.inr ⟨e, c.2.1 ▸ u.1 c.1⟩)]
      exacts [.inl e, .inr (.inl e)]
    · exact ih r.1 r.2 w' e (u.2 _ _ h e)
end MoulinHelped.Adaptive.OnBytes.Linking.Mch
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.OnBytes.Linking.Mch
theorem sound : Sound := fun all G k α last ok A => by
  rw [mach_eq, Hop.chance_on, chance_zero _ _ fun g => ?_]; · rfl
  obtain ⟨Inv, start, calm, step⟩ := all G k g ok
  let Fine (s : Wires G) (σ : Mach G) := Sourced σ.1.2.1 ∧ (Mch.Out (view σ) ∨ Inv s (view σ) ∧ ¬ Excused (view σ))
  have walk (p : Prog (ByteMove G) ByteMove.Reply α) : ∀ s σ, Fine s σ →
      At g (fun r => Fine r.1.2 r.2) ((p.serve (Wires.answer k) s).serve (hostM k) σ) := by
    induction p with
    | ret a => exact fun s σ h => at_pure h
    | draw p f ih => exact fun s σ h => at_draw fun b => ih b s σ h
    | ask x f ih =>
      intro s σ h
      refine (serve_bind' ..) ▸ at_bind (P := fun r => Fine r.1.2 r.2) ?_ fun r h => ih r.1.1 r.1.2 r.2 h
      obtain ⟨w, h | h⟩ := h
      exacts [(at_out k g ok _ _ w h).mono fun _ => And.imp_right .inl, at_runs k g ok _ _ w h.2 (step x s _ h.1 rfl h.2)]
  refine at_bind (P := fun y => Fine { pk := y.1 } y.2) (at_map (at_map (at_map (at_any fun x => ⟨⟨rfl, nofun, nofun⟩, .inr ⟨start _ x, ?_⟩⟩)))) fun y h => ?_
  · simp [Excused, view, cl, clean, Log.Clash, Log.Fine]
  rw [wire_run, Mch.serve_map]
  refine at_bind (P := fun r => ∃ s, Fine s r.2) (at_map ((walk _ _ _ h).mono fun _ u => ⟨_, u⟩)) fun r ⟨s, h⟩ =>
    at_map (at_any fun b => decide_eq_false_iff_not.2 fun u => ?_)
  obtain ⟨-, (h | h | h) | h⟩ := h
  · exact u.2.1 h
  · exact u.2.2 h
  · exact u.1.elim (fun v => by rw [show r.2.1.2.2.bad = false from h.2] at v; cases v) fun v => h.1 v.2
  · have := calm _ _ h.1; simp only [Calm, view, cl] at this; simp [this] at u
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
