import MoulinHelped.Live.Proof.Completes.Top
import MoulinHelped.Live.Proof.Link.Lifetime
/-! # Liveness of helped Moulin: each outcome comes from a session that the honest signers ran -/
open MoulinMajority
open Common.Hop MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live.Real
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (later G g)}

theorem gives_all {ι : Sort _} {p : Coordinator G α} {Q : ι → α → CoordRuns G → St (later G g) → Prop} (h : ∀ i, Gives (strict G g) p m z (Q i)) :
    Gives (strict G g) p m z fun a m' z' => ∀ i, Q i a m' z' := Wp.all h
theorem gives_of_map {p : Coordinator G α} {f : α → β} {Q : β → CoordRuns G → St (later G g) → Prop} (h : Gives (strict G g) (f <$> p) m z Q) :
    Gives (strict G g) p m z fun a => Q (f a) := Wp.of_bind h

variable (g) (x : ℕ) (P : OnlineRun G → Prop)
def Leaves (p : Coordinator G α) (R : α → Prop := fun _ => True) : Prop :=
  ∀ m (z : St (later G g)), Sits x P m z.2.1 → Gives (strict G g) p m z fun a m' z' => m.Le m' ∧ Sits x P m' z'.2.1 ∧ R a
variable {g x P}
namespace Leaves
variable {p p' : Coordinator G α} {R : α → Prop}
theorem pure {a : α} (h : R a := by trivial) : Leaves g x P (Pure.pure a : Coordinator G α) R := fun _ _ h' => Gives.pure ⟨.refl _, h', h⟩
theorem bind {f : α → Coordinator G β} {R' : β → Prop} (h : Leaves g x P p R) (hf : ∀ a, R a → Leaves g x P (f a) R') : Leaves g x P (p >>= f) R' :=
  fun m z h' => Gives.bind ((h m z h').mono fun a m' z' e => (hf a e.2.2 m' z' e.2.1).mono fun _ _ _ e' => ⟨e.1.trans e'.1, e'.2⟩)
theorem ite {c : Prop} [Decidable c] (h : Leaves g x P p R) (h' : Leaves g x P p' R) : Leaves g x P (if c then p else p') R := by
  split_ifs; exacts [h, h']
theorem after {y : OnlineMove G} (hy : ¬ y.Names x) : Leaves g x P (move (.online y)) := fun _ _ h => Gives.move fun _ hr => by
  obtain ⟨u, hu, rfl⟩ := late_mem hr
  exact ⟨.refl _, h.keep (spares_answer_mem y _ u hu) (List.Subset.refl _) hy, trivial⟩
theorem next {c r} {p : Private G} (h : c ≠ x) : Leaves g x P (move (.online (.next c r p)) : Coordinator G (Response G)) := after h.symm
theorem wave {c ts msg} (h : c ≠ x) : Leaves g x P (move (.online (.sign c ts msg)) : Coordinator G (Response G)) := after h.symm
variable {t : Task G}
theorem gather {v opens} {y : Party G → Coordinator G (Response G)} (h : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j)) :
    Leaves g x P (MoulinHelped.gather t v opens y) fun r => ∀ j ∈ t.parties \ G.corrupt, (r.2.2 j).2 ≠ x := fun m z h₀ =>
  (Gives.gather (μ := strict G g) (fun m z => Sits x P m z.2.1) (fun _ _ _ => True) (fun _ y _ _ => y.2.2 ≠ x)
    (fun j hj m z hI _ => Gives.visit_late ((h j hj m z hI).mono fun w m₁ z₁ h₁ => ⟨h₁.1.trans (CoordRuns.le_append ..),
      h₁.2.1.keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial, hI.lt.ne', fun _ _ _ => ⟨id, fun _ => id⟩⟩))
    (fun m m' z z' hf le hI => ⟨hI.keep (spares_free hf) le.2.1 hI.1, fun _ _ _ => id⟩) h₀ fun _ _ => trivial).mono
    fun _ _ _ ⟨h₀, h₁, _, _, h₂⟩ => ⟨h₀, h₁, h₂⟩
theorem late (i S) (p : PostCommit G β) : ∀ v y new opens c due, (∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j)) → (new = false → ∀ j ∈ t.parties \ G.corrupt, c j ≠ x) →
    ((new = false) ∨ ∃ f k, p.run g = .send f k) →
    Leaves g x P (coordAfterCommit t i S p v y new opens c due) fun r => ∀ q ∈ r.getRight?, ∀ j ∈ t.parties \ G.corrupt, q.2 j ≠ x := by
  induction p with
  | ask y k ih =>
    intro v y new opens c due h hc first m z hz
    rw [coordAfterCommit]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ _ _ _ _ _ _ h hc first m z hz
  | done b =>
    rintro v y new opens c due h hc (e | ⟨_, _, e⟩)
    · rw [late_done]; exact (gather h).bind fun _ _ => pure (by split_ifs <;> first | (intro q hq; cases hq; exact hc e) | exact nofun)
    · cases e
  | fail =>
    rintro v y new opens c due h hc (e | ⟨_, _, e⟩)
    · rw [late_fail]; exact (gather h).bind fun _ _ => pure (by split_ifs <;> first | (intro q hq; cases hq; exact hc e) | exact nofun)
    · cases e
  | send f k ih =>
    intro v y new opens c due h hc _
    rw [late_fly]
    refine (gather h).bind fun r hr => ite (pure nofun) (ite (pure nofun) ?_)
    have ne : ∀ j ∈ t.parties \ G.corrupt, (if new then fun j => (r.2.2 j).2 else c) j ≠ x := by cases new; exacts [hc rfl, hr]
    cases tested t f (bodies r.2.1)
    · exact pure nofun
    · exact ite (pure fun q hq => by cases hq; exact ne) (ih _ _ _ _ _ _ _ _ (fun j hj => next (ne j hj)) (fun _ => ne) (.inl rfl))
end Leaves

def At (I : SessionId G) (d : Transcript G) (l : Option (ℕ∞ × List (Message G))) (j : Party G) (c : ℕ) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  ∃ no, Numbered I no z.1 ∧ Sits c (IsRun g j no d l) m z.2.1
theorem At.keep {I d l j c K} (h : At I d l j c m z) (e : z.1.committed <+: z'.1.committed) (sp : z.2.1.Spares K z'.2.1) (le : m.online ⊆ m'.online)
    (k : K c) : At I d l j c m' z' := let ⟨no, h1, h2⟩ := h; ⟨no, h1.grows e, h2.keep sp le k⟩
theorem At.ne {I I' d d' l l' j j' c c'} (h : At I d l j c m z) (h' : At I' d' l' j' c' m z) (ne : j ≠ j') : c ≠ c' := by
  rintro rfl
  obtain ⟨_, -, -, a, ha, e, -⟩ := h
  obtain ⟨_, -, -, a', ha', e', -⟩ := h'
  cases ha.symm.trans ha'; exact ne (e.symm.trans e')
variable (g) in
def Stays (P : St (later G g) → Prop) : Prop := Steady (strict G g) fun z => MoulinHelped.Reached g z ∧ P z
theorem free_passed (hG : G.Ok) (h : MoulinHelped.Reached g z) (hf : Free (strict G g) m z z') : z.1.committed <+: z'.1.committed :=
  (free_grows hG (planned G hG) hf (glob hG (planned G hG) h).sane).passed
variable (t : Task G) (I : SessionId G)
def DoorL (N : ℕ∞) (d : Transcript G) (l : List (RoundSeen G)) (J : St (later G g) → Prop) (v : View G) (x : Party G → Coordinator G (Response G)) (new opens : Bool)
    (c : Party G → ℕ) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  Gives (strict G g) (gather t v opens x) m z fun y m' z' => m.Le m' ∧ ((∀ j ∈ t.parties \ G.corrupt, ∃ b, y.2.1 j = .sent b) → J z') ∧
    ∀ j ∈ t.parties \ G.corrupt, (new = false → At I d none j (c j) m' z') ∧
      ∀ b, y.2.1 j = .sent b → N - l.length ≠ 0 → At I d (some (N, b :: logs l j)) j (if new then (y.2.2 j).2 else c j) m' z'
variable {t I} {d : Transcript G} {J : St (later G g) → Prop} {c : Party G → ℕ} {N : ℕ∞}
theorem door_nextL (hG : G.Ok) (hJ : Stays g J) (hz : MoulinHelped.Reached g z) (j₀ : J z) {l : List (RoundSeen G)} (ne : l ≠ []) (v v' : View G)
    (h : ∀ j ∈ t.parties \ G.corrupt, At I d (some (N, logs l j)) j (c j) m z) :
    DoorL t I N ⟨d.task, v'.broadcast :: d.past⟩ l J v (fun j => move (.online (.next (c j) v'.broadcast (v'.priv j)))) false false c m z := by
  refine (Gives.gather (μ := strict G g) (fun _ z => MoulinHelped.Reached g z ∧ J z) (fun j m z => At I d (some (N, logs l j)) j (c j) m z)
    (fun j y m z => At I ⟨d.task, v'.broadcast :: d.past⟩ none j (c j) m z ∧ ∀ b, y.1 = .sent b → N - l.length ≠ 0 →
      At I ⟨d.task, v'.broadcast :: d.past⟩ (some (N, b :: logs l j)) j (c j) m z)
    (fun j hj m z hI hP => Gives.visit_late (Gives.move fun r hr => ?_)) (fun m m' z z' hf le hI => ⟨hJ.free hf hI, fun j _ y h =>
      have k {l'} (h : At I ⟨d.task, v'.broadcast :: d.past⟩ l' j (c j) m z) := h.keep (free_passed hG hI.1 hf) (spares_free hf) le.2.1 h.choose_spec.2.1
      ⟨k h.1, fun b e u => k (h.2 b e u)⟩⟩) ⟨hz, j₀⟩ h).mono
    fun y m' z' ⟨le, hI, said, hd, hp⟩ => ⟨le, fun _ => hI.2, fun j hj => ⟨fun _ => (hp j hj).1, fun b e => (hp j hj).2 b (heard_sent hd hj e)⟩⟩
  have st := hJ _ _ hI r hr
  rw [late_eq hr] at st ⊢
  have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.next (c j) v'.broadcast (v'.priv j)) z.2.1
  obtain ⟨b₀, l₀, e₀⟩ : ∃ b₀ l₀, logs l j = b₀ :: l₀ := List.exists_cons_of_ne_nil (by simpa [logs] using ne)
  obtain ⟨no, hn, hs⟩ := id hP
  rw [e₀] at hs
  obtain ⟨n1, n2⟩ := next_run (g := g) (r := v'.broadcast) (p := v'.priv j) hs
  refine ⟨CoordRuns.le_append .., st, ⟨⟨no, hn, n1.keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial⟩, fun b e u =>
    ⟨no, hn, e₀ ▸ (n2 b e (by rw [← e₀]; simpa [logs] using u)).keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial⟩⟩, fun j' _ ne' => ?_⟩
  have k {d' l'} (h : At I d' l' j' (c j') m z) := h.keep (K := (· ≠ c j))
    (z' := (z.1, (Hop.eval g (State.answer realHooks (.next (c j) v'.broadcast (v'.priv j)) z.2.1)).2, z.2.2)) (m' := { m with
    prep := m.prep ++ List.Ico z.1.runs.length z.1.runs.length, online := m.online ++ List.Ico z.2.1.runs.length
      (Hop.eval g (State.answer realHooks (.next (c j) v'.broadcast (v'.priv j)) z.2.1)).2.runs.length }) (List.prefix_refl _) sp (List.subset_append_left _ _)
    (show c j' ≠ c j from h.ne hP ne')
  exact ⟨k, fun y h => ⟨k h.1, fun b e u => k (h.2 b e u)⟩⟩
theorem wave_tag {s : State G} {c j no} {d : Transcript G} {ts msg b} (h : Sits c (IsRun g j no d none) m s) (hj : j ∈ d.task.parties)
    (e : (Hop.eval g (State.answer realHooks (.sign c ts msg) s)).1 = .sent b) :
    ∃ τ ∈ (Hop.eval g (State.answer realHooks (.sign c ts msg) s)).2.tags, τ.1 = j ∧ τ.2.1 = ⟨d.task, { request := (ts, msg) } :: d.past⟩ := by
  obtain ⟨-, a, ha, rfl, -, rfl, -⟩ := h
  simp only [answer_wave, ha] at e ⊢
  rcases hk : a.result with _ | _ | pool <;> rw [hk] at e <;> dsimp only at e ⊢
  · cases e
  · cases e
  split_ifs at e ⊢
  swap
  · cases e
  obtain ⟨-, _, -, -, -, -, -, -, -, -, h⟩ := MoulinHelped.settle_spec (g := g) (o := fun _ => a.own.2) (m := { online := [s.runs.length] })
    ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (waved_get (s := s) (c := c) (a := a) (pool := pool) (ts := ts) (msg := msg)) rfl rfl
    List.mem_cons_self
  exact ⟨_, h hj, rfl, rfl⟩
theorem tags_step {x : Move G} {r} (hr : r ∈ (step Task.plan (strict G g) x z).support) : z.2.1.tags ⊆ r.2.2.1.tags := by
  by_cases e : ∃ y, x = .online y
  · obtain ⟨y, rfl⟩ := e
    obtain ⟨u, hu, rfl⟩ := late_mem hr; exact (spares_answer_mem y _ u hu).1.1
  · exact (spares_early (fun y e' => e ⟨y, e'⟩) hr fun _ => True).1.1
def Tagged (s : State G) (d : Transcript G) : Prop := ∀ j ∈ d.task.parties \ G.corrupt, ∃ τ ∈ s.tags, τ.1 = j ∧ τ.2.1 = d
theorem signed_stays (d : Transcript G) : Stays g fun z => Tagged z.2.1 d := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, fun j hj => let ⟨τ, h, h'⟩ := hz.2 j hj; ⟨τ, tags_step hr h, h'⟩⟩
theorem door_waveL (hG : G.Ok) (hz : MoulinHelped.Reached g z) (dt : d.task = t) (ts msg) (h : ∀ j ∈ t.parties \ G.corrupt, At I d none j (c j) m z) :
    DoorL t I ⊤ ⟨d.task, { request := (ts, msg) } :: d.past⟩ [] (fun z => Tagged z.2.1 ⟨d.task, { request := (ts, msg) } :: d.past⟩) {}
      (fun j => move (.online (.sign (c j) ts msg))) true true c m z := by
  refine (Gives.gather (μ := strict G g) (fun _ z => MoulinHelped.Reached g z) (fun j m z => At I d none j (c j) m z)
    (fun j y m z => ∀ b, y.1 = .sent b → At I ⟨d.task, { request := (ts, msg) } :: d.past⟩ (some (⊤, [b])) j y.2.2 m z ∧
      ∃ τ ∈ z.2.1.tags, τ.1 = j ∧ τ.2.1 = ⟨d.task, { request := (ts, msg) } :: d.past⟩)
    (fun j hj m z hI hP => Gives.visit_late (Gives.move fun r hr => ?_)) (fun m m' z z' hf le hI => ⟨reached_steady.free hf hI, fun j _ y h b e =>
      ⟨(h b e).1.keep (free_passed hG hI hf) (spares_free hf) le.2.1 (h b e).1.choose_spec.2.1,
        let ⟨τ, h1, h2⟩ := (h b e).2; ⟨τ, (spares_free hf).1.1 h1, h2⟩⟩⟩) hz h).mono
    fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, fun all j hj => let ⟨b, e⟩ := all j (dt ▸ hj); (hp j (dt ▸ hj) b (heard_sent hd (dt ▸ hj) e)).2,
      fun j hj => ⟨nofun, fun b e _ => (hp j hj b (heard_sent hd hj e)).1⟩⟩
  have st := reached_steady _ _ hI r hr
  rw [late_eq hr] at st ⊢
  have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.sign (c j) ts msg) z.2.1
  obtain ⟨no, hn, hs⟩ := id hP
  obtain ⟨-, n2⟩ := wave_run (g := g) (ts := ts) (msg := msg) hs
  refine ⟨CoordRuns.le_append .., st, fun b e => ⟨?_, wave_tag hs (dt ▸ (mem_sdiff.1 hj).1) e⟩, fun j' _ ne' => ?_⟩
  · obtain ⟨lt, a, ha, hr⟩ := n2 b e
    exact ⟨no, hn, List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, lt⟩), a, ha, hr⟩
  have k {d' l' c'} (h : At I d' l' j' c' m z) := h.keep (K := (· ≠ c j))
    (z' := (z.1, (Hop.eval g (State.answer realHooks (.sign (c j) ts msg) z.2.1)).2, z.2.2)) (m' := { m with
    prep := m.prep ++ List.Ico z.1.runs.length z.1.runs.length, online := m.online ++ List.Ico z.2.1.runs.length
      (Hop.eval g (State.answer realHooks (.sign (c j) ts msg) z.2.1)).2.runs.length }) (List.prefix_refl _) sp (List.subset_append_left _ _)
    (show c' ≠ c j from h.ne hP ne')
  exact ⟨k, fun y h b e => ⟨k (h b e).1, let ⟨τ, h1, h2⟩ := (h b e).2; ⟨τ, sp.1.1 h1, h2⟩⟩⟩
theorem marks_brief (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) :
    ∀ u ∈ (fixed g (State.fastSettle realHooks c x p s)).support, s.fast.marks ⊆ u.2.fast.marks ∧ ∀ a ∈ s.runs[c]?, ∀ f k,
      p.run g = .send f k → (∀ v, f.holds v) → u.2.Marked a.party a.transcript := by
  have quiet {p : PostCommit G Unit} {s : State G} {u : Response G × State G} (hu : u ∈ (fixed g (pure (.quiet, s) : X _)).support)
      (n : s.runs[c]? = none ∨ ∀ f k, p.run g ≠ .send f k) : s.fast.marks ⊆ u.2.fast.marks ∧ ∀ a ∈ s.runs[c]?, ∀ f k,
        p.run g = .send f k → (∀ v, f.holds v) → u.2.Marked a.party a.transcript := by
    cases (PMF.mem_support_pure_iff ..).1 hu
    exact ⟨List.Subset.refl _, fun a ha f k e _ => n.elim (fun n => by rw [n] at ha; cases ha) fun n => absurd e (n f k)⟩
  induction p generalizing s with
  | ask z k ih =>
    intro u hu
    rw [State.fastSettle] at hu
    rcases ha : s.runs[c]? with _ | a <;> rw [ha, Option.elim] at hu
    · exact ha ▸ quiet hu (.inl ha)
    simp only [realHooks, id, fixed_bind, fixed_eval g (noDraw_serve' a z), eval_serve, PMF.pure_bind] at hu
    have := ih _ _ u hu
    rw [(served_spec (s := s) a z (z.at g)).1, ha, show (s.served a z (z.at g)).fast = s.fast by cases z <;> rfl] at this
    exact this
  | send f k =>
    intro u hu
    rw [State.fastSettle] at hu
    rcases ha : s.runs[c]? with _ | a <;> rw [ha, Option.elim] at hu
    · exact ha ▸ quiet hu (.inl ha)
    rw [fixed_map, PMF.mem_support_map_iff] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    change r ∈ (fixed g (State.padded a f x s)).support at hr
    unfold State.padded at hr
    split_ifs at hr with hh
    · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hr⟩ := hr
      cases (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨List.subset_cons_self .., fun _ e _ _ _ _ => by cases e; exact List.mem_cons_self⟩
    · cases (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨List.Subset.refl _, fun _ _ _ _ e all => by cases e; exact absurd (all _) hh⟩
  | done b => exact fun u hu => quiet (by rwa [State.fastSettle] at hu <;> nofun) (.inr nofun)
  | fail => exact fun u hu => quiet (by rwa [State.fastSettle] at hu <;> nofun) (.inr nofun)
theorem marks_answer (x : OnlineMove G) (s : State G) : ∀ u ∈ (fixed g (State.answer realHooks x s)).support, s.fast.marks ⊆ u.2.fast.marks := by
  intro u hu
  have same {β : Type} {y : β} {u : β × State G} (hu : u ∈ (fixed g (pure (y, s) : X _)).support) : s.fast.marks ⊆ u.2.fast.marks := by
    cases (PMF.mem_support_pure_iff ..).1 hu; exact List.Subset.refl _
  cases x with
  | ora z => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map g _ _ ▸ hu); exact List.Subset.refl _
  | look => exact same hu
  | next c r p =>
    rw [fixed_eval g (noDraw_answer _ _), PMF.mem_support_pure_iff] at hu
    subst hu
    rw [answer_next]
    split; · exact List.Subset.refl _
    split; exacts [List.Subset.refl _, List.Subset.refl _, by rewrite [settle_side]; exact List.Subset.refl _]
  | sign c ts msg =>
    rw [fixed_eval g (noDraw_answer _ _), PMF.mem_support_pure_iff] at hu
    subst hu
    rw [answer_wave]
    split; · exact List.Subset.refl _
    split
    · split_ifs; exacts [by rewrite [settle_side]; exact List.Subset.refl _, List.Subset.refl _]
    · exact List.Subset.refl _
  | fastSign c ts msg v =>
    rw [answer_brief] at hu
    split at hu; · exact same hu
    split at hu
    · split_ifs at hu; exacts [(marks_brief _ _ _ _ u hu).1, same hu]
    · exact same hu
  | fastNext c r v =>
    rw [answer_onward] at hu
    split at hu; exacts [(marks_brief _ _ _ _ u hu).1, same hu]
  | peek c r =>
    rw [answer_peek] at hu
    split at hu
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map g _ _ ▸ hu); exact List.Subset.refl _
    · exact same hu
theorem marks_step {x : Move G} {r} (hr : r ∈ (step Task.plan (strict G g) x z).support) : z.2.1.fast.marks ⊆ r.2.2.1.fast.marks := by
  cases x with
  | online y => obtain ⟨u, hu, rfl⟩ := late_mem hr; exact marks_answer y _ u hu
  | reply c r' p =>
    refine (strict_reply hr).elim (fun h => by rewrite [h.1.above]; exact List.Subset.refl _) fun ⟨_, _, _, _, h⟩ => ?_
    obtain ⟨u, -, e⟩ := enter_eval h.enter
    rewrite [show r.2.2.1 = _ from congrArg Prod.snd e, settle_side]; exact List.Subset.refl _
  | look => cases (PMF.mem_support_pure_iff ..).1 (step_look (z := z) Task.plan ▸ hr); exact List.Subset.refl _
  | abort c =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_stop] at hr
    rewrite [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 hr)).2]; exact List.Subset.refl _
  | start j t =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_start] at hr
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hu
    rewrite [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 hr)).2]; exact List.Subset.refl _
def AllMarked (s : State G) (d : Transcript G) : Prop := ∀ j ∈ d.task.signers \ G.corrupt, s.Marked j d
theorem marked_stays (d : Transcript G) : Stays g fun z => AllMarked z.2.1 d := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, fun j hj => List.map_subset _ (marks_step hr) (hz.2 j hj)⟩
theorem short_first (t : Task G) (j p ts msg) : ∃ f k, (fastSigning t j p ts msg).run g = .send f k ∧ ∀ v, f.holds v := ⟨_, _, rfl, fun _ => trivial⟩
theorem short_mark {s : State G} {j no ts msg v} {c : ℕ} (h : Sits c (IsRun g j no d none) m s) :
    ∀ u ∈ (fixed g (State.answer realHooks (.fastSign c ts msg v) s)).support,
      ∀ b, u.1 = .sent b → u.2.Marked j ⟨d.task, { request := (ts, msg), fast := true } :: d.past⟩ := by
  intro u hu
  obtain ⟨hc, a, ha, rfl, h2, rfl, h4⟩ := id h
  simp only [answer_brief, ha] at hu
  split at hu
  · split_ifs at hu
    · obtain ⟨f, k, e, all⟩ := short_first (g := g) a.transcript.task a.party ‹ReadyBatch› ts msg
      exact fun _ _ => (marks_brief _ _ _ _ u hu).2 _ (briefed_get ..) f k e all
    · cases (PMF.mem_support_pure_iff ..).1 hu; nofun
  · cases (PMF.mem_support_pure_iff ..).1 hu; nofun
theorem signers_old (t : Task G) : t.signers ⊆ t.parties := by cases t <;> first | exact filter_subset _ _ | exact empty_subset _
theorem door_short (hG : G.Ok) (hz : MoulinHelped.Reached g z) (dt : d.task = t) (ts msg) (plus : Party G → Vals) (h : ∀ j ∈ t.parties \ G.corrupt, At I d none j (c j) m z) :
    Gives (strict G g) (gather (t.among t.signers) {} true fun j => move (.online (.fastSign (c j) ts msg (plus j)))) m z fun y _ z' =>
      (∀ j ∈ (t.among t.signers).parties \ G.corrupt, ∃ b, y.2.1 j = .sent b) → AllMarked z'.2.1 ⟨d.task, { request := (ts, msg), fast := true } :: d.past⟩ := by
  have free {m : CoordRuns G} {z z' : St (later G g)} (hf : Free (strict G g) m z z') : z.2.1.fast.marks ⊆ z'.2.1.fast.marks :=
    Steady.free (I := fun y : St (later G g) => z.2.1.fast.marks ⊆ y.2.1.fast.marks) (fun _ _ h _ hr => List.Subset.trans h (marks_step hr)) hf (List.Subset.refl _)
  have into {j} (hj : j ∈ d.task.signers \ G.corrupt) : j ∈ (t.among t.signers).parties \ G.corrupt :=
    mem_sdiff.2 ⟨Task.mem_among (dt ▸ (mem_sdiff.1 hj).1) (signers_old t (dt ▸ (mem_sdiff.1 hj).1)), (mem_sdiff.1 hj).2⟩
  refine (Gives.gather (μ := strict G g) (fun _ z => MoulinHelped.Reached g z) (fun j m z => At I d none j (c j) m z)
    (fun j y _ z => ∀ b, y.1 = .sent b → z.2.1.Marked j ⟨d.task, { request := (ts, msg), fast := true } :: d.past⟩)
    (fun j hj m z hI hP => Gives.visit_late (Gives.move fun r hr => ?_)) (fun m m' z z' hf le hI => ⟨reached_steady.free hf hI, fun j _ y h b e =>
      List.map_subset _ (free hf) (h b e)⟩) hz fun j hj => h j (sdiff_subset_sdiff (Task.among_old t (signers_old t)) subset_rfl hj)).mono
    fun y m' z' ⟨_, _, said, hd, hp⟩ all j hj => let ⟨b, e⟩ := all j (into hj); hp j (into hj) b (heard_sent hd (into hj) e)
  have st := reached_steady _ _ hI r hr
  have mk := marks_step hr
  obtain ⟨u, hu, rfl⟩ := late_mem hr
  obtain ⟨no, hn, hs⟩ := id hP
  refine ⟨CoordRuns.le_append .., st, short_mark hs u hu, fun j' _ ne' => ⟨fun h => ?_, fun y h b e => List.map_subset _ mk (h b e)⟩⟩
  exact h.keep (K := (· ≠ c j)) (List.prefix_refl _) (spares_answer_mem _ _ u hu) (List.subset_append_left _ _) (h.ne hP ne')
theorem dropShort_fly {i S hub} (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G β) (v x new c named) :
    forgetCommands (Recording.fastSession t i S hub (.send s k) v x new c named) = gather (t.among t.signers) v new (fun j => forgetCommands (x j)) >>= fun y =>
      let c := if new then fun j => (y.2.2 j).2 else c
      let seen (r : Broadcast G) : RoundSeen G := ⟨bodies y.2.1, { broadcast := r, priv := fun j => ⟨fun _ => none, fun _ _ => named j, ∅⟩ }, some fun _ => (s.body hub).sum⟩
      if (sortMessages (t.among t.signers) y.2.1 Sends S).Nonempty then pure (some (sortMessages (t.among t.signers) y.2.1 Sends S), []) else
      if s.step matches .release _ then pure (none, [seen {}]) else
      forgetCommands (Recording.fastSession t i S hub (k { sum := y.1.sum } 0) { broadcast := { sum := y.1.sum } }
        (fun j => Recording.move (.online (.fastNext (c j) { sum := y.1.sum } (y.1.plus j)))) false c y.1.plus) >>= fun q =>
          pure (q.1, seen { sum := y.1.sum } :: q.2) := by
  rw [Recording.fastSession]
  simp only [drop_bind, drop_gather, drop_ite, drop_pure]
  rfl
theorem short_rule {i S hub} (hJ : Stays g J) (p : PostCommit G β) : ∀ {v x new c named m z}, MoulinHelped.Reached g z → (∃ f k, p.run g = .send f k) →
    Gives (strict G g) (gather (t.among t.signers) v new fun j => forgetCommands (x j)) m z
      (fun y _ z' => (∀ j ∈ (t.among t.signers).parties \ G.corrupt, ∃ b, y.2.1 j = .sent b) → J z') →
    Gives (strict G g) (forgetCommands (Recording.fastSession t i S hub p v x new c named)) m z fun y _ z' => y.1 = none → J z' := by
  induction p with
  | ask y k ih =>
    intro v x new c named m z hz fly door
    rw [Recording.fastSession, drop_bind, drop_oraclesS]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ hz fly door
  | send s k =>
    intro v x new c named m z hz _ door
    rw [dropShort_fly]
    refine Gives.bind (door.both reached_steady hz fun y m₁ z₁ h₁ h => ite_gives (fun _ => Gives.pure nofun) fun h0 => ?_)
    exact Gives.steady hJ ⟨h₁, h fun j hj => ⟨_, all_sent h0 (mem_sdiff.1 hj).1⟩⟩ fun _ _ _ h _ => h.2
  | _ => exact fun _ ⟨_, _, e⟩ => nomatch e
theorem Leaves.short {x P i S hub} (p : PostCommit G β) : ∀ v y new c named, (∀ j ∈ (t.among t.signers).parties \ G.corrupt, Leaves g x P (forgetCommands (y j))) →
    (new = false → ∀ j ∈ (t.among t.signers).parties \ G.corrupt, c j ≠ x) → Leaves g x P (forgetCommands (Recording.fastSession t i S hub p v y new c named)) := by
  induction p with
  | ask y k ih =>
    intro v y new c named h hc m z hz
    rw [Recording.fastSession, drop_bind, drop_oraclesS]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ _ _ _ _ _ h hc m z hz
  | send f k ih =>
    intro v y new c named h hc
    rw [dropShort_fly]
    refine (Leaves.gather h).bind fun r hr => .ite .pure (.ite .pure ?_)
    have ne : ∀ j ∈ (t.among t.signers).parties \ G.corrupt, (if new then fun j => (r.2.2 j).2 else c) j ≠ x := by cases new; exacts [hc rfl, hr]
    exact (ih _ _ _ _ _ _ _ (fun j hj => by rw [drop_moveS]; exact .after (ne j hj).symm) fun _ => ne).bind fun _ _ => .pure
  | _ =>
    intro v y new c named h hc
    rw [Recording.fastSession, drop_bind, drop_gather]
    exacts [(Leaves.gather h).bind fun _ _ => .pure, nofun, nofun]
theorem through_stays (hG : G.Ok) (h : RoundLog G) (κ) : Stays g fun z => ∀ j ∈ t.parties \ G.corrupt, Through t h κ j z.1 := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, fun j hj => (hz.2 j hj).grows (grows_step hG (planned G hG) (glob hG (planned G hG) hz.1).sane hr)⟩
theorem door_passL (hG : G.Ok) (hb : t.Batch) (h0 : t.slots = 0) (hz : MoulinHelped.Reached g z) {h : RoundLog G} (tied : Tied t h c m z.1) {i κ}
    (done : (t.plan.party t i).after h.gots = .done κ) (hI : (⟨t, (h.rounds.map (·.2.broadcast)).reverse⟩ : Transcript G).sid = some I) :
    DoorL t I 2 ⟨t, (h.rounds.map (·.2.broadcast)).reverse⟩ [] (fun z => ∀ j ∈ t.parties \ G.corrupt, Through t h κ j z.1) h.last
      (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c m z := by
  have hρ := planned G hG
  have sane := (glob hG (planned G hG) hz).sane
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG hb.1
  obtain ⟨-, σ, -, -, -, -, hσ, -⟩ := (tied.runs j₀ hj₀).run h0 sane e
  have st := (member_done h0).1 done
  have two : 2 ≤ l.length := by
    by_contra hn
    obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots, e]; omega)
    cases st.symm.trans hσ
  obtain ⟨d, hd⟩ : ∃ d : Transcript G, d = ⟨t, (h.rounds.map (·.2.broadcast)).reverse⟩ := ⟨_, rfl⟩
  have hd' : d = ⟨t, y.2.broadcast :: (h.digest t).past⟩ := by simp [hd, RoundLog.digest, e]
  rw [(digest_gots (t := t) e).2.2.2, ← hd]
  rw [← hd] at hI
  refine (Gives.gather (fun _ z' => MoulinHelped.Reached g z' ∧ TagsStand t h y c (t.plan.sentAt t j₀ (l.length + 1) σ).echo z'.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => ∀ b, x.1 = .sent b → At I d (some (2, [b])) j x.2.2 m z ∧ Through t h κ j z.1)
    (fun j hj m z₁ hI₁ hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI₁ => have gr := free_grows hG hρ hf (glob hG (planned G hG) hI₁.1).sane; ⟨⟨reached_steady.free hf hI₁.1, hI₁.2.grows gr⟩,
      fun j _ y h b e => ⟨(h b e).1.keep gr.passed (spares_free hf) le.2.1 (h b e).1.choose_spec.2.1, (h b e).2.grows gr⟩⟩)
    ⟨hz, tied_ready h0 sane e tied hσ j₀⟩ tied.runs).mono fun y m' z' ⟨le, _, said, hd, hp⟩ =>
      ⟨le, fun all j hj => let ⟨b, e⟩ := all j hj; (hp j hj b (heard_sent hd hj e)).2, fun j hj => ⟨nofun, fun b e _ => (hp j hj b (heard_sent hd hj e)).1⟩⟩
  have s₁ := (glob hG (planned G hG) hI₁.1).sane
  have z₂ := reached_steady _ _ hI₁.1 r hr
  have s₂ := (glob hG (planned G hG) z₂).sane
  have gr := grows_step hG hρ s₁ hr
  have mv := moves_of hG hρ hr
  refine ⟨le_grown .., ⟨z₂, hI₁.2.grows gr⟩, fun b eb => ?_, fun j' hj' n => ⟨fun h => h.frame mv
    (fun r p e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), fun y h b e =>
      ⟨(h b e).1.keep gr.passed (spares_early (x := .reply _ _ _) nofun hr fun _ => True) (List.subset_append_left _ _) trivial, (h b e).2.grows gr⟩⟩⟩
  obtain ⟨-, a, ha, sa, da, -, lg, -⟩ := id hP
  rcases hears_tied h0 s₁ hb e ((tied.formed l.length y (by simp [e])).congr (by simp [e])) (fun hl0 => by simp [hl0] at two) hj hP hσ
    (by rw [(sentAt_echo j₀ _ σ).1]; exact hI₁.2) with h' | ⟨i, hi, h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    cases eb.symm.trans (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm
  rw [(member_done h0).2 st] at h'
  obtain ⟨a', b', κ', I', x⟩ := (strict_reply hr).resolve_left fun n => n.2 κ h'
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans x.get)
  obtain rfl : κ = κ' := PartySteps.done.inj (Sum.inr.inj (Option.some.inj (h'.symm.trans x.hears)))
  obtain ⟨v, -, hb'⟩ := x.form
  have db : b'.transcript = d := by rw [hb', heard, da, hd']; rfl
  obtain rfl : I' = I := Option.some.inj (x.rid.symm.trans (db ▸ hI))
  have get : r.2.1.runs[c j]? = some b' := by rw [x.runs]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
  have mem : I' ∈ r.2.1.committed.map (·.1) := (s₂.passed.2 I').2 ⟨b', List.mem_of_getElem? get, x.rid, by rw [hb']; rfl⟩
  obtain ⟨u, -, er⟩ := enter_eval x.enter
  obtain ⟨a₁, h1, h2, h3, h4, h5⟩ := settle_run (g := g) (r.2.1.entryAt I' b' κ).flow (add_get z₁.2.1 ((r.2.1.entryAt I' b' κ).run z₁.2.1 u))
  have len := (settle_frame (g := g) z₁.2.1.runs.length (r.2.1.entryAt I' b' κ).flow (z₁.2.1.add ((r.2.1.entryAt I' b' κ).run z₁.2.1 u))).2.1
  rw [← er] at h1 h5 len
  have dry : Dry g (r.2.1.entryAt I' b' κ).flow 2 := by
    obtain ⟨-, S, key, K, ht⟩ := hb
    have : (r.2.1.entryAt I' b' κ).transcript.task = .batch S key K := by
      show b'.transcript.afterCommit.task = _
      rw [db, Transcript.after_plain (by rw [hd]; exact h0), hd]; exact ht
    rw [Entry.flow, this]; exact dry_load _ _ _ _ _
  refine ⟨⟨_, List.getElem?_idxOf mem, List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, by simp [len, State.add]⟩), a₁, h1,
    h2.trans (by rw [← sa, hb']; rfl), h3, h4.trans ?_, fun _ e => by cases e; exact h5 b eb 2 (by decide) dry⟩,
    c j, b', get, by rw [← sa, hb']; rfl, db.trans hd, by rw [hb']; rfl, by rw [hb'], by rw [← lg, hb']; rfl⟩
  show b'.transcript.afterCommit = d
  rw [db, Transcript.after_plain (by rw [hd]; exact h0)]

variable {i : Party G} {S : Finset (Party G)}
theorem late_ruleL (hG : G.Ok) (hJ : Stays g J) {Φ : List (RoundSeen G) → St (later G g) → Prop} (hΦ : ∀ l, Stays g (Φ l))
    (snap : ∀ l m z (c : Party G → ℕ), l ≠ [] → MoulinHelped.Reached g z → J z → (∀ j ∈ t.parties \ G.corrupt, At I (dAt d l.dropLast) (some (N, logs l j)) j (c j) m z) → Φ l z)
    (p : PostCommit G β) : ∀ {pre v cmd x new opens c due m z}, MoulinHelped.Reached g z → DoorL t I N (dAt d pre) pre J v (fun j => forgetCommands (x j)) new opens c m z →
    Brief g p (N - pre.length) → (pre ≠ [] → J z ∧ Φ pre z) → ((new = false ∧ opens = false ∧ pre ≠ []) ∨ ∃ f k, p.run g = .send f k) →
    Gives (strict G g) (forgetCommands (Recording.afterCommit t i S p v cmd x new opens c due)) m z fun y m' z' => m.Le m' ∧ ∀ q ∈ y.getRight?, J z' ∧
      ∃ full, Path g t i p q.2.2 q.1 full ∧ (full = true → ∀ j ∈ t.parties \ G.corrupt,
        At I (dAt d (pre ++ q.2.2.dropLast)) (some (N, logs (pre ++ q.2.2) j)) j (q.2.1 j) m' z') ∧
      (full = false → Φ (pre ++ q.2.2.dropLast) z' ∧ ∀ j ∈ t.parties \ G.corrupt, At I (dAt d (pre ++ q.2.2.dropLast)) none j (q.2.1 j) m' z') := by
  have ends (p : PostCommit G β) (b : Option β) (hp : p = .fail ∧ b = none ∨ ∃ b', p = .done b' ∧ b = some b') {pre v cmd x c due m z}
      (hz : MoulinHelped.Reached g z) (door : DoorL t I N (dAt d pre) pre J v (fun j => forgetCommands (x j)) false false c m z) (h : J z ∧ Φ pre z) :
      Gives (strict G g) (forgetCommands (Recording.afterCommit t i S p v cmd x false false c due)) m z fun y m' z' => m.Le m' ∧ ∀ q ∈ y.getRight?, J z' ∧
        q.1 = b ∧ q.2.2.length = 1 ∧ Φ (pre ++ q.2.2.dropLast) z' ∧ ∀ j ∈ t.parties \ G.corrupt, At I (dAt d (pre ++ q.2.2.dropLast)) none j (q.2.1 j) m' z' := by
    rw [dropLate_end t i S p b hp]
    refine Gives.bind ((door.both hJ ⟨hz, h.1⟩ fun _ _ _ h h' => And.intro h h').both (hΦ pre) ⟨hz, h.2⟩ fun y m' z' h₁ ⟨h₂, le, _, h₃⟩ =>
      Gives.pure ⟨le, fun q hq => ?_⟩)
    split_ifs at hq <;> cases hq
    all_goals
      simp only [List.dropLast_singleton, List.append_nil]
      exact ⟨h₂.2, trivial, rfl, h₁.2, fun j hj => (h₃ j hj).1 rfl⟩
  induction p with
  | done b =>
    rintro pre v cmd x new opens c due m z hz door - h (⟨rfl, rfl, ne⟩ | ⟨f, k, e⟩)
    · exact (ends _ _ (.inr ⟨b, rfl, rfl⟩) hz door (h ne)).mono fun y m' z' h => ⟨h.1, fun q hq =>
        let ⟨h1, h2, h3, h4⟩ := h.2 q hq; ⟨h1, false, ⟨h2, h3, rfl⟩, nofun, fun _ => h4⟩⟩
    · cases e
  | fail =>
    rintro pre v cmd x new opens c due m z hz door - h (⟨rfl, rfl, ne⟩ | ⟨f, k, e⟩)
    · exact (ends _ _ (.inl ⟨rfl, rfl⟩) hz door (h ne)).mono fun y m' z' h => ⟨h.1, fun q hq =>
        let ⟨h1, h2, h3, h4⟩ := h.2 q hq; ⟨h1, false, ⟨h2, h3, rfl⟩, nofun, fun _ => h4⟩⟩
    · cases e
  | ask y k ih =>
    intro pre v cmd x new opens c due m z hz door br h first
    rw [Recording.afterCommit, drop_bind, drop_oraclesS]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ hz door br h first
  | send s k ih =>
    intro pre v cmd x new opens c due m z hz door br _ _
    rw [dropLate_fly]
    refine Gives.bind (door.both reached_steady hz fun y m₁ z₁ h₁ ⟨le, hj, h⟩ => ?_)
    refine ite_gives (fun _ => Gives.pure ⟨le, nofun⟩) fun h0 => ite_gives (fun _ => Gives.pure ⟨le, nofun⟩) fun _ => ?_
    have sent {j} (hj : j ∈ t.parties \ G.corrupt) := all_sent h0 (mem_sdiff.1 hj).1
    have j₁ := hj fun j hj => ⟨_, sent hj⟩
    have at' (j) (hj : j ∈ t.parties \ G.corrupt) : At I (dAt d pre) (some (N, bodies y.2.1 j :: logs pre j)) j
        ((if new then fun j => (y.2.2 j).2 else c) j) m₁ z₁ := by
      have := (h j hj).2 _ (sent hj) br.1
      cases new <;> exact this
    rcases e : tested t s (bodies y.2.1) with _ | f
    · exact Gives.pure ⟨le, nofun⟩
    refine ite_gives (fun e0 => Gives.pure ⟨le, fun q hq => ?_⟩) fun e0 => ?_
    · cases hq
      exact ⟨j₁, true, ⟨f, e, by rw [if_pos e0]; exact ⟨rfl, rfl, rfl, rfl⟩⟩, fun _ j hj => by simpa [logs] using at' j hj, nofun⟩
    set v' := formReply t s.spread y.1 (bodies y.2.1) {}
    set sn : RoundSeen G := ⟨bodies y.2.1, v', if s.lists then some f else none⟩
    have at₁ (j) (hj : j ∈ t.parties \ G.corrupt) : At I (dAt d pre) (some (N, logs (pre ++ [sn]) j)) j
        ((if new then fun j => (y.2.2 j).2 else c) j) m₁ z₁ := by simpa [logs, sn] using at' j hj
    have dr := door_nextL hG hJ h₁ j₁ (l := pre ++ [sn]) (by simp) v' v' at₁
    rw [show (⟨(dAt d pre).task, v'.broadcast :: (dAt d pre).past⟩ : Transcript G) = dAt d (pre ++ [sn]) by simp [dAt, sn]] at dr
    refine Gives.bind ((ih _ _ (pre := pre ++ [sn]) h₁ (by simpa only [drop_next'] using dr)
      (by simpa only [tsub_tsub, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] using br.2 _ _)
      (fun _ => ⟨j₁, snap _ m₁ z₁ _ (by simp) h₁ j₁ (by simpa using at₁)⟩) (.inl ⟨rfl, rfl, by simp⟩)).mono fun r m₂ z₂ h₂ =>
        Gives.pure ⟨le.trans h₂.1, fun q hq => ?_⟩)
    rcases r with r | r
    · cases hq
    cases hq
    obtain ⟨h3, full, pa, h4⟩ := h₂.2 r rfl
    have ne : r.2.2 ≠ [] := by
      generalize k v'.broadcast (hubEntries s v' i) = p at pa
      induction p with
      | ask x k ih => exact ih _ pa
      | send => intro e; rw [e] at pa; exact pa
      | done => exact List.ne_nil_of_length_eq_add_one pa.2.1
      | fail => exact List.ne_nil_of_length_eq_add_one pa.2.1
    refine ⟨h3, full, ⟨f, e, by rw [if_neg e0]; exact ⟨⟨y.1, rfl⟩, rfl, pa⟩⟩, ?_⟩
    simpa only [List.dropLast_cons_of_ne_nil ne, List.append_assoc, List.singleton_append] using h4
theorem gives_any {p : Coordinator G α} : Gives (strict G g) p m z fun _ _ _ => True := Wp.trivial
theorem early_bad (hG : G.Ok) (ok : ¬ t.Ok) (ne : (t.parties \ G.corrupt).Nonempty) (key i) :
    Gives (strict G g) (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z fun y _ _ => y.getRight? = none := by
  obtain ⟨j, hj⟩ := ne
  obtain ⟨k, e⟩ : ∃ k, t.plan.party t i = .send {} k := ⟨_, rfl⟩
  rw [e, early_fly_eq]
  refine Gives.bind ((Gives.gather (fun _ _ => True) (fun _ _ _ => True) (fun _ y _ _ => y.1 = .quiet)
    (fun j hj m z _ _ => Gives.visit_late (Gives.move fun r hr => ⟨le_grown .., trivial, ?_, fun _ _ _ => ⟨id, fun _ => id⟩⟩))
    (fun _ _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => id⟩) trivial fun _ _ => trivial).mono fun y m' z' ⟨_, _, said, hd, h⟩ => ?_)
  swap
  · exact (start_cases (moves_of hG (planned G hG) hr)).elim (fun h => absurd h.1.1 ok) fun h => (Prod.mk.inj h).1
  · have q : y.2.1 j = .quiet := by rw [hd.1 j, if_neg (mem_sdiff.1 hj).2, show said j = _ from h j hj, ite_self]
    dsimp only
    rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨mem_list.2 (mem_sdiff.1 hj).1, by rw [q]⟩)))))]
    exact Gives.pure rfl

theorem numbered_stays (hG : G.Ok) (I : SessionId G) (no) : Stays g fun z => Numbered I no z.1 := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, hz.2.grows (grows_step hG (planned G hG) (glob hG (planned G hG) hz.1).sane hr).passed⟩
theorem Stays.gives {P : St (later G g) → Prop} (h : Stays g P) (hz : MoulinHelped.Reached g z) (hp : P z) {p : Coordinator G α} :
    Gives (strict G g) p m z fun _ _ z' => P z' := Gives.steady h ⟨hz, hp⟩ fun _ _ _ h => h.2
theorem At.carry (hG : G.Ok) (hz : MoulinHelped.Reached g z) {I d l j c} (h : At I d l j c m z) {p : Coordinator G α} {R}
    (lv : ∀ no, Leaves g c (IsRun g j no d l) p R) : Gives (strict G g) p m z fun _ m' z' => At I d l j c m' z' :=
  let ⟨no, h1, h2⟩ := h
  (((numbered_stays hG I no).gives hz h1).and (lv no m z h2)).mono fun _ _ _ h => ⟨no, h.1, h.2.2.1⟩
def openedAt (w : SessionRecord G) : Transcript G :=
  dOn w.batch.task w.batch.rounds ({ request := (w.attempts, w.msg), fast := w.fast } :: w.batch.late)
theorem dropSessions_succ (br i S c n p signed) : forgetCommands (Recording.sessions t br i S c (n + 1) p signed) = askCorrupt {} >>= fun a =>
    (a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none).elim (pure ((none, signed), [])) fun y =>
      (if a.fast then (fun r => r.1.elim (.inr (none, c, r.2)) .inl) <$> forgetCommands (Recording.fastSession t i S br.hub (fastSigning t i p y.1 y.2) {}
          (fun j => Recording.move (.online (.fastSign (c j) y.1 y.2 (a.plus j)))) true c a.plus)
        else forgetCommands (Recording.afterCommit t i S (signing t i p y.1 y.2) {} (some (.sign y.1 y.2))
          (fun j => Recording.move (.online (.sign (c j) y.1 y.2))) true true c none)) >>= fun r =>
        r.elim (fun f => pure ((some f, signed), [])) fun r => askCorrupt {} >>= fun s =>
          forgetCommands (Recording.sessions t br i S c n { p with image := fun τ => if τ ∈ y.1 then none else p.image τ } (signed ∨ s.signed)) >>= fun q =>
            pure (q.1, ⟨br, c, y.1, y.2, p, r.2.2, a.fast⟩ :: q.2) := by
  rw [Recording.sessions, drop_bind, drop_hearS]
  congr 1; funext a
  rcases a.request.filter _ with _ | ⟨ts, msg⟩
  · rfl
  simp only [drop_bind, drop_ite, drop_map, Option.elim]
  congr 1; funext r
  rcases r with f | r
  · rfl
  · simp only [drop_bind, drop_hearS, drop_pure, Sum.elim_inr]
theorem waves_task (br i S c) (n : ℕ) : ∀ p signed m (z : St (later G g)),
    Gives (strict G g) (forgetCommands (Recording.sessions t br i S c n p signed)) m z fun y _ _ => ∀ w ∈ y.2, w.batch = br := by
  induction n with
  | zero => exact fun _ _ _ _ => Gives.pure nofun
  | succ n ih =>
    intro p signed m z
    rw [dropSessions_succ]
    refine Gives.bind (gives_any.mono fun a _ _ _ => ?_)
    rcases a.request.filter _ with _ | y
    · exact Gives.pure nofun
    refine Gives.bind (gives_any.mono fun r _ _ _ => ?_)
    rcases r with f | r
    · exact Gives.pure nofun
    exact Gives.bind (gives_any.mono fun _ _ _ _ => Gives.bind ((ih _ _ _ _).mono fun q _ _ h => Gives.pure fun w hw =>
      (List.mem_cons.1 hw).elim (fun e => e ▸ rfl) (h w)))

theorem opened_stays (d : Transcript G) : Stays g fun z => z.2.1.Signed d := fun x z hz r hr => ⟨reached_steady x z hz.1 r hr, fun j hj =>
  (hz.2 j hj).imp (fun ⟨τ, h, h'⟩ => ⟨τ, tags_step hr h, h'⟩) fun h => List.map_subset _ (marks_step hr) h⟩
def Signs (w : SessionRecord G) (z : St (later G g)) : Prop := (∃ S K, w.batch.task = .batch S w.ready.key K) ∧ w.batch.task.Ok ∧
  (dOn w.batch.task w.batch.rounds []).sid.isSome ∧ z.2.1.Signed (openedAt w)
theorem Signs.carry (hz : MoulinHelped.Reached g z) {w : SessionRecord G} (h : Signs w z) {p : Coordinator G α} : Gives (strict G g) p m z fun _ _ z' => Signs w z' :=
  ((opened_stays _).gives hz h.2.2.2).mono fun _ _ _ e => ⟨h.1, h.2.1, h.2.2.1, e⟩
theorem waves_rule (hG : G.Ok) {br : BatchRecord G} {key : KeyInfo} {I} (task : ∃ S K, br.task = .batch S key K) (ok : br.task.Ok)
    (rid : (dOn br.task br.rounds []).sid = some I) (i S) {c : Party G → ℕ} (n : ℕ) :
    ∀ {p : ReadyBatch} {signed m} {z : St (later G g)}, MoulinHelped.Reached g z → p.key = key →
    (∀ j ∈ br.task.parties \ G.corrupt, At I (dOn br.task br.rounds br.late) none j (c j) m z) →
    Gives (strict G g) (forgetCommands (Recording.sessions br.task br i S c n p signed)) m z fun y _ z' => ∀ w ∈ y.2, Signs w z' := by
  induction n with
  | zero => exact fun _ _ _ => Gives.pure nofun
  | succ n ih =>
    intro p signed m z hz po rest
    rw [dropSessions_succ]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steady.free hf hz
    have rest₁ (j) (hj : j ∈ br.task.parties \ G.corrupt) : At I (dOn br.task br.rounds br.late) none j (c j) m z₁ :=
      (rest j hj).keep (free_passed hG hz hf) (spares_free hf) (List.Subset.refl _) (rest j hj).choose_spec.2.1
    rcases a.request.filter _ with _ | ⟨ts, msg⟩
    · exact Gives.pure nofun
    have next {m₂ z₂} {w : SessionRecord G} (hz₂ : MoulinHelped.Reached g z₂) (k₂ : Signs w z₂)
        (rest₂ : ∀ j ∈ br.task.parties \ G.corrupt, At I (dOn br.task br.rounds br.late) none j (c j) m₂ z₂) : Gives (strict G g) (askCorrupt {} >>= fun s =>
          forgetCommands (Recording.sessions br.task br i S c n { p with image := fun τ => if τ ∈ ts then none else p.image τ } (signed ∨ s.signed)) >>= fun q =>
            pure (q.1, w :: q.2)) m₂ z₂ fun y _ z' => ∀ w ∈ y.2, Signs w z' := by
      refine Gives.bind (Gives.hear fun s z₃ hf => Gives.bind ?_)
      have hz₃ := reached_steady.free hf hz₂
      have k₃ : Signs w z₃ := ⟨k₂.1, k₂.2.1, k₂.2.2.1, ((opened_stays _).free hf ⟨hz₂, k₂.2.2.2⟩).2⟩
      refine ((ih (p := { p with image := fun τ => if τ ∈ ts then none else p.image τ }) hz₃ po fun j hj => (rest₂ j hj).keep
        (free_passed hG hz₂ hf) (spares_free hf) (List.Subset.refl _) (rest₂ j hj).choose_spec.2.1).and (k₃.carry hz₃)).mono fun q _ _ h => ?_
      exact Gives.pure fun w hw => (List.mem_cons.1 hw).elim (fun e => e ▸ h.2) (h.1 w)
    dsimp only [Option.elim]
    rcases fa : a.fast
    swap
    · simp only [if_true]
      obtain ⟨f, k, e, -⟩ := short_first (g := g) br.task i p ts msg
      refine Gives.bind (Gives.map (((short_rule (marked_stays (dOn br.task br.rounds ({ request := (ts, msg), fast := true } :: br.late))) _ hz₁ ⟨f, k, e⟩
        (by simp only [drop_brief']; exact door_short (d := dOn br.task br.rounds br.late) hG hz₁ rfl ts msg a.plus rest₁)).and
        (gives_all fun j => gives_all fun hj => (rest₁ j hj).carry hG hz₁ (R := fun _ => True) fun no =>
          Leaves.short _ _ _ true _ _ (fun j' _ m z h => ?_) nofun)).both reached_steady hz₁ fun r m₂ z₂ hz₂ ⟨h, rest₂⟩ => ?_))
      · rw [drop_moveS]
        by_cases e : c j' = c j
        · rw [e]; exact Gives.move fun r hr => by obtain ⟨u, hu, rfl⟩ := late_mem hr; exact ⟨.refl _, brief_run h u hu, trivial⟩
        · exact Leaves.after (y := .fastSign ..) (Ne.symm e) m z h
      obtain ⟨_ | f, l⟩ := r
      swap; · exact Gives.pure nofun
      exact next hz₂ ⟨po ▸ task, ok, Option.isSome_iff_exists.2 ⟨_, rid⟩, fun j hj => .inr (h rfl j hj)⟩ rest₂
    simp only [Bool.false_eq_true, if_false]
    have kept : Gives (strict G g) (forgetCommands (Recording.afterCommit br.task i S (signing br.task i p ts msg) {} (some (.sign ts msg))
        (fun j => Recording.move (.online (.sign (c j) ts msg))) true true c none)) m z₁ fun _ m' z' =>
        ∀ j ∈ br.task.parties \ G.corrupt, At I (dOn br.task br.rounds br.late) none j (c j) m' z' :=
      gives_all fun j => gives_all fun hj => (rest₁ j hj).carry hG hz₁ (R := fun _ => True) fun no m z h =>
        gives_of_map (Q := fun _ m' z' => m.Le m' ∧ Sits (c j) _ m' z'.2.1 ∧ True) (by
          rw [drop_late _ _ _ _ _ _ _ _ _ _ _ _ fun j => drop_wave' _ _ _]
          refine (Leaves.late i S _ _ _ true _ _ _ (fun j' _ m z h => ?_) nofun (.inr (signing_flies ..)) m z h).mono fun _ _ _ h => ⟨h.1, h.2.1, trivial⟩
          by_cases e : c j' = c j
          · rw [e]; exact Gives.after ⟨.refl _, (wave_run h).1, trivial⟩
          · exact Leaves.wave e m z h)
    refine Gives.bind (((late_ruleL (N := ⊤) (I := I) (d := dOn br.task br.rounds ({ request := (ts, msg) } :: br.late)) (pre := []) (Φ := fun _ _ => True) hG
      (signed_stays (dOn br.task br.rounds ({ request := (ts, msg) } :: br.late)))
      (fun _ x z h r hr => ⟨reached_steady x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial) _ hz₁
      (by simp only [drop_wave']; exact door_waveL (d := dOn br.task br.rounds br.late) (t := br.task) hG hz₁ rfl ts msg rest₁) (brief_top _) (absurd rfl) (.inr (signing_flies ..))).and kept).both
      reached_steady hz₁ fun r m₂ z₂ hz₂ ⟨⟨_, h⟩, rest₂⟩ => ?_)
    rcases r with f | r
    · exact Gives.pure nofun
    exact next hz₂ ⟨po ▸ task, ok, Option.isSome_iff_exists.2 ⟨_, rid⟩, fun j hj => .inl ((h r rfl).1 j (sdiff_subset_sdiff (signers_old _) subset_rfl hj))⟩ rest₂
def AllKept (l : List (SessionRecord G)) (_ : CoordRuns G) (z : St (later G g)) : Prop :=
  ∀ w ∈ l, w.batch.task.slots = 0 → Disjoint w.batch.task.rounders G.corrupt → Signs w z
theorem batch_ruleL (hG : G.Ok) (hz : MoulinHelped.Reached g z) {S : List (Party G)} {i} (hi : i ∈ S) (key K n) :
    Gives (strict G g) (forgetCommands (Recording.batch S i key K n)) m z fun y m' z' => AllKept y.2 m' z' := by
  obtain ⟨t, ht⟩ : ∃ t : Task G, t = .batch S.toFinset key K := ⟨_, rfl⟩
  rw [Recording.batch, ← ht, drop_bind, drop_early]
  by_cases good : t.slots = 0 ∧ Disjoint t.rounders G.corrupt
  swap
  · refine Gives.bind (gives_any.mono fun y _ _ _ => ?_)
    rcases y with y | ⟨κ, h, c⟩
    · exact Gives.pure nofun
    dsimp only
    rw [drop_bind]
    refine Gives.bind (gives_any.mono fun y _ _ _ => ?_)
    rcases y with y | ⟨_ | p, c, l⟩
    · exact Gives.pure nofun
    · exact Gives.pure nofun
    · exact (waves_task _ _ _ _ _ _ _ _ _).mono fun _ _ _ h w hw h1 h2 => absurd (by rw [h w hw] at h1 h2; exact ⟨h1, h2⟩) good
  obtain ⟨h0, hon⟩ := good
  have io : i ∈ t.parties := by rw [ht]; exact List.mem_toFinset.2 hi
  have ne : (t.parties \ G.corrupt).Nonempty := by
    obtain ⟨j, l, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((mem_sort (· ≤ ·)).2 io))
    exact ⟨j, mem_sdiff.2 ⟨(mem_sort (· ≤ ·)).1 (e ▸ List.mem_cons_self), disjoint_left.1 hon (by simp [Task.rounders, show t.holders = t.parties by rw [ht] at h0 ⊢; rcases K with ⟨_, _ | _, _⟩; exacts [rfl, nomatch h0], e])⟩⟩
  by_cases ok : t.Ok
  swap
  · refine Gives.bind ((early_bad hG ok ne key i).mono fun y _ _ h => ?_)
    rcases y with y | y
    · exact Gives.pure nofun
    · cases h
  have hb : t.Batch := ⟨ok, _, _, _, ht⟩
  have ha : t.afterCommit = t := Task.after_plain h0
  refine Gives.bind ((earlyAll G _ (strict G g) t m z hG (planned G hG) hb (glob hG (planned G hG) hz).sane key i (absurd h0)).both
    reached_steady hz fun y m₁ z₁ hz₁ ⟨_, h⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact Gives.pure nofun
  obtain ⟨I, hI⟩ : ∃ I, (dOn t h' []).sid = some I := by
    obtain ⟨y, l, e⟩ := List.exists_cons_of_ne_nil h.1.some
    simp [dOn, Transcript.sid, e]
  dsimp only
  rw [drop_bind, ha, if_pos h0]
  refine Gives.bind ((late_ruleL (N := 2) (t := t) (I := I) (d := dOn t h' []) (pre := []) (Φ := fun _ _ => True) hG (through_stays (t := t) hG h' κ)
    (fun _ x z h r hr => ⟨reached_steady x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial) _ hz₁
    (by simp only [drop_reply']; exact door_passL hG hb h0 hz₁ h.1 h.2 hI) (brief_load _ _ _ _ _) (absurd rfl) (.inr (loading_flies ..))).both reached_steady hz₁
    fun y m₂ z₂ hz₂ ⟨_, h₂⟩ => ?_)
  rcases y with y | ⟨_ | p, c', l⟩
  · exact Gives.pure nofun
  · exact Gives.pure nofun
  obtain ⟨-, full, pt, -, h₃⟩ := h₂ _ rfl
  obtain ⟨-, rfl, p1, -⟩ := path_load io pt
  exact (waves_rule (br := ⟨t, h', l, κ.revealed⟩) hG ⟨_, _, ht⟩ ok hI _ _ n hz₂ p1
    fun j hj => by simpa [dAt, dOn, BatchRecord.late] using (h₃ rfl).2 j hj).mono fun _ _ _ h w hw _ _ => h w hw
theorem lifeT_ruleL (hG : G.Ok) (key : KeyInfo) (K n : ℕ) : ∀ {p : Selector G} {m} {z : St (later G g)}, MoulinHelped.Reached g z →
    Gives (strict G g) (forgetCommands (firstBatches key K n p)) m z fun y m' z' => AllKept y.2 m' z' := by
  induction n with
  | zero => exact fun _ => Gives.pure nofun
  | succ n ih =>
    intro p m z hz
    rw [firstBatches, drop_bind, drop_hearS]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steady.free hf hz
    rcases e : p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact Gives.pure nofun
    · exact Gives.pure nofun
    have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨hA, -⟩ := Bound.pick_prefix e2
    obtain ⟨hWS, -⟩ := Bound.widen_between (ρ := key.committee) (p.pick key.committee a.search).1 hA
    rw [e] at hWS
    simp only [drop_bind, drop_pure]
    refine Gives.bind ((batch_ruleL hG hz₁ (hWS.subset List.mem_cons_self) key _ _).both reached_steady hz₁ fun y m₂ z₂ hz₂ h₂ => Gives.bind ?_)
    refine ((ih hz₂).and (gives_all fun w => gives_all fun hw => gives_all fun h1 => gives_all fun h2 =>
      (h₂ w hw h1 h2).carry hz₂)).mono fun r _ _ h =>
        Gives.pure fun w hw => (List.mem_append.1 hw).elim (h.2 w) (h.1 w)
theorem beside_kept (hG : G.Ok) (B : MoulinHelped.Cheaters G) (n : ℕ) : ∀ r ∈ (lawWith (step Task.plan (strict G g)) (B.lift.withFirstBatches n ())
    (World.empty, GameState.init.2, false)).support, MoulinHelped.Reached g r.2 ∧ ∃ m, AllKept r.1.2 m r.2 := by
  intro r hr
  rw [besideT_drop] at hr
  erw [lawWith_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have start : MoulinHelped.Reached g ((World.empty, GameState.init.2, false) : St (later G g)) := .refl
  have rule : Gives (strict G g) (forgetCommands (do
      let a ← Recording.askCorrupt {} none; pure (a.key, ← firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a)))) {}
      (World.empty, GameState.init.2, false) fun y m' z' => MoulinHelped.Reached g z' ∧ AllKept y.2.2 m' z' := by
    simp only [drop_bind, drop_hearS, drop_pure]
    refine Gives.bind (Gives.hear fun a z hf => Gives.bind ?_)
    have hz := reached_steady.free hf start
    exact (lifeT_ruleL hG _ _ n hz).both reached_steady hz fun _ _ _ h h' => Gives.pure ⟨h, h'⟩
  exact (Wp.sound B rule B.first y hy).imp_right fun h => ⟨_, h⟩

theorem mapM_support {ι γ : Type} (f : ι → X γ) : ∀ (l : List ι), ∀ r ∈ (fixed g (l.mapM f)).support, ∀ y ∈ r, ∃ x ∈ l, y ∈ (fixed g (f x)).support
  | [], r, hr => by cases (PMF.mem_support_pure_iff ..).1 hr; nofun
  | x :: l, r, hr => by
    rw [List.mapM_cons, fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    rw [fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, hv, hr⟩ := hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact fun y hy => (List.mem_cons.1 hy).elim (fun e => ⟨x, List.mem_cons_self, e ▸ hu⟩) fun h =>
      let ⟨x', h1, h2⟩ := mapM_support f l v hv y h; ⟨x', List.mem_cons_of_mem _ h1, h2⟩
theorem outcome_wave {w : SessionRecord G} {l} (hl : l ∈ (fixed g w.outcomes).support) {o} (ho : o ∈ l) : ∃ τ, o.phase = w.phase τ := by
  simp only [SessionRecord.outcomes, fixed_bind, PMF.mem_support_bind_iff] at hl
  obtain ⟨A, -, mu, -, pk, -, outs, h, hl⟩ := hl
  cases (PMF.mem_support_pure_iff ..).1 hl
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 ho
  obtain ⟨τ, -, h⟩ := mapM_support _ _ _ h y hy
  split at h
  · rw [fixed_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨ok, -, h⟩ := h
    cases ((PMF.mem_support_pure_iff ..).1 h).symm.trans e
    exact ⟨τ, rfl⟩
  · cases ((PMF.mem_support_pure_iff ..).1 h).symm.trans e
theorem outs_from (ws : List (SessionRecord G)) : ∀ r ∈ (lawWith (step Task.plan (strict G g))
    (ws.mapM fun w => w.outcomes.via fun x => call (Move.online (.ora x))) z).support,
    r.2 = z ∧ ∀ l ∈ r.1, ∃ w ∈ ws, l ∈ (fixed g w.outcomes).support := by
  induction ws with
  | nil => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, nofun⟩
  | cons w ws ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    erw [lawWith_bind] at hr
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e, hu⟩ := via_support _ u hu
    rw [e] at hr
    erw [lawWith_bind] at hr
    obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨(ih v hv).1, fun l hl => (List.mem_cons.1 hl).elim (fun e => ⟨w, List.mem_cons_self, e ▸ hu⟩) fun h =>
      let ⟨w', h1, h2⟩ := (ih v hv).2 l h; ⟨w', List.mem_cons_of_mem _ h1, h2⟩⟩
theorem lift_path (p : Prog (Move G) Move.Reply α) : ∀ (z : St (later G g)),
    ∀ r ∈ (fixed g (p.serve (host (mode realHooks fun _ _ _ => pure 0)) (Correct.drop z))).support,
      ∃ r' ∈ (lawWith (step Task.plan (strict G g)) p z).support, r = (r'.1, Correct.drop r'.2) := by
  induction p with
  | ret a => intro z r hr; exact ⟨(a, z), (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_pure_iff ..).1 hr⟩
  | draw p k ih =>
    intro z r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r', h, e⟩ := ih b z r hr
    exact ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨b, hb, h⟩, e⟩
  | ask x k ih =>
    intro z r hr
    rw [Prog.serve] at hr
    erw [fixed_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [← Correct.strict_drop] at hy
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    obtain ⟨r', h, e⟩ := ih _ u.2 r hr
    exact ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨u, hu, h⟩, e⟩
end MoulinHelped.Live.Real
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
/-- On each path of the network that is Done, each outcome names a session that all honest signers opened, of a batch on
its key, and comes from one of the coordinator's records. -/
def SignedOut : Prop := ∀ (G : Setup) (D : Driver G) ρ m n n' (g : Oracles), G.Ok →
  ∀ r ∈ (fixed g ((network D n ()).serve (host (mode realHooks fun _ _ _ => pure 0)) GameState.init)).support, Done ρ m n' r.1 → ∀ o ∈ r.1.2.2,
    r.2.2.Signed o.phase.d ∧ (∃ S K, o.phase.d.task = .batch S o.phase.key K) ∧ o.phase.d.task.Ok ∧ o.phase.attempts ≠ [] ∧ o.phase.d.sid.isSome ∧
      o.phase.key = r.1.1.1 ∧ o.phase.msg = m ∧ ∃ w ∈ r.1.2.1, ∃ l ∈ (fixed g w.outcomes).support, o ∈ l
/-- On each path of the network that is Done, each outcome comes from a session on the message that all honest signers
opened. -/
theorem signed_outcomes : SignedOut := by
  intro G D ρ msg n n' g hG r hr ⟨_, _, each⟩ o ho
  obtain ⟨r₀, hr₀, er⟩ := Real.lift_path _ (World.empty, GameState.init.2, false) r hr
  clear hr
  subst er
  have hr := hr₀
  clear hr₀
  rw [network, Cheaters.withRecords] at hr
  erw [lawWith_bind] at hr
  obtain ⟨⟨⟨tale, ws⟩, z₁⟩, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨-, m, kept⟩ := Real.beside_kept hG _ _ _ hy
  erw [lawWith_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e, outs⟩ := Real.outs_from ws u hu
  obtain rfl : r₀ = ((tale, ws, u.1.flatten), u.2) := (PMF.mem_support_pure_iff ..).1 hr
  obtain ⟨l, hl, ho⟩ := List.mem_flatten.1 ho
  obtain ⟨w, hw, hl⟩ := outs l hl
  obtain ⟨τ, ew⟩ := Real.outcome_wave hl ho
  obtain ⟨e1, e2, k0, hon, -, τ', hτ, -⟩ := each w hw
  obtain ⟨task, ok, rid, sg⟩ := kept w hw k0 hon
  have vd : (w.phase τ).d = Real.openedAt w ∧ (w.phase τ).key = w.ready.key := by
    have e : w.batch.transcript.afterCommit = dOn w.batch.task w.batch.rounds [] := Transcript.after_plain k0
    unfold SessionRecord.phase Real.openedAt
    rcases w.fast <;> simp only [SessionRecord.short, Correct.FastPhase.phase, BatchRecord.ready, e, Bool.false_eq_true, if_false, if_true] <;> exact ⟨rfl, trivial⟩
  rw [ew]
  simp only [Correct.Phase.attempts, Correct.Phase.msg, vd.1, vd.2]
  refine ⟨e ▸ sg, task, ok, List.ne_nil_of_mem hτ, ?_, e2, e1, w, hw, l, hl, ho⟩
  exact Transcript.rid_isSome.2 (List.cons_ne_nil _ _)
end MoulinHelped.Live
