import MoulinMajority.Live.Proof.Completes.Top
import MoulinMajority.Live.Proof.Link.Lifetime
/-! # Liveness of majority Moulin: each outcome comes from a session that the honest signers ran -/
open Common.Hop MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.Live.Real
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
theorem after {y : OnlineMove G} (hy : ¬ y.Names x) : Leaves g x P (move (.online y)) := fun _ _ h =>
  Gives.after ⟨.refl _, h.keep (spares_answer y _) (List.Subset.refl _) hy, trivial⟩
theorem next {c r} {p : Private G} (h : c ≠ x) : Leaves g x P (move (.online (.next c r p)) : Coordinator G (Response G)) := after h.symm
theorem wave {c ts msg} (h : c ≠ x) : Leaves g x P (move (.online (.sign c ts msg)) : Coordinator G (Response G)) := after h.symm
variable {t : Task G}
theorem gather {v opens} {y : Party G → Coordinator G (Response G)} (h : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j)) :
    Leaves g x P (MoulinMajority.gather t v opens y) fun r => ∀ j ∈ t.parties \ G.corrupt, (r.2.2 j).2 ≠ x := fun m z h₀ =>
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
    · rw [late_done]; exact (gather h).bind fun _ _ => pure (by split_ifs; exacts [nofun, fun q hq => by cases hq; exact hc e])
    · cases e
  | fail =>
    rintro v y new opens c due h hc (e | ⟨_, _, e⟩)
    · rw [late_fail]; exact (gather h).bind fun _ _ => pure (by split_ifs; exacts [nofun, fun q hq => by cases hq; exact hc e])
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

def At (I : SessionId G) (d : Transcript G) (l : Option (List (Message G))) (j : Party G) (c : ℕ) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  ∃ no, Numbered I no z.1 ∧ Sits c (IsRun j no d l) m z.2.1
theorem At.keep {I d l j c K} (h : At I d l j c m z) (e : z.1.committed <+: z'.1.committed) (sp : z.2.1.Spares K z'.2.1) (le : m.online ⊆ m'.online)
    (k : K c) : At I d l j c m' z' := let ⟨no, h1, h2⟩ := h; ⟨no, h1.grows e, h2.keep sp le k⟩
theorem At.ne {I I' d d' l l' j j' c c'} (h : At I d l j c m z) (h' : At I' d' l' j' c' m z) (ne : j ≠ j') : c ≠ c' := by
  rintro rfl
  obtain ⟨_, -, -, a, ha, e, -⟩ := h
  obtain ⟨_, -, -, a', ha', e', -⟩ := h'
  cases ha.symm.trans ha'; exact ne (e.symm.trans e')
variable (g) in
def Stays (P : St (later G g) → Prop) : Prop := Steady (strict G g) fun z => MoulinMajority.Reached g z ∧ P z
theorem free_passed (hG : G.Ok) (h : MoulinMajority.Reached g z) (hf : Free (strict G g) m z z') : z.1.committed <+: z'.1.committed :=
  (free_grows hG (planned G hG) hf (glob hG (planned G hG) h).sane).passed
variable (t : Task G) (I : SessionId G)
def DoorL (d : Transcript G) (l : List (RoundSeen G)) (J : St (later G g) → Prop) (v : View G) (x : Party G → Coordinator G (Response G)) (new opens : Bool)
    (c : Party G → ℕ) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  Gives (strict G g) (gather t v opens x) m z fun y m' z' => m.Le m' ∧ ((∀ j ∈ t.parties \ G.corrupt, ∃ b, y.2.1 j = .sent b) → J z') ∧
    ∀ j ∈ t.parties \ G.corrupt, (new = false → At I d none j (c j) m' z') ∧
      ∀ b, y.2.1 j = .sent b → At I d (some (b :: logs l j)) j (if new then (y.2.2 j).2 else c j) m' z'
variable {t I} {d : Transcript G} {J : St (later G g) → Prop} {c : Party G → ℕ}
theorem door_nextL (hG : G.Ok) (hJ : Stays g J) (hz : MoulinMajority.Reached g z) (j₀ : J z) {l : List (RoundSeen G)} (ne : l ≠ []) (v v' : View G)
    (h : ∀ j ∈ t.parties \ G.corrupt, At I d (some (logs l j)) j (c j) m z) :
    DoorL t I ⟨d.task, v'.broadcast :: d.past⟩ l J v (fun j => move (.online (.next (c j) v'.broadcast (v'.priv j)))) false false c m z := by
  refine (Gives.gather (μ := strict G g) (fun _ z => MoulinMajority.Reached g z ∧ J z) (fun j m z => At I d (some (logs l j)) j (c j) m z)
    (fun j y m z => At I ⟨d.task, v'.broadcast :: d.past⟩ none j (c j) m z ∧ ∀ b, y.1 = .sent b → At I ⟨d.task, v'.broadcast :: d.past⟩ (some (b :: logs l j)) j (c j) m z)
    (fun j hj m z hI hP => Gives.visit_late (Gives.move fun r hr => ?_)) (fun m m' z z' hf le hI => ⟨hJ.free hf hI, fun j _ y h =>
      have k {l'} (h : At I ⟨d.task, v'.broadcast :: d.past⟩ l' j (c j) m z) := h.keep (free_passed hG hI.1 hf) (spares_free hf) le.2.1 h.choose_spec.2.1
      ⟨k h.1, fun b e => k (h.2 b e)⟩⟩) ⟨hz, j₀⟩ h).mono
    fun y m' z' ⟨le, hI, said, hd, hp⟩ => ⟨le, fun _ => hI.2, fun j hj => ⟨fun _ => (hp j hj).1, fun b e => (hp j hj).2 b (heard_sent hd hj e)⟩⟩
  have st := hJ _ _ hI r hr
  rw [late_eq hr] at st ⊢
  have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.next (c j) v'.broadcast (v'.priv j)) z.2.1
  obtain ⟨b₀, l₀, e₀⟩ : ∃ b₀ l₀, logs l j = b₀ :: l₀ := List.exists_cons_of_ne_nil (by simpa [logs] using ne)
  obtain ⟨no, hn, hs⟩ := id hP
  rw [e₀] at hs
  obtain ⟨n1, n2⟩ := next_run (g := g) (r := v'.broadcast) (p := v'.priv j) hs
  refine ⟨CoordRuns.le_append .., st, ⟨⟨no, hn, n1.keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial⟩, fun b e =>
    ⟨no, hn, e₀ ▸ (n2 b e).keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial⟩⟩, fun j' _ ne' => ?_⟩
  have k {d' l'} (h : At I d' l' j' (c j') m z) := h.keep (K := (· ≠ c j))
    (z' := (z.1, (Hop.eval g (State.answer realHooks (.next (c j) v'.broadcast (v'.priv j)) z.2.1)).2, z.2.2)) (m' := { m with
    prep := m.prep ++ List.Ico z.1.runs.length z.1.runs.length, online := m.online ++ List.Ico z.2.1.runs.length
      (Hop.eval g (State.answer realHooks (.next (c j) v'.broadcast (v'.priv j)) z.2.1)).2.runs.length }) (List.prefix_refl _) sp (List.subset_append_left _ _)
    (show c j' ≠ c j from h.ne hP ne')
  exact ⟨k, fun y h => ⟨k h.1, fun b e => k (h.2 b e)⟩⟩
theorem wave_tag {s : State G} {c j no} {d : Transcript G} {ts msg b} (h : Sits c (IsRun j no d none) m s) (hj : j ∈ d.task.parties)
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
  obtain ⟨-, _, -, -, -, -, -, -, -, -, h⟩ := MoulinMajority.settle_spec (g := g) (o := fun _ => a.own.2) (m := { online := [s.runs.length] })
    ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (waved_get (s := s) (c := c) (a := a) (pool := pool) (ts := ts) (msg := msg)) rfl rfl
    List.mem_cons_self
  exact ⟨_, h hj, rfl, rfl⟩
theorem tags_step {x : Move G} {r} (hr : r ∈ (step Task.plan (strict G g) x z).support) : z.2.1.tags ⊆ r.2.2.1.tags := by
  by_cases e : ∃ y, x = .online y
  · obtain ⟨y, rfl⟩ := e
    rw [late_eq hr]; exact (spares_answer y _).1.1
  · exact (spares_early (fun y e' => e ⟨y, e'⟩) hr fun _ => True).1.1
theorem signed_stays (d : Transcript G) : Stays g fun z => z.2.1.Signed d := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, fun j hj => let ⟨τ, h, h'⟩ := hz.2 j hj; ⟨τ, tags_step hr h, h'⟩⟩
theorem door_waveL (hG : G.Ok) (hz : MoulinMajority.Reached g z) (dt : d.task = t) (ts msg) (h : ∀ j ∈ t.parties \ G.corrupt, At I d none j (c j) m z) :
    DoorL t I ⟨d.task, { request := (ts, msg) } :: d.past⟩ [] (fun z => z.2.1.Signed ⟨d.task, { request := (ts, msg) } :: d.past⟩) {}
      (fun j => move (.online (.sign (c j) ts msg))) true true c m z := by
  refine (Gives.gather (μ := strict G g) (fun _ z => MoulinMajority.Reached g z) (fun j m z => At I d none j (c j) m z)
    (fun j y m z => ∀ b, y.1 = .sent b → At I ⟨d.task, { request := (ts, msg) } :: d.past⟩ (some [b]) j y.2.2 m z ∧
      ∃ τ ∈ z.2.1.tags, τ.1 = j ∧ τ.2.1 = ⟨d.task, { request := (ts, msg) } :: d.past⟩)
    (fun j hj m z hI hP => Gives.visit_late (Gives.move fun r hr => ?_)) (fun m m' z z' hf le hI => ⟨reached_steady.free hf hI, fun j _ y h b e =>
      ⟨(h b e).1.keep (free_passed hG hI hf) (spares_free hf) le.2.1 (h b e).1.choose_spec.2.1,
        let ⟨τ, h1, h2⟩ := (h b e).2; ⟨τ, (spares_free hf).1.1 h1, h2⟩⟩⟩) hz h).mono
    fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, fun all j hj => let ⟨b, e⟩ := all j (dt ▸ hj); (hp j (dt ▸ hj) b (heard_sent hd (dt ▸ hj) e)).2,
      fun j hj => ⟨nofun, fun b e => (hp j hj b (heard_sent hd hj e)).1⟩⟩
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
theorem through_stays (hG : G.Ok) (h : RoundLog G) (κ) : Stays g fun z => ∀ j ∈ t.parties \ G.corrupt, Through t h κ j z.1 := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, fun j hj => (hz.2 j hj).grows (grows_step hG (planned G hG) (glob hG (planned G hG) hz.1).sane hr)⟩
theorem door_passL (hG : G.Ok) (hb : t.Batch) (h0 : t.slots = 0) (hz : MoulinMajority.Reached g z) {h : RoundLog G} (tied : Tied t h c m z.1) {i κ}
    (done : (t.plan.party t i).after h.gots = .done κ) (hI : (⟨t, (h.rounds.map (·.2.broadcast)).reverse⟩ : Transcript G).sid = some I) :
    DoorL t I ⟨t, (h.rounds.map (·.2.broadcast)).reverse⟩ [] (fun z => ∀ j ∈ t.parties \ G.corrupt, Through t h κ j z.1) h.last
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
  refine (Gives.gather (fun _ z' => MoulinMajority.Reached g z' ∧ TagsStand t h y c (t.plan.sentAt t j₀ (l.length + 1) σ).echo z'.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => ∀ b, x.1 = .sent b → At I d (some [b]) j x.2.2 m z ∧ Through t h κ j z.1)
    (fun j hj m z₁ hI₁ hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI₁ => have gr := free_grows hG hρ hf (glob hG (planned G hG) hI₁.1).sane; ⟨⟨reached_steady.free hf hI₁.1, hI₁.2.grows gr⟩,
      fun j _ y h b e => ⟨(h b e).1.keep gr.passed (spares_free hf) le.2.1 (h b e).1.choose_spec.2.1, (h b e).2.grows gr⟩⟩)
    ⟨hz, tied_ready h0 sane e tied hσ j₀⟩ tied.runs).mono fun y m' z' ⟨le, _, said, hd, hp⟩ =>
      ⟨le, fun all j hj => let ⟨b, e⟩ := all j hj; (hp j hj b (heard_sent hd hj e)).2, fun j hj => ⟨nofun, fun b e => (hp j hj b (heard_sent hd hj e)).1⟩⟩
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
  refine ⟨⟨_, List.getElem?_idxOf mem, List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, by simp [len, State.add]⟩), a₁, h1,
    h2.trans (by rw [← sa, hb']; rfl), congrArg Prod.fst h3, h4.trans ?_, fun _ e => by cases e; exact h5 b eb⟩,
    c j, b', get, by rw [← sa, hb']; rfl, db.trans hd, by rw [hb']; rfl, by rw [hb'], by rw [← lg, hb']; rfl⟩
  show b'.transcript.afterCommit = d
  rw [db, Transcript.after_plain (by rw [hd]; exact h0)]

variable {i : Party G} {S : Finset (Party G)}
theorem late_ruleL (hG : G.Ok) (hJ : Stays g J) {Φ : List (RoundSeen G) → St (later G g) → Prop} (hΦ : ∀ l, Stays g (Φ l))
    (snap : ∀ l m z (c : Party G → ℕ), l ≠ [] → MoulinMajority.Reached g z → J z → (∀ j ∈ t.parties \ G.corrupt, At I (dAt d l.dropLast) (some (logs l j)) j (c j) m z) → Φ l z)
    (p : PostCommit G β) : ∀ {pre v cmd x new opens c due m z}, MoulinMajority.Reached g z → DoorL t I (dAt d pre) pre J v (fun j => forgetCommands (x j)) new opens c m z →
    (pre ≠ [] → J z ∧ Φ pre z) → ((new = false ∧ opens = false ∧ pre ≠ []) ∨ ∃ f k, p.run g = .send f k) →
    Gives (strict G g) (forgetCommands (Recording.afterCommit t i S p v cmd x new opens c due)) m z fun y m' z' => m.Le m' ∧ ∀ q ∈ y.getRight?, J z' ∧
      ∃ full, Path g t i p q.2.2 q.1 full ∧ (full = true → ∀ j ∈ t.parties \ G.corrupt,
        At I (dAt d (pre ++ q.2.2.dropLast)) (some (logs (pre ++ q.2.2) j)) j (q.2.1 j) m' z') ∧
      (full = false → Φ (pre ++ q.2.2.dropLast) z' ∧ ∀ j ∈ t.parties \ G.corrupt, At I (dAt d (pre ++ q.2.2.dropLast)) none j (q.2.1 j) m' z') := by
  have ends (p : PostCommit G β) (b : Option β) (hp : p = .fail ∧ b = none ∨ ∃ b', p = .done b' ∧ b = some b') {pre v cmd x c due m z}
      (hz : MoulinMajority.Reached g z) (door : DoorL t I (dAt d pre) pre J v (fun j => forgetCommands (x j)) false false c m z) (h : J z ∧ Φ pre z) :
      Gives (strict G g) (forgetCommands (Recording.afterCommit t i S p v cmd x false false c due)) m z fun y m' z' => m.Le m' ∧ ∀ q ∈ y.getRight?, J z' ∧
        q.1 = b ∧ q.2.2.length = 1 ∧ Φ (pre ++ q.2.2.dropLast) z' ∧ ∀ j ∈ t.parties \ G.corrupt, At I (dAt d (pre ++ q.2.2.dropLast)) none j (q.2.1 j) m' z' := by
    rw [dropLate_end t i S p b hp]
    refine Gives.bind ((door.both hJ ⟨hz, h.1⟩ fun _ _ _ h h' => And.intro h h').both (hΦ pre) ⟨hz, h.2⟩ fun y m' z' h₁ ⟨h₂, le, _, h₃⟩ =>
      Gives.pure ⟨le, fun q hq => ?_⟩)
    split_ifs at hq
    · cases hq
    · cases hq
      simp only [List.dropLast_singleton, List.append_nil]
      exact ⟨h₂.2, trivial, rfl, h₁.2, fun j hj => (h₃ j hj).1 rfl⟩
  induction p with
  | done b =>
    rintro pre v cmd x new opens c due m z hz door h (⟨rfl, rfl, ne⟩ | ⟨f, k, e⟩)
    · exact (ends _ _ (.inr ⟨b, rfl, rfl⟩) hz door (h ne)).mono fun y m' z' h => ⟨h.1, fun q hq =>
        let ⟨h1, h2, h3, h4⟩ := h.2 q hq; ⟨h1, false, ⟨h2, h3, rfl⟩, nofun, fun _ => h4⟩⟩
    · cases e
  | fail =>
    rintro pre v cmd x new opens c due m z hz door h (⟨rfl, rfl, ne⟩ | ⟨f, k, e⟩)
    · exact (ends _ _ (.inl ⟨rfl, rfl⟩) hz door (h ne)).mono fun y m' z' h => ⟨h.1, fun q hq =>
        let ⟨h1, h2, h3, h4⟩ := h.2 q hq; ⟨h1, false, ⟨h2, h3, rfl⟩, nofun, fun _ => h4⟩⟩
    · cases e
  | ask y k ih =>
    intro pre v cmd x new opens c due m z hz door h first
    rw [Recording.afterCommit, drop_bind, drop_oraclesS]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ hz door h first
  | send s k ih =>
    intro pre v cmd x new opens c due m z hz door _ _
    rw [dropLate_fly]
    refine Gives.bind (door.both reached_steady hz fun y m₁ z₁ h₁ ⟨le, hj, h⟩ => ?_)
    refine ite_gives (fun _ => Gives.pure ⟨le, nofun⟩) fun h0 => ite_gives (fun _ => Gives.pure ⟨le, nofun⟩) fun _ => ?_
    have sent {j} (hj : j ∈ t.parties \ G.corrupt) := all_sent h0 (mem_sdiff.1 hj).1
    have j₁ := hj fun j hj => ⟨_, sent hj⟩
    have at' (j) (hj : j ∈ t.parties \ G.corrupt) : At I (dAt d pre) (some (bodies y.2.1 j :: logs pre j)) j
        ((if new then fun j => (y.2.2 j).2 else c) j) m₁ z₁ := by
      have := (h j hj).2 _ (sent hj)
      cases new <;> exact this
    rcases e : tested t s (bodies y.2.1) with _ | f
    · exact Gives.pure ⟨le, nofun⟩
    refine ite_gives (fun e0 => Gives.pure ⟨le, fun q hq => ?_⟩) fun e0 => ?_
    · cases hq
      exact ⟨j₁, true, ⟨f, e, by rw [if_pos e0]; exact ⟨rfl, rfl, rfl, rfl⟩⟩, fun _ j hj => by simpa [logs] using at' j hj, nofun⟩
    set v' := formReply t s.spread y.1 (bodies y.2.1) {}
    set sn : RoundSeen G := ⟨bodies y.2.1, v', if s.lists then some f else none⟩
    have at₁ (j) (hj : j ∈ t.parties \ G.corrupt) : At I (dAt d pre) (some (logs (pre ++ [sn]) j)) j
        ((if new then fun j => (y.2.2 j).2 else c) j) m₁ z₁ := by simpa [logs, sn] using at' j hj
    have dr := door_nextL hG hJ h₁ j₁ (l := pre ++ [sn]) (by simp) v' v' at₁
    rw [show (⟨(dAt d pre).task, v'.broadcast :: (dAt d pre).past⟩ : Transcript G) = dAt d (pre ++ [sn]) by simp [dAt, sn]] at dr
    refine Gives.bind ((ih _ _ (pre := pre ++ [sn]) h₁ (by simpa only [drop_next'] using dr)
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
theorem Stays.gives {P : St (later G g) → Prop} (h : Stays g P) (hz : MoulinMajority.Reached g z) (hp : P z) {p : Coordinator G α} :
    Gives (strict G g) p m z fun _ _ z' => P z' := Gives.steady h ⟨hz, hp⟩ fun _ _ _ h => h.2
theorem At.carry (hG : G.Ok) (hz : MoulinMajority.Reached g z) {I d l j c} (h : At I d l j c m z) {p : Coordinator G α} {R}
    (lv : ∀ no, Leaves g c (IsRun j no d l) p R) : Gives (strict G g) p m z fun _ m' z' => At I d l j c m' z' :=
  let ⟨no, h1, h2⟩ := h
  (((numbered_stays hG I no).gives hz h1).and (lv no m z h2)).mono fun _ _ _ h => ⟨no, h.1, h.2.2.1⟩
theorem waves_task (br i S c) (n : ℕ) : ∀ p signed m (z : St (later G g)),
    Gives (strict G g) (forgetCommands (Recording.sessions t br i S c n p signed)) m z fun y _ _ => ∀ w ∈ y.2, w.batch = br := by
  induction n with
  | zero => exact fun _ _ _ _ => Gives.pure nofun
  | succ n ih =>
    intro p signed m z
    rw [dropWaves_succ]
    refine Gives.bind (gives_any.mono fun a _ _ _ => ?_)
    rcases a.request.filter _ with _ | y
    · exact Gives.pure nofun
    refine Gives.bind (gives_any.mono fun r _ _ _ => ?_)
    rcases r with f | r
    · exact Gives.pure nofun
    exact Gives.bind (gives_any.mono fun _ _ _ _ => Gives.bind ((ih _ _ _ _).mono fun q _ _ h => Gives.pure fun w hw =>
      (List.mem_cons.1 hw).elim (fun e => e ▸ rfl) (h w)))

def Signs (w : SessionRecord G) (z : St (later G g)) : Prop := (∃ S K, w.batch.task = .batch S w.ready.key K) ∧ w.batch.task.Ok ∧
  (dOn w.batch.task w.batch.rounds []).sid.isSome ∧ z.2.1.Signed w.at
theorem Signs.carry (hz : MoulinMajority.Reached g z) {w : SessionRecord G} (h : Signs w z) {p : Coordinator G α} : Gives (strict G g) p m z fun _ _ z' => Signs w z' :=
  ((signed_stays _).gives hz h.2.2.2).mono fun _ _ _ e => ⟨h.1, h.2.1, h.2.2.1, e⟩
theorem waves_rule (hG : G.Ok) {br : BatchRecord G} {key : KeyInfo} {I} (task : ∃ S K, br.task = .batch S key K) (ok : br.task.Ok)
    (rid : (dOn br.task br.rounds []).sid = some I) (i S) {c : Party G → ℕ} (n : ℕ) :
    ∀ {p : ReadyBatch} {signed m} {z : St (later G g)}, MoulinMajority.Reached g z → p.key = key →
    (∀ j ∈ br.task.parties \ G.corrupt, At I (dOn br.task br.rounds br.late) none j (c j) m z) →
    Gives (strict G g) (forgetCommands (Recording.sessions br.task br i S c n p signed)) m z fun y _ z' => ∀ w ∈ y.2, Signs w z' := by
  induction n with
  | zero => exact fun _ _ _ => Gives.pure nofun
  | succ n ih =>
    intro p signed m z hz po rest
    rw [dropWaves_succ]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steady.free hf hz
    have rest₁ (j) (hj : j ∈ br.task.parties \ G.corrupt) : At I (dOn br.task br.rounds br.late) none j (c j) m z₁ :=
      (rest j hj).keep (free_passed hG hz hf) (spares_free hf) (List.Subset.refl _) (rest j hj).choose_spec.2.1
    rcases a.request.filter _ with _ | ⟨ts, msg⟩
    · exact Gives.pure nofun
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
    refine Gives.bind (((late_ruleL (I := I) (d := dOn br.task br.rounds ({ request := (ts, msg) } :: br.late)) (pre := []) (Φ := fun _ _ => True) hG
      (signed_stays (dOn br.task br.rounds ({ request := (ts, msg) } :: br.late)))
      (fun _ x z h r hr => ⟨reached_steady x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial) _ hz₁
      (by simp only [drop_wave']; exact door_waveL (d := dOn br.task br.rounds br.late) (t := br.task) hG hz₁ rfl ts msg rest₁) (absurd rfl) (.inr (signing_flies ..))).and kept).both
      reached_steady hz₁ fun r m₂ z₂ hz₂ ⟨⟨_, h⟩, rest₂⟩ => ?_)
    rcases r with f | r
    · exact Gives.pure nofun
    have k₂ : Signs ⟨br, c, ts, msg, p, r.2.2⟩ z₂ := ⟨po ▸ task, ok, Option.isSome_iff_exists.2 ⟨_, rid⟩, (h r rfl).1⟩
    refine Gives.bind (Gives.hear fun s z₃ hf => Gives.bind ?_)
    have hz₃ := reached_steady.free hf hz₂
    have k₃ : Signs ⟨br, c, ts, msg, p, r.2.2⟩ z₃ := ⟨k₂.1, k₂.2.1, k₂.2.2.1, ((signed_stays _).free hf ⟨hz₂, k₂.2.2.2⟩).2⟩
    refine ((ih (p := { p with image := fun τ => if τ ∈ ts then none else p.image τ }) hz₃ po fun j hj => (rest₂ j hj).keep
      (free_passed hG hz₂ hf) (spares_free hf) (List.Subset.refl _) (rest₂ j hj).choose_spec.2.1).and (k₃.carry hz₃)).mono fun q _ _ h => ?_
    exact Gives.pure fun w hw => (List.mem_cons.1 hw).elim (fun e => e ▸ h.2) (h.1 w)
def AllKept (l : List (SessionRecord G)) (_ : CoordRuns G) (z : St (later G g)) : Prop :=
  ∀ w ∈ l, w.batch.task.slots = 0 → Disjoint w.batch.task.rounders G.corrupt → Signs w z
theorem batch_ruleL (hG : G.Ok) (hz : MoulinMajority.Reached g z) {S : List (Party G)} {i} (hi : i ∈ S) (key K n) :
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
    exact ⟨j, mem_sdiff.2 ⟨(mem_sort (· ≤ ·)).1 (e ▸ List.mem_cons_self), disjoint_left.1 hon (by simp [Task.rounders, e])⟩⟩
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
  refine Gives.bind ((late_ruleL (t := t) (I := I) (d := dOn t h' []) (pre := []) (Φ := fun _ _ => True) hG (through_stays (t := t) hG h' κ)
    (fun _ x z h r hr => ⟨reached_steady x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial) _ hz₁
    (by simp only [drop_reply']; exact door_passL hG hb h0 hz₁ h.1 h.2 hI) (absurd rfl) (.inr (loading_flies ..))).both reached_steady hz₁
    fun y m₂ z₂ hz₂ ⟨_, h₂⟩ => ?_)
  rcases y with y | ⟨_ | p, c', l⟩
  · exact Gives.pure nofun
  · exact Gives.pure nofun
  obtain ⟨-, full, pt, -, h₃⟩ := h₂ _ rfl
  obtain ⟨-, rfl, p1, -⟩ := path_load io pt
  exact (waves_rule (br := ⟨t, h', l, κ.revealed⟩) hG ⟨_, _, ht⟩ ok hI _ _ n hz₂ p1
    fun j hj => by simpa [dAt, dOn, BatchRecord.late] using (h₃ rfl).2 j hj).mono fun _ _ _ h w hw _ _ => h w hw
theorem lifeT_ruleL (hG : G.Ok) (key : KeyInfo) (K n : ℕ) : ∀ {p : Selector G} {m} {z : St (later G g)}, MoulinMajority.Reached g z →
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
theorem beside_kept (hG : G.Ok) (B : MoulinMajority.Cheaters G) (n : ℕ) : ∀ r ∈ (lawWith (step Task.plan (strict G g)) (B.lift.withFirstBatches n ())
    (World.empty, GameState.init.2, false)).support, MoulinMajority.Reached g r.2 ∧ ∃ m, AllKept r.1.2 m r.2 := by
  intro r hr
  rw [besideT_drop] at hr
  erw [lawWith_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have start : MoulinMajority.Reached g ((World.empty, GameState.init.2, false) : St (later G g)) := .refl
  have rule : Gives (strict G g) (forgetCommands (do
      let a ← Recording.askCorrupt {} none; pure (a.key, ← firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a)))) {}
      (World.empty, GameState.init.2, false) fun y m' z' => MoulinMajority.Reached g z' ∧ AllKept y.2.2 m' z' := by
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
end MoulinMajority.Live.Real
namespace MoulinMajority.Live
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
  obtain ⟨e1, e2, k0, hon, τ', hτ, -⟩ := each w hw
  obtain ⟨task, ok, rid, sg⟩ := kept w hw k0 hon
  have vd : (w.phase τ).d = w.at := by
    simp only [SessionRecord.phase, BatchRecord.ready, show w.batch.transcript.afterCommit = dOn w.batch.task w.batch.rounds [] from Transcript.after_plain k0]; rfl
  rw [ew, vd]
  refine ⟨e ▸ sg, task, ok, List.ne_nil_of_mem hτ, ?_, e2, e1, w, hw, l, hl, ho⟩
  exact Transcript.rid_isSome.2 (List.cons_ne_nil _ _)
end MoulinMajority.Live
