import MoulinHelped.Live.Proof.CoordinatorSame
import MoulinHelped.Live.Proof.Link.Run
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (Mid G g)}

def Numbered (I : SessionId G) (no : ℕ) (w : World G) : Prop := (w.committed.map (·.1))[no]? = some I
theorem Numbered.grows {I : SessionId G} {no} {w w' : World G} (h : Numbered I no w) (e : w.committed <+: w'.committed) : Numbered I no w' := by
  obtain ⟨l, e⟩ := e
  rw [Numbered, ← e, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
def At (I : SessionId G) (d : Transcript G) (l : Option (ℕ∞ × List (Message G))) (j : Party G) (c : ℕ) (m : CoordRuns G) (z : St (Mid G g)) : Prop :=
  ∃ no, Numbered I no z.1 ∧ Sits c (IsRun g j no d l) m z.2.1
theorem At.keep {I d l j c K} (h : At I d l j c m z) (e : z.1.committed <+: z'.1.committed) (sp : z.2.1.Spares K z'.2.1) (le : m.online ⊆ m'.online)
    (k : K c) : At I d l j c m' z' := let ⟨no, h1, h2⟩ := h; ⟨no, h1.grows e, h2.keep sp le k⟩
theorem At.ne {I I' d d' l l' j j' c c'} (h : At I d l j c m z) (h' : At I' d' l' j' c' m z) (ne : j ≠ j') : c ≠ c' := by
  rintro rfl
  obtain ⟨_, -, -, a, ha, e, -⟩ := h
  obtain ⟨_, -, -, a', ha', e', -⟩ := h'
  cases ha.symm.trans ha'; exact ne (e.symm.trans e')
def Dep (I : SessionId G) (x : Vals) (j : Party G) (c : ℕ) (m : CoordRuns G) (z : St (Mid G g)) : Prop :=
  ∃ no, Numbered I no z.1 ∧ Sits c (Gave j no x) m z.2.1
theorem Dep.keep {I x j c K} (h : Dep I x j c m z) (e : z.1.committed <+: z'.1.committed) (sp : z.2.1.Spares K z'.2.1) (le : m.online ⊆ m'.online)
    (k : K c) : Dep I x j c m' z' := let ⟨no, h1, h2⟩ := h; ⟨no, h1.grows e, h2.keep sp le k⟩
theorem Dep.ne {I I' x d' l' j j' c c'} (h : Dep I x j c m z) (h' : At I' d' l' j' c' m z) (ne : j ≠ j') : c ≠ c' := by
  rintro rfl
  obtain ⟨_, -, -, a, ha, e, -⟩ := h
  obtain ⟨_, -, -, a', ha', e', -⟩ := h'
  cases ha.symm.trans ha'; exact ne (e.symm.trans e')
variable (g) in
def Stays (P : St (Mid G g) → Prop) : Prop := Steady (midMode g) fun z => Reached z ∧ P z
theorem free_passed (hG : G.Ok) (h : Reached z) (hf : Free (midMode g) m z z') : z.1.committed <+: z'.1.committed :=
  (free_grows hG (planned G hG) hf (midCore hG h).1).passed
def dAt (d : Transcript G) (l : List (RoundSeen G)) : Transcript G := ⟨d.task, (l.map (·.view.broadcast)).reverse ++ d.past⟩
def logs (l : List (RoundSeen G)) (j : Party G) : List (Message G) := (l.map (·.messages j)).reverse
variable (t : Task G) (I : SessionId G)
def DoorL (N : ℕ∞) (d : Transcript G) (l : List (RoundSeen G)) (J : St (Mid G g) → Prop) (v : View G) (x : Party G → Coordinator G (Response G)) (new opens : Bool)
    (c : Party G → ℕ) (m : CoordRuns G) (z : St (Mid G g)) : Prop :=
  Gives (midMode g) (gather t v opens x) m z fun y m' z' => m.Le m' ∧ ((∀ j ∈ t.parties \ G.corrupt, ∃ b, y.2.1 j = .sent b) → J z') ∧
    ∀ j ∈ t.parties \ G.corrupt, (new = false → At I d none j (c j) m' z' ∧ ∀ b, y.2.1 j = .sent b → N - l.length = 0 → Dep I b.sum j (c j) m' z') ∧
      ∀ b, y.2.1 j = .sent b → N - l.length ≠ 0 → At I d (some (N, b :: logs l j)) j (if new then (y.2.2 j).2 else c j) m' z'
variable {t I} {d : Transcript G} {J : St (Mid G g) → Prop} {c : Party G → ℕ} {N : ℕ∞}
theorem heard_sent {opens y said j b} (h : Heard t opens y said m) (hj : j ∈ t.parties \ G.corrupt) (e : y.2.1 j = .sent b) : said j = .sent b := by
  rw [h.1 j, if_neg (mem_sdiff.1 hj).2] at e
  split_ifs at e; exact e
theorem door_nextL (hG : G.Ok) (hJ : Stays g J) (hz : Reached z) (j₀ : J z) {l : List (RoundSeen G)} (ne : l ≠ []) (v v' : View G)
    (h : ∀ j ∈ t.parties \ G.corrupt, At I d (some (N, logs l j)) j (c j) m z) :
    DoorL t I N ⟨d.task, v'.broadcast :: d.past⟩ l J v (fun j => move (.online (.next (c j) v'.broadcast (v'.priv j)))) false false c m z := by
  refine (Gives.gather (μ := midMode g) (fun _ z => Reached z ∧ J z) (fun j m z => At I d (some (N, logs l j)) j (c j) m z)
    (fun j y m z => (At I ⟨d.task, v'.broadcast :: d.past⟩ none j (c j) m z ∧ ∀ b, y.1 = .sent b → N - l.length = 0 → Dep I b.sum j (c j) m z) ∧
      ∀ b, y.1 = .sent b → N - l.length ≠ 0 →
      At I ⟨d.task, v'.broadcast :: d.past⟩ (some (N, b :: logs l j)) j (c j) m z)
    (fun j hj m z hI hP => givesM_visit (Gives.move fun r hr => ?_)) (fun m m' z z' hf le hI => ⟨hJ.free hf hI, fun j _ y h =>
      have k {l'} (h : At I ⟨d.task, v'.broadcast :: d.past⟩ l' j (c j) m z) := h.keep (free_passed hG hI.1 hf) (spares_freeM hf) le.2.1 h.choose_spec.2.1
      ⟨⟨k h.1.1, fun b e u => (h.1.2 b e u).keep (free_passed hG hI.1 hf) (spares_freeM hf) le.2.1 h.1.1.choose_spec.2.1⟩, fun b e u => k (h.2 b e u)⟩⟩) ⟨hz, j₀⟩ h).mono
    fun y m' z' ⟨le, hI, said, hd, hp⟩ => ⟨le, fun _ => hI.2, fun j hj => ⟨fun _ => ⟨(hp j hj).1.1, fun b e => (hp j hj).1.2 b (heard_sent hd hj e)⟩,
      fun b e => (hp j hj).2 b (heard_sent hd hj e)⟩⟩
  have st := hJ _ _ hI r hr
  rw [late_eqM hr] at st ⊢
  have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.next (c j) v'.broadcast (v'.priv j)) z.2.1
  obtain ⟨b₀, l₀, e₀⟩ : ∃ b₀ l₀, logs l j = b₀ :: l₀ := List.exists_cons_of_ne_nil (by simpa [logs] using ne)
  obtain ⟨no, hn, hs⟩ := id hP
  rw [e₀] at hs
  obtain ⟨n1, n2⟩ := next_run (g := g) (r := v'.broadcast) (p := v'.priv j) hs
  refine ⟨CoordRuns.le_append .., st, ⟨⟨⟨no, hn, n1.keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial⟩, fun b e u => ⟨no, hn,
    (next_last hs (by rw [← e₀]; simpa [logs] using u) b e).keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial⟩⟩, fun b e u =>
    ⟨no, hn, e₀ ▸ (n2 b e (by rw [← e₀]; simpa [logs] using u)).keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial⟩⟩, fun j' _ ne' => ?_⟩
  have k {d' l'} (h : At I d' l' j' (c j') m z) := h.keep (K := (· ≠ c j))
    (z' := (z.1, (eval g (State.answer realHooks (.next (c j) v'.broadcast (v'.priv j)) z.2.1)).2, z.2.2)) (m' := { m with
    prep := m.prep ++ List.Ico z.1.runs.length z.1.runs.length, online := m.online ++ List.Ico z.2.1.runs.length
      (eval g (State.answer realHooks (.next (c j) v'.broadcast (v'.priv j)) z.2.1)).2.runs.length }) (List.prefix_refl _) sp (List.subset_append_left _ _)
    (show c j' ≠ c j from h.ne hP ne')
  exact ⟨k, fun y h => ⟨⟨k h.1.1, fun b e u => (h.1.2 b e u).keep (K := (· ≠ c j)) (List.prefix_refl _) sp (List.subset_append_left _ _)
    (show c j' ≠ c j from h.1.1.ne hP ne')⟩, fun b e u => k (h.2 b e u)⟩⟩
theorem door_waveL (hG : G.Ok) (hJ : Stays g J) (hz : Reached z) (j₀ : J z) (ts msg) (h : ∀ j ∈ t.parties \ G.corrupt, At I d none j (c j) m z) :
    DoorL t I ⊤ ⟨d.task, { request := (ts, msg) } :: d.past⟩ [] J {} (fun j => move (.online (.sign (c j) ts msg))) true true c m z := by
  refine (Gives.gather (μ := midMode g) (fun _ z => Reached z ∧ J z) (fun j m z => At I d none j (c j) m z)
    (fun j y m z => ∀ b, y.1 = .sent b → At I ⟨d.task, { request := (ts, msg) } :: d.past⟩ (some (⊤, [b])) j y.2.2 m z)
    (fun j hj m z hI hP => givesM_visit (Gives.move fun r hr => ?_)) (fun m m' z z' hf le hI => ⟨hJ.free hf hI, fun j _ y h b e =>
      (h b e).keep (free_passed hG hI.1 hf) (spares_freeM hf) le.2.1 (h b e).choose_spec.2.1⟩) ⟨hz, j₀⟩ h).mono
    fun y m' z' ⟨le, hI, said, hd, hp⟩ => ⟨le, fun _ => hI.2, fun j hj => ⟨nofun, fun b e _ => hp j hj b (heard_sent hd hj e)⟩⟩
  have st := hJ _ _ hI r hr
  rw [late_eqM hr] at st ⊢
  have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.sign (c j) ts msg) z.2.1
  obtain ⟨no, hn, hs⟩ := id hP
  obtain ⟨-, n2⟩ := wave_run (g := g) (ts := ts) (msg := msg) hs
  refine ⟨CoordRuns.le_append .., st, fun b e => ?_, fun j' _ ne' => ?_⟩
  · obtain ⟨lt, a, ha, hr⟩ := n2 b e
    exact ⟨no, hn, List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, lt⟩), a, ha, hr⟩
  have k {d' l' c'} (h : At I d' l' j' c' m z) := h.keep (K := (· ≠ c j))
    (z' := (z.1, (eval g (State.answer realHooks (.sign (c j) ts msg) z.2.1)).2, z.2.2)) (m' := { m with
    prep := m.prep ++ List.Ico z.1.runs.length z.1.runs.length, online := m.online ++ List.Ico z.2.1.runs.length
      (eval g (State.answer realHooks (.sign (c j) ts msg) z.2.1)).2.runs.length }) (List.prefix_refl _) sp (List.subset_append_left _ _)
    (show c' ≠ c j from h.ne hP ne')
  exact ⟨k, fun y h b e => k (h b e)⟩

def Through (t : Task G) (h : RoundLog G) (κ : PrepResult G) (j : Party G) (w : World G) : Prop := ∃ (c : ℕ) (a : PrepRun G), w.runs[c]? = some a ∧ a.party = j ∧
  a.transcript = ⟨t, (h.rounds.map (·.2.broadcast)).reverse⟩ ∧ a.wait = none ∧ a.result = some κ ∧ a.log.reverse.map (·.2) = h.rounds.map (·.1 j)
theorem Through.grows {h κ j} {w w' : World G} (h₀ : Through t h κ j w) (e : w.Grows w') : Through t h κ j w' := by
  obtain ⟨c, a, ha, h₁⟩ := h₀
  obtain ⟨b, hb, -, -, -, -, -, -, -, e'⟩ := e.runs c a ha
  cases e' h₁.2.2.1
  exact ⟨c, _, hb, h₁⟩
theorem through_stays (hG : G.Ok) (h : RoundLog G) (κ) : Stays g fun z => ∀ j ∈ t.parties \ G.corrupt, Through t h κ j z.1 := fun x z hz r hr =>
  ⟨reached_steadyM x z hz.1 r hr, fun j hj => (hz.2 j hj).grows (grows_step hG (planned G hG) (midCore hG hz.1).1 hr)⟩
theorem door_passL (hG : G.Ok) (hb : t.Batch) (h0 : t.slots = 0) (hz : Reached z) {h : RoundLog G} (tied : Tied t h c m z.1) {i κ}
    (done : (t.plan.party t i).after h.gots = .done κ) (hI : (⟨t, (h.rounds.map (·.2.broadcast)).reverse⟩ : Transcript G).sid = some I) :
    DoorL t I 2 ⟨t, (h.rounds.map (·.2.broadcast)).reverse⟩ [] (fun z => ∀ j ∈ t.parties \ G.corrupt, Through t h κ j z.1) h.last
      (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c m z := by
  have hρ := planned G hG
  have sane := (midCore hG hz).1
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
  refine (Gives.gather (fun _ z' => Reached z' ∧ TagsStand t h y c (t.plan.sentAt t j₀ (l.length + 1) σ).echo z'.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => ∀ b, x.1 = .sent b → At I d (some (2, [b])) j x.2.2 m z ∧ Through t h κ j z.1)
    (fun j hj m z₁ hI₁ hP => givesM_visit (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI₁ => have gr := free_grows hG hρ hf (midCore hG hI₁.1).1; ⟨⟨reached_steadyM.free hf hI₁.1, hI₁.2.grows gr⟩,
      fun j _ y h b e => ⟨(h b e).1.keep gr.passed (spares_freeM hf) le.2.1 (h b e).1.choose_spec.2.1, (h b e).2.grows gr⟩⟩)
    ⟨hz, tied_ready h0 sane e tied hσ j₀⟩ tied.runs).mono fun y m' z' ⟨le, _, said, hd, hp⟩ =>
      ⟨le, fun all j hj => let ⟨b, e⟩ := all j hj; (hp j hj b (heard_sent hd hj e)).2, fun j hj => ⟨nofun, fun b e _ => (hp j hj b (heard_sent hd hj e)).1⟩⟩
  have s₁ := (midCore hG hI₁.1).1
  have z₂ := reached_steadyM _ _ hI₁.1 r hr
  have s₂ := (midCore hG z₂).1
  have gr := grows_step hG hρ s₁ hr
  have mv := moves_of hG hρ hr
  refine ⟨le_grown .., ⟨z₂, hI₁.2.grows gr⟩, fun b eb => ?_, fun j' hj' n => ⟨fun h => h.frame mv
    (fun r p e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), fun y h b e =>
      ⟨(h b e).1.keep gr.passed (spares_earlyM (x := .reply _ _ _) nofun hr fun _ => True) (List.subset_append_left _ _) trivial, (h b e).2.grows gr⟩⟩⟩
  obtain ⟨-, a, ha, sa, da, -, lg, -⟩ := id hP
  rcases hears_tied h0 s₁ hb e ((tied.formed l.length y (by simp [e])).congr (by simp [e])) (fun hl0 => by simp [hl0] at two) hj hP hσ
    (by rw [(sentAt_echo j₀ _ σ).1]; exact hI₁.2) with h' | ⟨i, hi, h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    cases eb.symm.trans (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm
  rw [(member_done h0).2 st] at h'
  obtain ⟨a', b', κ', I', x⟩ := (mid_reply hr).resolve_left fun n => n.2 κ h'
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans x.get)
  obtain rfl : κ = κ' := PartySteps.done.inj (Sum.inr.inj (Option.some.inj (h'.symm.trans x.hears)))
  obtain ⟨v, -, hb'⟩ := x.form
  have db : b'.transcript = d := by rw [hb', heard, da, hd']; rfl
  obtain rfl : I' = I := Option.some.inj (x.rid.symm.trans (db ▸ hI))
  have get : r.2.1.runs[c j]? = some b' := by rw [x.runs]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
  have mem : I' ∈ r.2.1.committed.map (·.1) := (s₂.passed.2 I').2 ⟨b', List.mem_of_getElem? get, x.rid, by rw [hb']; rfl⟩
  obtain ⟨u, er⟩ := enter_evalM x.enter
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

section
variable (t) (i : Party G) (S : Finset (Party G))
theorem dropLate_fly (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G β) (v cmd x new opens c due) :
    forgetCommands (Recording.afterCommit t i S (.send s k) v cmd x new opens c due) = gather t v opens (fun j => forgetCommands (x j)) >>= fun y =>
      let b := bodies y.2.1; let c := if new then fun j => (y.2.2 j).2 else c
      let names := t.sortedParties.filter fun j => ∃ d ∈ due, shownAt s b j ≠ codeword t.f d (G.point j)
      if (sortMessages t y.2.1 Sends S).Nonempty then pure (.inl (sortMessages t y.2.1 Sends S)) else
      if names ≠ [] then pure (.inl { blamed := names }) else
      (tested t s b).elim (pure (.inl { misfit := some (shownAt s b) })) fun f =>
        if s.echo = ∅ then pure (.inr (none, c, [⟨b, v, some f⟩])) else
          let v := formReply t s.spread y.1 b {}
          forgetCommands (Recording.afterCommit t i S (k v.broadcast (hubEntries s v i)) v (some .next) (fun j => Recording.move (.online (.next (c j) v.broadcast (v.priv j)))) false false c
            (if s.spread then some (f 0) else none)) >>= fun r =>
              pure (r.map id fun q => (q.1, q.2.1, ⟨b, v, if s.lists then some f else none⟩ :: q.2.2)) := by
  rw [Recording.afterCommit, drop_bind, drop_gather]
  congr 1
  funext ⟨a, w, at'⟩
  dsimp only
  rw [drop_ite]
  refine if_congr Iff.rfl rfl ?_
  rw [drop_ite]
  refine if_congr Iff.rfl rfl ?_
  change forgetCommands (match tested t s (bodies w) with | some f => _ | _ => _) = _
  cases tested t s (bodies w)
  · rfl
  · dsimp only [Option.elim]
    rw [drop_ite]
    exact if_congr Iff.rfl rfl (drop_bind _ _)
theorem dropLate_end (p : PostCommit G β) (b : Option β) (hp : p = .fail ∧ b = none ∨ ∃ b', p = .done b' ∧ b = some b') (v cmd x new opens c due) :
    forgetCommands (Recording.afterCommit t i S p v cmd x new opens c due) = gather t v false (fun j => forgetCommands (x j)) >>= fun y =>
      let f : Finding G := { (if b.isSome then sortMessages (t.among (t.parties \ t.signers)) y.2.1 Sends S else {}) with
        disputes := (sortMessages t y.2.1 (fun _ => True) S).disputes }
      pure (if f.Nonempty then .inl f else .inr (b, c, [⟨bodies y.2.1, v, none⟩])) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨b', rfl, rfl⟩ <;> simp only [Recording.afterCommit, drop_bind, drop_gather, drop_pure] <;> rfl
variable (g) in
def Path : PostCommit G β → List (RoundSeen G) → Option β → Bool → Prop
  | .ask x k, l, b, full => Path (k (x.at g)) l b full
  | .send s k, sn :: l, b, full => ∃ f, tested t s sn.messages = some f ∧ if s.echo = ∅ then l = [] ∧ b = none ∧ full = true ∧ sn.fitted = some f else
      (∃ a, sn.view = formReply t s.spread a sn.messages {}) ∧ sn.fitted = (if s.lists then some f else none) ∧
        Path (k sn.view.broadcast (hubEntries s sn.view i)) l b full
  | .send .., [], _, _ => False
  | .done b', l, b, full => b = some b' ∧ l.length = 1 ∧ full = false
  | .fail, l, b, full => b = none ∧ l.length = 1 ∧ full = false
end
theorem all_sent {w : Party G → Response G} {S} (h : ¬ (sortMessages t w Sends S).Nonempty) {j} (hj : j ∈ t.parties) : w j = .sent (bodies w j) := by
  have n (e : ¬ Sends (w j)) (e' : w j ≠ .quiet) (e'' : ∀ i ∈ S.erase j, w j ≠ .complaint i) : False := by
    refine h (.inl (List.ne_nil_of_mem (a := j) (List.mem_filter.2 ⟨mem_list.2 hj, ?_⟩)))
    simp only [decide_eq_true_eq, not_or, not_exists, not_and]
    exact ⟨e, by cases h : w j <;> simp_all, e''⟩
  rcases e : w j with _ | b | i | _
  · exact (h (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨mem_list.2 hj, by rw [e]⟩)))))).elim
  · simp [bodies, e, Response.body]
  · by_cases hi : i ∈ S.erase j
    · exact (h (.inr (.inl (List.ne_nil_of_mem (mem_pairs.2 ⟨j, hj, i, hi, e, rfl⟩))))).elim
    · exact (n (by simp [e]) (by simp [e]) fun i' hi' e' => by rw [e] at e'; cases e'; exact hi hi').elim
  · exact (n (by simp [e]) (by simp [e]) fun i' _ e' => by rw [e] at e'; cases e').elim
theorem helper_sent {w : Party G → Response G} {S s} (h : ¬ Finding.Nonempty { sortMessages (t.among s) w Sends S with disputes := (sortMessages t w (fun _ => True) S).disputes })
    {j} (hj : j ∈ (t.among s).parties) (hp : j ∈ t.parties) : w j = .sent (bodies w j) := by
  have n (e : ¬ Sends (w j)) (e' : w j ≠ .quiet) (e'' : ∀ i ∈ S.erase j, w j ≠ .complaint i) : False := by
    refine h (.inl (List.ne_nil_of_mem (a := j) (List.mem_filter.2 ⟨mem_list.2 hj, ?_⟩)))
    simp only [decide_eq_true_eq, not_or, not_exists, not_and]
    exact ⟨e, by cases h : w j <;> simp_all, e''⟩
  rcases e : w j with _ | b | i | _
  · exact (h (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨mem_list.2 hj, by rw [e]⟩)))))).elim
  · simp [bodies, e, Response.body]
  · by_cases hi : i ∈ S.erase j
    · exact (h (.inr (.inl (List.ne_nil_of_mem ((mem_pairs (due := fun _ => True)).2 ⟨j, hp, i, hi, e, rfl⟩))))).elim
    · exact (n (by simp [e]) (by simp [e]) fun i' hi' e' => by rw [e] at e'; cases e'; exact hi hi').elim
  · exact (n (by simp [e]) (by simp [e]) fun i' _ e' => by rw [e] at e'; cases e').elim
variable {i : Party G} {S : Finset (Party G)}
theorem late_ruleL (hG : G.Ok) (hJ : Stays g J) {Φ : List (RoundSeen G) → St (Mid G g) → Prop} (hΦ : ∀ l, Stays g (Φ l))
    (snap : ∀ l m z (c : Party G → ℕ), l ≠ [] → Reached z → J z → (∀ j ∈ t.parties \ G.corrupt, At I (dAt d l.dropLast) (some (N, logs l j)) j (c j) m z) → Φ l z)
    (p : PostCommit G β) : ∀ {pre v cmd x new opens c due m z}, Reached z → DoorL t I N (dAt d pre) pre J v (fun j => forgetCommands (x j)) new opens c m z →
    Brief g p (N - pre.length) → (pre ≠ [] → J z ∧ Φ pre z) → ((new = false ∧ opens = false ∧ pre ≠ []) ∨ ∃ f k, p.run g = .send f k) →
    Gives (midMode g) (forgetCommands (Recording.afterCommit t i S p v cmd x new opens c due)) m z fun y m' z' => m.Le m' ∧ ∀ q ∈ y.getRight?, J z' ∧
      ∃ full, Path g t i p q.2.2 q.1 full ∧ (full = true → ∀ j ∈ t.parties \ G.corrupt,
        At I (dAt d (pre ++ q.2.2.dropLast)) (some (N, logs (pre ++ q.2.2) j)) j (q.2.1 j) m' z') ∧
      (full = false → Φ (pre ++ q.2.2.dropLast) z' ∧ ∀ j ∈ t.parties \ G.corrupt, At I (dAt d (pre ++ q.2.2.dropLast)) none j (q.2.1 j) m' z' ∧
        (q.1.isSome → j ∈ (t.among (t.parties \ t.signers)).parties → N - (pre ++ q.2.2.dropLast).length = 0 →
          ∀ sn ∈ q.2.2.getLast?, Dep I (sn.messages j).sum j (q.2.1 j) m' z')) := by
  have ends (p : PostCommit G β) (b : Option β) (hp : p = .fail ∧ b = none ∨ ∃ b', p = .done b' ∧ b = some b') {pre v cmd x c due m z}
      (hz : Reached z) (door : DoorL t I N (dAt d pre) pre J v (fun j => forgetCommands (x j)) false false c m z) (h : J z ∧ Φ pre z) :
      Gives (midMode g) (forgetCommands (Recording.afterCommit t i S p v cmd x false false c due)) m z fun y m' z' => m.Le m' ∧ ∀ q ∈ y.getRight?, J z' ∧
        q.1 = b ∧ q.2.2.length = 1 ∧ Φ (pre ++ q.2.2.dropLast) z' ∧ ∀ j ∈ t.parties \ G.corrupt, At I (dAt d (pre ++ q.2.2.dropLast)) none j (q.2.1 j) m' z' ∧
        (q.1.isSome → j ∈ (t.among (t.parties \ t.signers)).parties → N - (pre ++ q.2.2.dropLast).length = 0 →
          ∀ sn ∈ q.2.2.getLast?, Dep I (sn.messages j).sum j (q.2.1 j) m' z') := by
    rw [dropLate_end t i S p b hp]
    refine Gives.bind ((door.both hJ ⟨hz, h.1⟩ fun _ _ _ h h' => And.intro h h').both (hΦ pre) ⟨hz, h.2⟩ fun y m' z' h₁ ⟨h₂, le, _, h₃⟩ =>
      Gives.pure ⟨le, fun q hq => ?_⟩)
    dsimp only at hq
    by_cases fn : Finding.Nonempty { (if b.isSome then sortMessages (t.among (t.parties \ t.signers)) y.2.1 Sends S else {}) with
      disputes := (sortMessages t y.2.1 (fun _ => True) S).disputes }
    · rw [if_pos fn] at hq; cases hq
    rw [if_neg fn] at hq; cases hq
    simp only [List.dropLast_singleton, List.append_nil]
    refine ⟨h₂.2, trivial, rfl, h₁.2, fun j hj => ⟨((h₃ j hj).1 rfl).1, fun sb hh z0 sn e => ?_⟩⟩
    cases e
    rw [if_pos sb] at fn
    exact ((h₃ j hj).1 rfl).2 _ (helper_sent fn hh (mem_sdiff.1 hj).1) z0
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
    refine Gives.bind (givesM_oracles (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ hz door br h first
  | send s k ih =>
    intro pre v cmd x new opens c due m z hz door br _ _
    rw [dropLate_fly]
    refine Gives.bind (door.both reached_steadyM hz fun y m₁ z₁ h₁ ⟨le, hj, h⟩ => ?_)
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
    simpa only [List.dropLast_cons_of_ne_nil ne, List.append_assoc, List.singleton_append, List.getLast?_cons_of_ne_nil ne] using h4
end MoulinHelped.Live
