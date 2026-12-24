import MoulinHelped.Fallback.Proof.TrueRun
import MoulinHelped.Proof.Programs.All
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Link
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (later G g)}

def Numbered (I : SessionId G) (no : ℕ) (w : World G) : Prop := (w.committed.map (·.1))[no]? = some I
theorem Numbered.grows {I : SessionId G} {no} {w w' : World G} (h : Numbered I no w) (e : w.committed <+: w'.committed) : Numbered I no w' := by
  obtain ⟨l, e⟩ := e
  rw [Numbered, ← e, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
def At (I : SessionId G) (d : Transcript G) (l : Option (ℕ∞ × List (Message G))) (j : Party G) (c : ℕ) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  ∃ no, Numbered I no z.1 ∧ Sits c (IsRun j no d l) m z.2.1
theorem At.keep {I d l j c K} (h : At I d l j c m z) (e : z.1.committed <+: z'.1.committed) (sp : z.2.1.Spares K z'.2.1) (le : m.online ⊆ m'.online)
    (k : K c) : At I d l j c m' z' := let ⟨no, h1, h2⟩ := h; ⟨no, h1.grows e, h2.keep sp le k⟩
theorem At.ne {I I' d d' l l' j j' c c'} (h : At I d l j c m z) (h' : At I' d' l' j' c' m z) (ne : j ≠ j') : c ≠ c' := by
  rintro rfl
  obtain ⟨_, -, -, a, ha, e, -⟩ := h
  obtain ⟨_, -, -, a', ha', e', -⟩ := h'
  cases ha.symm.trans ha'; exact ne (e.symm.trans e')
variable (g) in
def Stays (P : St (later G g) → Prop) : Prop := Steady (strict G g) fun z => Reached g z ∧ P z
theorem free_passed (hG : G.Ok) (h : Reached g z) (hf : Free (strict G g) m z z') : z.1.committed <+: z'.1.committed :=
  (free_grows hG (planned G hG) hf (glob hG (planned G hG) h).sane).passed
def dAt (d : Transcript G) (l : List (RoundSeen G)) : Transcript G := ⟨d.task, (l.map (·.view.broadcast)).reverse ++ d.past⟩
def logs (l : List (RoundSeen G)) (j : Party G) : List (Message G) := (l.map (·.messages j)).reverse
variable (t : Task G) (I : SessionId G)
def DoorL (N : ℕ∞) (d : Transcript G) (l : List (RoundSeen G)) (J : St (later G g) → Prop) (v : View G) (x : Party G → Coordinator G (Response G)) (new opens : Bool)
    (c : Party G → ℕ) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  Gives (strict G g) (gather t v opens x) m z fun y m' z' => m.Le m' ∧ ((∀ j ∈ t.parties \ G.corrupt, ∃ b, y.2.1 j = .sent b) → J z') ∧
    ∀ j ∈ t.parties \ G.corrupt, (new = false → At I d none j (c j) m' z') ∧
      ∀ b, y.2.1 j = .sent b → 0 < N - l.length → At I d (some (N, b :: logs l j)) j (if new then (y.2.2 j).2 else c j) m' z'
variable {t I} {N : ℕ∞} {d : Transcript G} {J : St (later G g) → Prop} {c : Party G → ℕ}
theorem heard_sent {opens y said j b} (h : Heard t opens y said m) (hj : j ∈ t.parties \ G.corrupt) (e : y.2.1 j = .sent b) : said j = .sent b := by
  rw [h.1 j, if_neg (mem_sdiff.1 hj).2] at e
  split_ifs at e; exact e
theorem door_nextL (hG : G.Ok) (hJ : Stays g J) (hz : Reached g z) (j₀ : J z) {l : List (RoundSeen G)} (ne : l ≠ []) (v v' : View G)
    (h : ∀ j ∈ t.parties \ G.corrupt, At I d (some (N, logs l j)) j (c j) m z) :
    DoorL t I N ⟨d.task, v'.broadcast :: d.past⟩ l J v (fun j => move (.online (.next (c j) v'.broadcast (v'.priv j)))) false false c m z := by
  refine (Gives.gather (μ := strict G g) (fun _ z => Reached g z ∧ J z) (fun j m z => At I d (some (N, logs l j)) j (c j) m z)
    (fun j y m z => At I ⟨d.task, v'.broadcast :: d.past⟩ none j (c j) m z ∧ ∀ b, y.1 = .sent b → 0 < N - l.length → At I ⟨d.task, v'.broadcast :: d.past⟩ (some (N, b :: logs l j)) j (c j) m z)
    (fun j hj m z hI hP => Gives.visit_late (Gives.move fun r hr => ?_)) (fun m m' z z' hf le hI => ⟨hJ.free hf hI, fun j _ y h =>
      have k {l'} (h : At I ⟨d.task, v'.broadcast :: d.past⟩ l' j (c j) m z) := h.keep (free_passed hG hI.1 hf) (spares_free hf) le.2.1 h.choose_spec.2.1
      ⟨k h.1, fun b e lt => k (h.2 b e lt)⟩⟩) ⟨hz, j₀⟩ h).mono
    fun y m' z' ⟨le, hI, said, hd, hp⟩ => ⟨le, fun _ => hI.2, fun j hj => ⟨fun _ => (hp j hj).1, fun b e => (hp j hj).2 b (heard_sent hd hj e)⟩⟩
  have st := hJ _ _ hI r hr
  rw [late_eq hr] at st ⊢
  have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.next (c j) v'.broadcast (v'.priv j)) z.2.1
  obtain ⟨b₀, l₀, e₀⟩ : ∃ b₀ l₀, logs l j = b₀ :: l₀ := List.exists_cons_of_ne_nil (by simpa [logs] using ne)
  obtain ⟨no, hn, hs⟩ := id hP
  rw [e₀] at hs
  obtain ⟨n1, n2⟩ := next_run (g := g) (r := v'.broadcast) (p := v'.priv j) hs
  refine ⟨CoordRuns.le_append .., st, ⟨⟨no, hn, n1.keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial⟩, fun b e lt =>
    ⟨no, hn, e₀ ▸ (n2 b e (by rw [← e₀]; simpa [logs] using lt)).keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial⟩⟩, fun j' _ ne' => ?_⟩
  have k {d' l'} (h : At I d' l' j' (c j') m z) := h.keep (K := (· ≠ c j))
    (z' := (z.1, (eval g (State.answer realHooks (.next (c j) v'.broadcast (v'.priv j)) z.2.1)).2, z.2.2)) (m' := { m with
    prep := m.prep ++ List.Ico z.1.runs.length z.1.runs.length, online := m.online ++ List.Ico z.2.1.runs.length
      (eval g (State.answer realHooks (.next (c j) v'.broadcast (v'.priv j)) z.2.1)).2.runs.length }) (List.prefix_refl _) sp (List.subset_append_left _ _)
    (show c j' ≠ c j from h.ne hP ne')
  exact ⟨k, fun y h => ⟨k h.1, fun b e lt => k (h.2 b e lt)⟩⟩
theorem door_waveL (hG : G.Ok) (hJ : Stays g J) (hz : Reached g z) (j₀ : J z) (ts msg) (h : ∀ j ∈ t.parties \ G.corrupt, At I d none j (c j) m z) :
    DoorL t I ⊤ ⟨d.task, { request := (ts, msg) } :: d.past⟩ [] J {} (fun j => move (.online (.sign (c j) ts msg))) true true c m z := by
  refine (Gives.gather (μ := strict G g) (fun _ z => Reached g z ∧ J z) (fun j m z => At I d none j (c j) m z)
    (fun j y m z => ∀ b, y.1 = .sent b → At I ⟨d.task, { request := (ts, msg) } :: d.past⟩ (some (⊤, [b])) j y.2.2 m z)
    (fun j hj m z hI hP => Gives.visit_late (Gives.move fun r hr => ?_)) (fun m m' z z' hf le hI => ⟨hJ.free hf hI, fun j _ y h b e =>
      (h b e).keep (free_passed hG hI.1 hf) (spares_free hf) le.2.1 (h b e).choose_spec.2.1⟩) ⟨hz, j₀⟩ h).mono
    fun y m' z' ⟨le, hI, said, hd, hp⟩ => ⟨le, fun _ => hI.2, fun j hj => ⟨nofun, fun b e _ => hp j hj b (heard_sent hd hj e)⟩⟩
  have st := hJ _ _ hI r hr
  rw [late_eq hr] at st ⊢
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

def whole (t : Task G) (h : RoundLog G) : Transcript G := ⟨t, (h.rounds.map (·.2.broadcast)).reverse⟩
def Through (t : Task G) (h : RoundLog G) (κ : PrepResult G) (j : Party G) (w : World G) : Prop := ∃ (c : ℕ) (a : PrepRun G), w.runs[c]? = some a ∧ a.party = j ∧
  a.transcript = whole t h ∧ a.wait = none ∧ a.result = some κ ∧ a.log.reverse.map (·.2) = h.rounds.map (·.1 j)
theorem Through.grows {h κ j} {w w' : World G} (h₀ : Through t h κ j w) (e : w.Grows w') : Through t h κ j w' := by
  obtain ⟨c, a, ha, h₁⟩ := h₀
  obtain ⟨b, hb, -, -, -, -, -, -, -, e'⟩ := e.runs c a ha
  cases e' h₁.2.2.1
  exact ⟨c, _, hb, h₁⟩
theorem through_stays (hG : G.Ok) (h : RoundLog G) (κ) : Stays g fun z => ∀ j ∈ t.afterCommit.parties \ G.corrupt, Through t h κ j z.1 := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, fun j hj => (hz.2 j hj).grows (grows_step hG (planned G hG) (glob hG (planned G hG) hz.1).sane hr)⟩
/-- The step of one party over the commit point. -/
theorem pass_at (hG : G.Ok) (hb : t.Batch) {h : RoundLog G} {l} {y : (Party G → Message G) × View G} {κ j} (e : h.rounds = l ++ [y]) {z₁ : St (later G g)} (hz : Reached g z₁) (hP : Waits t h (c j) j m z₁.1)
    (hI : (whole t h).sid = some I) {r : Response G × St (later G g)}
    (hr : r ∈ (step Task.plan (strict G g) (.reply (c j) y.2.broadcast (y.2.priv j)) z₁).support)
    (h' : z₁.1.hears (c j) y.2.broadcast (y.2.priv j) = some (.inr (.done κ))) {b} (eb : r.1 = .sent b) :
    At I (whole t h).afterCommit (some (2, [b])) j z₁.2.1.runs.length
      { m with prep := m.prep ++ List.Ico z₁.1.runs.length r.2.1.runs.length, online := m.online ++ List.Ico z₁.2.1.runs.length r.2.2.1.runs.length } r.2 ∧
      Through t h κ j r.2.1 := by
  obtain ⟨d, hd⟩ : ∃ d : Transcript G, d = whole t h := ⟨_, rfl⟩
  have hd' : d = ⟨t, y.2.broadcast :: (h.digest t).past⟩ := by simp [hd, whole, RoundLog.digest, e]
  rw [← hd] at hI ⊢
  have s₂ := (glob hG (planned G hG) (reached_steady (.reply (c j) y.2.broadcast (y.2.priv j)) _ hz r hr)).sane
  obtain ⟨-, a, ha, sa, da, -, lg, -⟩ := id hP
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
  have two : Before 2 (r.2.1.entryAt I' b' κ).flow := by
    obtain ⟨-, S, key, K, ht⟩ := hb
    obtain ⟨K', hK, -⟩ := Task.after_batch ht
    have : (r.2.1.entryAt I' b' κ).transcript.task = .batch t.holders key K' := (Transcript.after_t b'.transcript).trans (by rw [db, hd]; exact hK)
    simp only [Entry.flow, this]
    exact (load_two ..).2
  rw [← er] at h1 h5 len
  refine ⟨⟨_, List.getElem?_idxOf mem, List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, by simp [len, State.add]⟩), a₁, h1,
    h2.trans (by rw [← sa, hb']; rfl), h3, h4.trans ?_, fun _ e => by cases e; exact h5 b eb 2 (by decide) two⟩,
    c j, b', get, by rw [← sa, hb']; rfl, db.trans hd, by rw [hb']; rfl, by rw [hb'], by rw [← lg, hb']; rfl⟩
  show b'.transcript.afterCommit = _
  rw [db]
/-- The round over the commit point, where E is the set whose tags each signer tests. -/
theorem door_over (hG : G.Ok) (hb : t.Batch) (hz : Reached g z) {h : RoundLog G} (tied : Tied t h c m z.1) {l} {y : (Party G → Message G) × View G} {κ E} (e : h.rounds = l ++ [y])
    (hI : (whole t h).sid = some I) (tags : TagsStand t h y c E z.1)
    (hears : ∀ {m} {w : World G}, w.Sane Task.plan → TagsStand t h y c E w → ∀ j ∈ t.afterCommit.parties \ G.corrupt, Waits t h (c j) j m w →
      w.hears (c j) y.2.broadcast (y.2.priv j) = some (.inr (.done κ)) ∨ ∃ i, w.hears (c j) y.2.broadcast (y.2.priv j) = some (.inl (.complaint i))) :
    DoorL t.afterCommit I 2 (whole t h).afterCommit []
      (fun z => ∀ j ∈ t.afterCommit.parties \ G.corrupt, Through t h κ j z.1) h.last (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c m z := by
  have hρ := planned G hG
  have sub (j : Party G) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : j ∈ t.parties \ G.corrupt := by
    rw [Task.after_old] at hj
    exact mem_sdiff.2 ⟨Task.holders_subset _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  rw [(digest_gots (t := t) e).2.2.2]
  refine (Gives.gather (fun _ z' => Reached g z' ∧ TagsStand t h y c E z'.1) (fun j m z => Waits t h (c j) j m z.1)
    (fun j x m z => ∀ b, x.1 = .sent b → At I (whole t h).afterCommit (some (2, [b])) j x.2.2 m z ∧ Through t h κ j z.1)
    (fun j hj m z₁ hI₁ hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI₁ => have gr := free_grows hG hρ hf (glob hG hρ hI₁.1).sane; ⟨⟨reached_steady.free hf hI₁.1, hI₁.2.grows gr⟩,
      fun j _ y h b e => ⟨(h b e).1.keep gr.passed (spares_free hf) le.2.1 (h b e).1.choose_spec.2.1, (h b e).2.grows gr⟩⟩)
    ⟨hz, tags⟩ fun j hj => tied.runs j (sub j hj)).mono fun y m' z' ⟨le, _, said, hd, hp⟩ =>
      ⟨le, fun all j hj => let ⟨b, e⟩ := all j hj; (hp j hj b (heard_sent hd hj e)).2, fun j hj => ⟨nofun, fun b e _ => (hp j hj b (heard_sent hd hj e)).1⟩⟩
  have s₁ := (glob hG hρ hI₁.1).sane
  have gr := grows_step hG hρ s₁ hr
  have mv := moves_of hG hρ hr
  refine ⟨le_grown .., ⟨reached_steady _ _ hI₁.1 r hr, hI₁.2.grows gr⟩, fun b eb => ?_, fun j' hj' n => ⟨fun h => h.frame mv
    (fun r p e => n (tied_inj tied (sub j' hj') (sub j hj) (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), fun y h b e =>
      ⟨(h b e).1.keep gr.passed (spares_early (x := .reply _ _ _) nofun hr fun _ => True) (List.subset_append_left _ _) trivial, (h b e).2.grows gr⟩⟩⟩
  rcases hears s₁ hI₁.2 j hj hP with h' | ⟨i, h'⟩
  · exact pass_at hG hb e hI₁.1 hP hI hr h' eb
  · obtain ⟨-, a, ha, -⟩ := id hP
    obtain ⟨μ', hy⟩ := mv
    cases eb.symm.trans (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm
theorem door_passL (hG : G.Ok) (hb : t.Batch) (hz : Reached g z) {h : RoundLog G} (tied : Tied t h c m z.1) {i κ} (hi : i ∈ t.afterCommit.parties)
    (done : (t.plan.party t i).after h.gots = .done κ) (hI : (whole t h).sid = some I) :
    (t.slots ≠ 0 → h.rounds.length = 18) ∧ DoorL t.afterCommit I 2 (whole t h).afterCommit []
      (fun z => ∀ j ∈ t.afterCommit.parties \ G.corrupt, Through t h κ j z.1) h.last (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c m z := by
  have sane := (glob hG (planned G hG) hz).sane
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG hb.1
  have fm := (tied.formed l.length y (by simp [e])).congr (h' := { h with rounds := l }) (by simp [e])
  by_cases h0 : t.slots = 0
  · obtain ⟨-, σ, -, -, -, -, hσ, -⟩ := (tied.runs j₀ hj₀).run h0 sane e
    have st := (member_done h0).1 done
    have two : 2 ≤ l.length := by
      by_contra hn
      obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots, e]; omega)
      cases st.symm.trans hσ
    refine ⟨absurd h0, door_over hG hb hz tied e hI (tied_ready h0 sane e tied hσ j₀) fun s₁ tg j hj hP => ?_⟩
    rw [Task.after_plain h0] at hj
    exact (hears_tied h0 s₁ hb e fm (fun hl0 => by simp [hl0] at two) hj hP hσ (by rw [(sentAt_echo j₀ _ σ).1]; exact tg)).imp
      (fun h' => by rwa [(member_done h0).2 st] at h') fun ⟨i, _, h'⟩ => ⟨i, h'⟩
  have pok : Packed.Ok t := ⟨hG, hb.1, h0⟩
  obtain ⟨-, -, -, -, -, short, -⟩ := Packed.Name.waits_run pok sane e (tied.runs j₀ hj₀)
  obtain ⟨len, -, -, doneAt⟩ := Packed.Name.lock_done pok e short (Task.after_old t ▸ hi) done
  have echoed (j : Party G) (hj : j ∈ t.afterCommit.parties) : (Packed.sentAt t (h.digest t).reply j (l.length + 1)).echo = t.parties := by
    rw [Packed.sentAt_echo, if_pos (by omega), Packed.echo_holder (Task.after_old t ▸ hj)]
  refine ⟨fun _ => by simp [e, len], door_over hG hb hz tied e hI (echoed i hi ▸ Packed.Name.tied_ready pok sane e tied i) fun s₁ tg j hj hP => ?_⟩
  have hk := (mem_sdiff.1 hj).1
  exact (Packed.Name.hears_tied pok s₁ hb e fm (fun hl0 => by simp [hl0] at len)
    (mem_sdiff.2 ⟨Task.holders_subset _ (Task.after_old t ▸ hk), (mem_sdiff.1 hj).2⟩) hP (by rw [echoed j hk]; exact tg)).imp
    (fun h' => by rwa [doneAt j (Task.after_old t ▸ hk)] at h') fun ⟨i, _, h'⟩ => ⟨i, h'⟩

section
variable (t) (i : Party G) (S : Finset (Party G))
theorem seen_fly (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G β) (v x new opens c due) :
    seenAfterCommit t i S (.send s k) v x new opens c due = gather t v opens x >>= fun y =>
      let b := bodies y.2.1; let c := if new then fun j => (y.2.2 j).2 else c
      let names := t.sortedParties.filter fun j => ∃ d ∈ due, shownAt s b j ≠ codeword t.f d (G.point j)
      if (sortMessages t y.2.1 Sends S).Nonempty then pure (.inl (sortMessages t y.2.1 Sends S)) else
      if names ≠ [] then pure (.inl { blamed := names }) else
      (tested t s b).elim (pure (.inl { misfit := some (shownAt s b) })) fun f =>
        if s.echo = ∅ then pure (.inr (none, c, [⟨b, v, some f⟩])) else
          let v := formReply t s.spread y.1 b {}
          seenAfterCommit t i S (k v.broadcast (hubEntries s v i)) v (fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) false false c
            (if s.spread then some (f 0) else none) >>= fun r =>
              pure (r.map id fun q => (q.1, q.2.1, ⟨b, v, if s.lists then some f else none⟩ :: q.2.2)) := by
  rw [seenAfterCommit]
  congr 1
  funext ⟨a, w, at'⟩
  refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)
  change (match tested t s (bodies w) with | some f => _ | _ => _) = _
  cases tested t s (bodies w) <;> rfl
theorem seen_end (p : PostCommit G β) (b : Option β) (hp : p = .fail ∧ b = none ∨ ∃ b', p = .done b' ∧ b = some b') (v x new opens c due) :
    seenAfterCommit t i S p v x new opens c due = gather t v false x >>= fun y =>
      let z : Finding G := if b.isSome then sortMessages (t.among (t.parties \ t.signers)) y.2.1 Sends S else {}
      let f : Finding G := { z with disputes := (sortMessages t y.2.1 (fun _ => True) S).disputes }
      pure (if f.Nonempty then .inl f else .inr (b, c, [⟨bodies y.2.1, v, none⟩])) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨b', rfl, rfl⟩ <;> simp only [seenAfterCommit] <;> rfl
variable (g) in
/-- The rounds l are a path of the steps p at the coordinator. -/
def Path : PostCommit G β → List (RoundSeen G) → Option β → Bool → Option Vals → Prop
  | .ask x k, l, b, full, due => Path (k (x.at g)) l b full due
  | .send s k, sn :: l, b, full, due => (∀ j ∈ t.parties, ∀ d ∈ due, shownAt s sn.messages j = codeword t.f d (G.point j)) ∧
      ∃ f, tested t s sn.messages = some f ∧ if s.echo = ∅ then l = [] ∧ b = none ∧ full = true ∧ sn.fitted = some f else
      (∃ a, sn.view = formReply t s.spread a sn.messages {}) ∧ sn.fitted = (if s.lists then some f else none) ∧
        Path (k sn.view.broadcast (hubEntries s sn.view i)) l b full (if s.spread then some (f 0) else none)
  | .send .., [], _, _, _ => False
  | .done b', l, b, full, _ => b = some b' ∧ l.length = 1 ∧ full = false
  | .fail, l, b, full, _ => b = none ∧ l.length = 1 ∧ full = false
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
variable {i : Party G} {S : Finset (Party G)}
theorem late_ruleL (hG : G.Ok) (hJ : Stays g J) {Φ : List (RoundSeen G) → St (later G g) → Prop} (hΦ : ∀ l, Stays g (Φ l))
    (snap : ∀ l m z (c : Party G → ℕ), Reached g z → J z → (∀ j ∈ t.parties \ G.corrupt, At I (dAt d l.dropLast) (some (N, logs l j)) j (c j) m z) → Φ l z)
    (p : PostCommit G β) : ∀ {pre v x new opens c due m z}, Reached g z →
    DoorL t I N (dAt d pre) pre J v x new opens c m z → (pre ≠ [] → J z ∧ Φ pre z) → ((new = false ∧ opens = false ∧ pre ≠ []) ∨ ∃ f k, p.run g = .send f k) → Within (N - pre.length) p →
    Gives (strict G g) (seenAfterCommit t i S p v x new opens c due) m z fun y m' z' => m.Le m' ∧ ∀ q ∈ y.getRight?, J z' ∧
      ∃ full, Path g t i p q.2.2 q.1 full due ∧ (full = true → ∀ j ∈ t.parties \ G.corrupt,
        At I (dAt d (pre ++ q.2.2.dropLast)) (some (N, logs (pre ++ q.2.2) j)) j (q.2.1 j) m' z') ∧
      (full = false → Φ (pre ++ q.2.2.dropLast) z' ∧ ∀ j ∈ t.parties \ G.corrupt, At I (dAt d (pre ++ q.2.2.dropLast)) none j (q.2.1 j) m' z') := by
  have ends (p : PostCommit G β) (b : Option β) (hp : p = .fail ∧ b = none ∨ ∃ b', p = .done b' ∧ b = some b') {pre v x c due m z}
      (hz : Reached g z) (door : DoorL t I N (dAt d pre) pre J v x false false c m z) (h : J z ∧ Φ pre z) :
      Gives (strict G g) (seenAfterCommit t i S p v x false false c due) m z fun y m' z' => m.Le m' ∧ ∀ q ∈ y.getRight?, J z' ∧
        q.1 = b ∧ q.2.2.length = 1 ∧ Φ (pre ++ q.2.2.dropLast) z' ∧ ∀ j ∈ t.parties \ G.corrupt, At I (dAt d (pre ++ q.2.2.dropLast)) none j (q.2.1 j) m' z' := by
    rw [seen_end t i S p b hp]
    refine Gives.bind ((door.both hJ ⟨hz, h.1⟩ fun _ _ _ h h' => And.intro h h').both (hΦ pre) ⟨hz, h.2⟩ fun y m' z' h₁ ⟨h₂, le, _, h₃⟩ =>
      Gives.pure ⟨le, fun q hq => ?_⟩)
    focus
      cases Leaves.last_right hq
      simp only [List.dropLast_singleton, List.append_nil]
      exact ⟨h₂.2, trivial, rfl, h₁.2, fun j hj => (h₃ j hj).1 rfl⟩
  induction p with
  | done b =>
    rintro pre v x new opens c due m z hz door h (⟨rfl, rfl, ne⟩ | ⟨f, k, e⟩) -
    · exact (ends _ _ (.inr ⟨b, rfl, rfl⟩) hz door (h ne)).mono fun y m' z' h => ⟨h.1, fun q hq =>
        let ⟨h1, h2, h3, h4⟩ := h.2 q hq; ⟨h1, false, ⟨h2, h3, rfl⟩, nofun, fun _ => h4⟩⟩
    · cases e
  | fail =>
    rintro pre v x new opens c due m z hz door h (⟨rfl, rfl, ne⟩ | ⟨f, k, e⟩) -
    · exact (ends _ _ (.inl ⟨rfl, rfl⟩) hz door (h ne)).mono fun y m' z' h => ⟨h.1, fun q hq =>
        let ⟨h1, h2, h3, h4⟩ := h.2 q hq; ⟨h1, false, ⟨h2, h3, rfl⟩, nofun, fun _ => h4⟩⟩
    · cases e
  | ask y k ih =>
    intro pre v x new opens c due m z hz door h first wi
    rw [seenAfterCommit]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ hz door h first (wi _)
  | send s k ih =>
    intro pre v x new opens c due m z hz door _ _ wi
    rw [seen_fly]
    refine Gives.bind (door.both reached_steady hz fun y m₁ z₁ h₁ ⟨le, hj, h⟩ => ?_)
    refine ite_gives (fun _ => Gives.pure ⟨le, nofun⟩) fun h0 => ite_gives (fun _ => Gives.pure ⟨le, nofun⟩) fun nm => ?_
    have owed (j) (hj : j ∈ t.parties) (d) (hd : d ∈ due) : shownAt s (bodies y.2.1) j = codeword t.f d (G.point j) := by_contra fun n =>
      nm (List.ne_nil_of_mem (List.mem_filter.2 ⟨mem_list.2 hj, decide_eq_true ⟨d, hd, n⟩⟩))
    have sent {j} (hj : j ∈ t.parties \ G.corrupt) := all_sent h0 (mem_sdiff.1 hj).1
    have j₁ := hj fun j hj => ⟨_, sent hj⟩
    have at' (j) (hj : j ∈ t.parties \ G.corrupt) : At I (dAt d pre) (some (N, bodies y.2.1 j :: logs pre j)) j
        ((if new then fun j => (y.2.2 j).2 else c) j) m₁ z₁ := by
      have := (h j hj).2 _ (sent hj) wi.1
      cases new <;> exact this
    rcases e : tested t s (bodies y.2.1) with _ | f
    · exact Gives.pure ⟨le, nofun⟩
    refine ite_gives (fun e0 => Gives.pure ⟨le, fun q hq => ?_⟩) fun e0 => ?_
    · cases hq
      exact ⟨j₁, true, ⟨owed, f, e, by rw [if_pos e0]; exact ⟨rfl, rfl, rfl, rfl⟩⟩, fun _ j hj => by simpa [logs] using at' j hj, nofun⟩
    set v' := formReply t s.spread y.1 (bodies y.2.1) {}
    set sn : RoundSeen G := ⟨bodies y.2.1, v', if s.lists then some f else none⟩
    have at₁ (j) (hj : j ∈ t.parties \ G.corrupt) : At I (dAt d pre) (some (N, logs (pre ++ [sn]) j)) j
        ((if new then fun j => (y.2.2 j).2 else c) j) m₁ z₁ := by simpa [logs, sn] using at' j hj
    have dr := door_nextL hG hJ h₁ j₁ (l := pre ++ [sn]) (by simp) v' v' at₁
    rw [show (⟨(dAt d pre).task, v'.broadcast :: (dAt d pre).past⟩ : Transcript G) = dAt d (pre ++ [sn]) by simp [dAt, sn]] at dr
    refine Gives.bind ((ih _ _ (pre := pre ++ [sn]) h₁ dr (fun _ => ⟨j₁, snap _ m₁ z₁ _ h₁ j₁ (by simpa using at₁)⟩) (.inl ⟨rfl, rfl, by simp⟩)
      (by rw [List.length_append, List.length_singleton, Nat.cast_succ, ← tsub_tsub]; exact wi.2 _ _)).mono fun r m₂ z₂ h₂ =>
        Gives.pure ⟨le.trans h₂.1, fun q hq => ?_⟩)
    rcases r with r | r
    · cases hq
    cases hq
    obtain ⟨h3, full, pa, h4⟩ := h₂.2 r rfl
    have ne : r.2.2 ≠ [] := by
      generalize k v'.broadcast (hubEntries s v' i) = p at pa
      generalize (if s.spread then some (f 0) else none) = du at pa
      induction p with
      | ask x k ih => exact ih _ pa
      | send => intro e; rw [e] at pa; exact pa
      | done => exact List.ne_nil_of_length_eq_add_one pa.2.1
      | fail => exact List.ne_nil_of_length_eq_add_one pa.2.1
    refine ⟨h3, full, ⟨owed, f, e, by rw [if_neg e0]; exact ⟨⟨y.1, rfl⟩, rfl, pa⟩⟩, ?_⟩
    simpa only [List.dropLast_cons_of_ne_nil ne, List.append_assoc, List.singleton_append] using h4
end MoulinHelped.Fallback.Link
