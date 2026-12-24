import MoulinMajority.Adaptive.Proof.MoreForms
import MoulinMajority.Adaptive.Proof.MoreCommit
import MoulinMajority.Adaptive.Proof.MoreOnline
/-! # The invariant while the state before the commit point grows -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {w₁ : World G} {no k c : ℕ} {t : Task G} {Rv Rv' : ℕ → Prop} {v : OutputShares} {I : SessionId G} {a b : PrepRun G} {κ : PrepResult G}

theorem prefix_get {α : Type} {m m' : List α} (h : m <+: m') {i : ℕ} {x : α} (e : m[i]? = some x) : m'[i]? = some x := by
  obtain ⟨u, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
theorem prefix_back {α : Type} {m m' : List α} (h : m <+: m') {i : ℕ} (lt : i < m.length) : m'[i]? = m[i]? := by
  obtain ⟨u, rfl⟩ := h
  exact List.getElem?_append_left lt
theorem Within.widen (h : Within t Rv v) (le : ∀ τ, Rv τ → Rv' τ) : Within t Rv' v := fun x => by
  have z : room t Rv x = 0 → v x = cut (room t Rv' x) (v x) := fun e => by
    rw [h x, e]; funext i; simp [cut]
  have s : room t Rv' x = room t Rv x → v x = cut (room t Rv' x) (v x) := fun e => e ▸ h x
  by_cases a : t.attempts = 0
  · exact s (by simp only [room, a, if_true])
  · cases x <;> first | (refine s ?_; simp only [room, a, if_false]; done) | skip
    all_goals
      rename_i τ
      by_cases r : Rv τ
      · exact s (by simp only [room, a, r, le τ r, if_false, if_true])
      · exact z (by simp only [room, a, r, if_false])
theorem after_task (d : Transcript G) : d.afterCommit.task = d.task.afterCommit := by
  unfold Transcript.afterCommit
  split_ifs with h
  · rcases d with ⟨_ | ⟨S, key, K, _ | k, w⟩ | _, past⟩ <;> first | rfl | cases h
  · rfl
theorem Told.grows (gr : w.Grows w₁) {τ : ℕ} (h : Told w no τ) : Told w₁ no τ := by
  obtain ⟨I, hI, a, ha, sid, κ, kept, told⟩ := h
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  obtain ⟨b, hb, -, task, past, -, -, -, res, -⟩ := gr.runs c a hc
  have ne : a.transcript.past ≠ [] := fun e => by simp [Transcript.sid, e] at sid
  refine ⟨I, prefix_get gr.passed hI, b, List.mem_of_getElem? hb, (sid_of_suffix task past ne).trans sid, κ, ?_, told⟩
  rw [Option.mem_def, res (by rw [kept]; rfl)]; exact kept
theorem Stand.Tidy.tasks (h : z.Tidy) : ∀ I ∈ z.w.committed, I.1.1.Ok := fun I hI => by
  letI := Bad.of z.fallen
  obtain ⟨a, ha, sid, -⟩ := (h.tidy.passed.2 I.1).1 (List.mem_map_of_mem hI)
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  exact sid_task sid ▸ (h.tidy.runs c a hc).task.1
theorem Inv.mid (h : Inv g P j ω z n l) : Mid g P j ω z.w z.s n l := ⟨Stand.Tidy.tasks h.sane.toTidy, h.fed, h.signer, h.live⟩
theorem Lively.grows {b : OnlineRun G} (h : Lively g ω D w n l b) (gr : w.Grows w₁) (len : n.moved.length = w.committed.length)
    (pre : n.moved <+: n₁.moved) (ri : Rises G w.committed.length l l₁) : Lively g ω D w₁ n₁ l₁ b := by
  obtain ⟨I, hI, task, seat, wide⟩ := h.home
  have lt := (List.getElem?_eq_some_iff.1 hI).1
  refine ⟨⟨I, prefix_get gr.passed hI, task, seat, fun m y hy => wide m y ?_⟩, fun k hk => ?_, fun pool e => ?_⟩
  · rwa [Option.mem_def, prefix_back pre (len ▸ lt)] at hy
  · obtain ⟨lev, le, safe⟩ := h.wait k hk
    exact ⟨lev, le.trans (ri.levels lt), fun r e => (safe r e).mono fun _ => Told.grows gr⟩
  · exact ⟨(h.ready pool e).1, fun τ x => ((h.ready pool e).2 τ x).grows gr⟩
theorem Fed.old (h : Fed ω w n) (gr : w.Grows w₁) (pre : n.moved <+: n₁.moved) (lt : no < w.committed.length) :
    ∀ I ∈ w₁.committed[no]?, ∀ y ∈ n₁.moved[no]?, (w₁.tables.reverse.map (·.1)).idxOf? I.1 = some y.k ∧ y.crew = I.1.1.parties ∧
      (I.1.1.receivers ≠ ∅ → y.total = 0) ∧ Within I.1.1 (Told w₁ no) y.total := fun I hI y hy => by
  rw [Option.mem_def, prefix_back gr.passed lt] at hI
  rw [Option.mem_def, prefix_back pre (h.length ▸ lt)] at hy
  obtain ⟨i, cr, fl, wi⟩ := h.moved no I hI y hy
  letI := Bad.of (G := G) ∅
  exact ⟨idxOf_suffix gr.tables i, cr, fl, wi.widen fun _ => Told.grows gr⟩
theorem later_of (pre : n.moved <+: n₁.moved) (ri : Rises G w.committed.length l l₁) : Later g w n l n₁ l₁ :=
  ⟨ri, fun _ _ _ y hy => ⟨y, prefix_get pre hy, rfl, rfl, by rw [sub_self]; exact .zero⟩⟩
theorem Later.trans {n₂ : Notes G} {l₂ : List KeyState} (h : Later g w n l n₁ l₁) (h' : Later g w₁ n₁ l₁ n₂ l₂) (pre : w.committed <+: w₁.committed) :
    Later g w n l n₂ l₂ := by
  refine ⟨fun key no lt => (h.rises key no lt).trans (h'.rises key no (lt.trans_le pre.length_le)), fun no I hI y hy => ?_⟩
  obtain ⟨y₁, h₁, k₁, o₁, d₁⟩ := h.moved no I hI y hy
  obtain ⟨y₂, h₂, k₂, o₂, d₂⟩ := h'.moved no I (prefix_get pre hI) y₁ h₁
  refine ⟨y₂, h₂, k₂.trans k₁, o₂.trans o₁, ?_⟩
  have := (d₂.mono (h.rises.levels (List.getElem?_eq_some_iff.1 hI).1)).add d₁
  rwa [sub_add_sub_cancel] at this
theorem inv_of (fit : G.Fit) (h : Inv g P j ω z n l) (st : z.Steps z₁) (ok : ¬ z.Spoils z₁) (m : Mid g P j ω z₁.w z₁.s n₁ l₁) : Inv g P j ω z₁ n₁ l₁ :=
  ⟨(congrArg List.toFinset st.1).subset.trans h.sub, h.sane.step fit st, m.fed, m.signer, m.live, h.clean.step fit h.sane.toTidy st ok⟩
/-- The state before the commit point grows, with no new commit. -/
theorem Mid.still (h : Mid g P j ω w s n l) (gr : w.Grows w₁) (cm : w₁.committed = w.committed) (mv : n₁.moved = n.moved)
    (co : n₁.coins = (List.range w₁.tables.length).map ω) (re : redo w₁ ω = w₁) : Mid g P j ω w₁ s n₁ l :=
  ⟨cm ▸ h.tasks, ⟨co, re, cm ▸ h.fed.zero, by rw [cm, mv, h.fed.length], fun no I hI =>
    h.fed.old gr (mv ▸ List.prefix_rfl) (cm ▸ (List.getElem?_eq_some_iff.1 hI).1) I hI⟩, h.signer,
    fun b hb => (h.live b hb).grows gr h.fed.length (mv ▸ List.prefix_rfl) fun _ _ _ => le_rfl⟩
theorem gap_grows (pre : w.committed <+: w₁.committed) (mv : n.moved <+: n₁.moved) (len : n.moved.length = w.committed.length)
    (lt : no < w.committed.length) : gap P j ω' tot w₁ n₁ no = gap P j ω' tot w n no := by
  funext i; simp only [gap, prefix_back pre lt, prefix_back mv (len ▸ lt)]
theorem lifted_grows (h : Mid g P j ω w s n l) (near : s = lifted (gap P j ω' tot w n) s') (pre : w.committed <+: w₁.committed) (mv : n.moved <+: n₁.moved) :
    s = lifted (gap P j ω' tot w₁ n₁) s' := by
  refine near.trans ?_
  simp only [lifted, State.mk.injEq, and_true]
  refine List.map_congr_left fun b hb => ?_
  obtain ⟨I, hI, -⟩ := (h.live { b with own := (b.own.1, b.own.2 + gap P j ω' tot w n b.own.1 b.party) } (by rw [near]; exact List.mem_map_of_mem hb)).home
  rw [gap_grows pre mv h.fed.length (List.getElem?_eq_some_iff.1 hI).1]
theorem Goal.ends (goal : Goal g P j ω ω' tot zf nf lf) (t : Toward g P zf nf z n l) : Ends g tot z.w n l := fun no I hI y hy => by
  obtain ⟨yf, hf, -, -, d⟩ := t.moved no I hI y hy
  rwa [goal.pact.total no yf hf]
theorem taken_redo {r : Broadcast G} {p : Private G} (h : z.Tidy) (ha : z.w.runs[c]? = some a) (co : n.coins.length = z.w.tables.length)
    (e : z'.falls = z.falls) (e' : z'.w = redo z.w ω') (co' : n'.coins = (List.range z.w.tables.length).map ω') : let u := taken ω z n c a r p
    taken ω' z' n' c (redoRun z.w ω' a) r p = (redo u.1 ω', { n' with coins := (List.range u.1.tables.length).map ω' }, redoRun u.1 ω' u.2.2) := by
  letI := Bad.of z.fallen
  have fallen : z'.fallen = z.fallen := congrArg List.toFinset e
  have idx (a) (ha : a ∈ z.w.runs) (hp : a.transcript.past ≠ []) : (z.w.index a.transcript).isSome :=
    let ⟨_, e⟩ := index_of h.tidy ha hp; e ▸ rfl
  have dr := drawn_redo (ω := ω) (n := n) ⟨a.transcript.task, r :: a.transcript.past⟩ idx co'
  unfold taken
  rw [names_redo e e', fallen]
  simp only [e', redoRun_transcript, dr, Prod.mk.injEq, true_and]
  generalize hu : drawnAt ω z.w n ⟨a.transcript.task, r :: a.transcript.past⟩ = u
  have suf : z.w.tables <:+ u.1.tables := by
    rw [← hu]; unfold drawnAt; split
    · split_ifs; exacts [List.suffix_rfl, List.suffix_cons _ _]
    · exact List.suffix_rfl
  obtain ⟨k, index⟩ : ∃ k, u.1.index ⟨a.transcript.task, r :: a.transcript.past⟩ = some k := by
    obtain ⟨I, sid⟩ : ∃ I, Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I := by
      simp only [Transcript.sid, List.getLast?_cons, Option.map_some]; exact ⟨_, rfl⟩
    have : I ∈ u.1.tables.reverse.map (·.1) := by
      rw [← hu, List.map_reverse, List.mem_reverse]; simp only [drawnAt, sid]
      split_ifs with x
      · obtain ⟨y, hy, e⟩ := List.lookup_isSome_iff.1 x
        exact List.mem_map.2 ⟨y, hy, (beq_iff_eq.1 e).symm⟩
      · exact List.mem_cons_self
    rw [World.index, sid]; exact Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 this)
  have lt : k < u.1.tables.length := by
    obtain ⟨I, -, i⟩ := Option.bind_eq_some_iff.1 index
    simpa using (List.idxOf?_eq_some_iff.1 i).1
  have same : redoRun z.w ω' a = redoRun u.1 ω' a := by
    by_cases hp : a.transcript.past = []
    · exact redoRun_congr (by simp [World.index, Transcript.sid, hp])
    · obtain ⟨k, e⟩ := index_of h.tidy (List.mem_of_getElem? ha) hp
      exact redoRun_congr (by rw [e, index_suffix suf e])
  rw [same]
  exact heard_redo (n' := { n' with coins := (List.range u.1.tables.length).map ω' }) index lt rfl fun d => if_neg d
end MoulinMajority.Adaptive.More
