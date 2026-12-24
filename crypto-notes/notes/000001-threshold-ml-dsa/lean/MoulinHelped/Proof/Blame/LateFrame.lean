import Common.Hops.Proof.LawVia
import MoulinHelped.Proof.Blame.GlobStep
import MoulinHelped.Proof.Blame.LateBase
import MoulinHelped.Proof.Simulation.Moves
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {m m' : CoordRuns G} {z z' : St (later G g)} {s s' : State G}

def State.Spares (K : ℕ → Prop) (s s' : State G) : Prop := s.Grows s' ∧ (∀ c < s.runs.length, K c → s'.runs[c]? = s.runs[c]?) ∧
  ∀ c < s.runs.length, K c → s'.fast.waits.lookup c = s.fast.waits.lookup c
theorem State.Spares.refl (K : ℕ → Prop) (s : State G) : s.Spares K s := ⟨.refl s, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem State.Spares.trans {K : ℕ → Prop} {s'' : State G} (h : s.Spares K s') (h' : s'.Spares K s'') : s.Spares K s'' :=
  ⟨h.1.trans h'.1, fun c hc k => (h'.2.1 c (hc.trans_le h.1.2.2) k).trans (h.2.1 c hc k),
    fun c hc k => (h'.2.2 c (hc.trans_le h.1.2.2) k).trans (h.2.2 c hc k)⟩
theorem State.Spares.mono {K K' : ℕ → Prop} (h : s.Spares K s') (e : ∀ c < s.runs.length, K' c → K c) : s.Spares K' s' :=
  ⟨h.1, fun c hc k => h.2.1 c hc (e c hc k), fun c hc k => h.2.2 c hc (e c hc k)⟩
theorem State.Spares.get {K : ℕ → Prop} (h : s.Spares K s') {c a} (k : K c) (ha : s.runs[c]? = some a) : s'.runs[c]? = some a :=
  (h.2.1 c (List.getElem?_eq_some_iff.1 ha).1 k).trans ha
theorem settle_side (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : (eval g (State.settle realHooks c p s)).2.fast = s.fast := by
  induction p generalizing s with
  | done b => rfl
  | fail => rfl
  | send f k => rw [State.settle]; cases s.runs[c]? <;> rfl
  | ask x k ih =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      simp only [Option.elim, realHooks, id, eval_bind, eval_serve]
      exact (ih (x.at g) _).trans (by cases x <;> rfl)
theorem spares_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : s.Spares (· ≠ c) (eval g (State.settle realHooks c p s)).2 :=
  ⟨(settle_frame c p s).1, fun c' _ => (settle_frame c p s).2.2 c', fun _ _ _ => by rw [settle_side]⟩
theorem spares_put (c : ℕ) (a : OnlineRun G) : s.Spares (· ≠ c) (s.put c a) :=
  ⟨⟨List.Subset.refl _, List.Subset.refl _, List.length_set.ge⟩, fun _ _ h => List.getElem?_set_ne (Ne.symm h), fun _ _ _ => rfl⟩
theorem spares_add (K : ℕ → Prop) (a : OnlineRun G) : s.Spares K (s.add a) :=
  ⟨⟨List.Subset.refl _, List.Subset.refl _, by simp [State.add]⟩, fun _ hc _ => List.getElem?_append_left hc, fun _ _ _ => rfl⟩
theorem spares_waved (c : ℕ) (a : OnlineRun G) (pool ts msg) : s.Spares (· ≠ c) (s.waved c a pool ts msg) :=
  ⟨⟨List.Subset.refl _, List.Subset.refl _, by simp [State.waved]⟩, fun _ hc h =>
    (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_ne (Ne.symm h)), fun _ _ _ => rfl⟩
theorem spares_briefed (c : ℕ) (a : OnlineRun G) (pool ts msg) : s.Spares (· ≠ c) (s.briefed c a pool ts msg) :=
  ⟨⟨List.Subset.refl _, List.Subset.refl _, by simp [State.briefed]⟩, fun _ hc h =>
    (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_ne (Ne.symm h)), fun _ _ _ => rfl⟩
theorem spares_new {K : ℕ → Prop} (h : s.Spares K s') (p : PostCommit G (Option ReadyBatch)) :
    s.Spares K (eval g (State.settle realHooks s.runs.length p s')).2 :=
  ⟨h.1.trans (settle_frame _ p s').1, fun c hc k => ((settle_frame _ p s').2.2 c hc.ne).trans (h.2.1 c hc k),
    fun c hc k => by rw [settle_side]; exact h.2.2 c hc k⟩
theorem lookup_filter_ne {α : Type} {c c' : ℕ} (h : c' ≠ c) (w : List (ℕ × α)) : (w.filter (·.1 ≠ c)).lookup c' = w.lookup c' := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    obtain ⟨a, b⟩ := y
    by_cases hac : a = c
    · subst hac
      rw [List.filter_cons_of_neg (by simp), ih]
      simp only [List.lookup, beq_eq_false_iff_ne.2 h]
    · rw [List.filter_cons_of_pos (by simpa using hac)]
      simp only [List.lookup]
      rw [ih]
theorem spares_onward {c : ℕ} {a : OnlineRun G} (r : Broadcast G) : s.Spares (· ≠ c) (s.onward c a r) :=
  ⟨⟨List.Subset.refl _, List.Subset.refl _, List.length_set.ge⟩, fun _ _ h => List.getElem?_set_ne (Ne.symm h),
    fun _ _ h => lookup_filter_ne h _⟩
theorem padded_keeps (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    ∀ r ∈ (fixed g (State.padded a f x s)).support, r.2.runs = s.runs ∧ r.2.tags = s.tags ∧ r.2.stored = s.stored ∧
      r.2.fast.waits = s.fast.waits := by
  intro r hr
  unfold State.padded at hr
  split_ifs at hr
  · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, -, hr⟩ := hr
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨rfl, rfl, rfl, rfl⟩
theorem spares_brief (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) :
    ∀ u ∈ (fixed g (State.fastSettle realHooks c x p s)).support, s.Spares (· ≠ c) u.2 := by
  induction p generalizing s with
  | ask z k ih =>
    intro u hu
    rw [State.fastSettle] at hu
    cases ha : s.runs[c]? with
    | none => rw [ha, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _ _
    | some a =>
      rw [ha, Option.elim] at hu
      simp only [realHooks, id, fixed_bind, fixed_eval g (noDraw_serve' a z), eval_serve, PMF.pure_bind] at hu
      obtain ⟨e1, e2⟩ := served_spec (s := s) a z (z.at g)
      refine State.Spares.trans ⟨e2, fun c' _ _ => by rw [e1], fun _ _ _ => ?_⟩ (ih _ _ u hu)
      cases z <;> rfl
  | send f k =>
    intro u hu
    rw [State.fastSettle] at hu
    cases ha : s.runs[c]? with
    | none => rw [ha, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _ _
    | some a =>
      rw [ha, Option.elim, fixed_map, PMF.mem_support_map_iff] at hu
      obtain ⟨r, hr, rfl⟩ := hu
      obtain ⟨e1, e2, e3, e4⟩ := padded_keeps a f x s r hr
      refine ⟨⟨by rw [e2], by rw [e3], by simp [e1]⟩,
        fun c' _ h => by simp [List.getElem?_set_ne (Ne.symm h), e1], fun c' _ h => ?_⟩
      simp only [List.lookup, e4, beq_eq_false_iff_ne.2 h]
  | done b =>
    intro u hu
    rw [show State.fastSettle realHooks c x (.done b) s = pure (.quiet, s) by rw [State.fastSettle] <;> nofun, fixed_pure,
      PMF.mem_support_pure_iff] at hu
    subst hu; exact .refl _ _
  | fail =>
    intro u hu
    rw [show State.fastSettle realHooks c x .fail s = pure (.quiet, s) by rw [State.fastSettle] <;> nofun, fixed_pure,
      PMF.mem_support_pure_iff] at hu
    subst hu; exact .refl _ _
def OnlineMove.Names : OnlineMove G → ℕ → Prop
  | .next c .., c' | .sign c .., c' | .fastSign c .., c' | .fastNext c .., c' => c' = c
  | _, _ => False
theorem spares_answer_mem (x : OnlineMove G) (s : State G) :
    ∀ u ∈ (fixed g (State.answer realHooks x s)).support, s.Spares (¬ x.Names ·) u.2 := by
  intro u hu
  cases x with
  | ora z =>
    rw [State.answer, fixed_map, PMF.mem_support_map_iff] at hu
    obtain ⟨y, -, rfl⟩ := hu
    exact .refl _ _
  | look => rw [State.answer, fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _ _
  | next c r p =>
    rw [fixed_eval g (noDraw_answer _ _), PMF.mem_support_pure_iff] at hu
    subst hu
    rw [answer_next]
    split
    · exact .refl _ _
    · split
      · exact .refl _ _
      · exact spares_put _ _
      · exact (spares_put _ _).trans (spares_settle ..)
  | sign c ts msg =>
    rw [fixed_eval g (noDraw_answer _ _), PMF.mem_support_pure_iff] at hu
    subst hu
    rw [answer_wave]
    split
    · exact .refl _ _
    · split
      · split_ifs
        · exact spares_new (spares_waved ..) _
        · exact .refl _ _
      · exact .refl _ _
  | fastSign c ts msg x =>
    rw [answer_brief] at hu
    split at hu
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _ _
    · rename_i a _
      split at hu
      · split_ifs at hu
        · have h2 := (spares_brief _ _ _ _ u hu).mono (K' := fun c' => c' ≠ c ∧ c' < s.runs.length) fun _ _ h => Nat.ne_of_lt h.2
          exact (((spares_briefed (s := s) c a _ ts msg).mono (K' := fun c' => c' ≠ c ∧ c' < s.runs.length) fun _ _ h => h.1).trans
            h2).mono fun c' hc h => ⟨h, hc⟩
        · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _ _
      · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _ _
  | fastNext c r x =>
    rw [answer_onward] at hu
    split at hu
    · exact (spares_onward r).trans (spares_brief _ _ _ _ u hu)
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _ _
  | peek c r =>
    simp only [State.answer] at hu
    split at hu
    · rw [fixed_map, PMF.mem_support_map_iff] at hu; obtain ⟨_, -, rfl⟩ := hu; exact .refl _ _
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hu; subst hu; exact .refl _ _
theorem spares_answer (x : OnlineMove G) (s : State G) (hx : x.Plain := by trivial) :
    s.Spares (¬ x.Names ·) (eval g (State.answer realHooks x s)).2 :=
  spares_answer_mem x s _ (by rw [fixed_eval g (noDraw_answer x s hx)]; exact (PMF.mem_support_pure_iff _ _).2 rfl)

theorem enter_eval {e : Entry G} {r} (h : r ∈ (fixed g (State.enter realHooks e s)).support) :
    ∃ u ∈ (fixed g (e.draw realHooks)).support, r = eval g (State.settle realHooks s.runs.length e.flow (s.add (e.run s u))) := by
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨u, hu, h⟩ := h
  rw [fixed_eval g (noDraw_settle ..), PMF.mem_support_pure_iff] at h
  exact ⟨u, hu, h⟩
theorem spares_enter (K : ℕ → Prop) {e : Entry G} {r} (h : r ∈ (fixed g (State.enter realHooks e s)).support) : s.Spares K r.2 := by
  obtain ⟨u, -, rfl⟩ := enter_eval h
  exact spares_new (spares_add K _) _
theorem spares_early {x : Move G} {r} (hx : ∀ y, x ≠ .online y) (h : r ∈ (step Task.plan (strict G g) x z).support) (K : ℕ → Prop) :
    z.2.1.Spares K r.2.2.1 := by
  have still (h : Still z r.2) : z.2.1.Spares K r.2.2.1 := by rw [h.above]; exact .refl _ _
  cases x with
  | online y => exact absurd rfl (hx y)
  | reply c r' p => exact (strict_reply h).elim (still ·.1) fun ⟨_, _, _, _, h⟩ => spares_enter K h.enter
  | look => cases (PMF.mem_support_pure_iff ..).1 (step_look (z := z) Task.plan ▸ h); exact .refl _ _
  | abort c =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_stop] at h
    rw [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).2]; exact .refl _ _
  | start j t =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_start] at h
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 hu
    rw [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).2]; exact .refl _ _
theorem spares_free (h : Free (strict G g) m z z') : z.2.1.Spares (· ∈ m.online) z'.2.1 := by
  induction h with
  | refl => exact .refl _ _
  | tail _ h ih =>
    obtain ⟨x, hx, y, hy⟩ := h
    refine ih.trans ?_
    by_cases e : ∃ y, x = .online y
    · obtain ⟨x, rfl⟩ := e
      obtain ⟨u, hu, e⟩ := late_mem hy
      rw [show _ = u.2 from congrArg (·.2.2.1) e]
      refine (spares_answer_mem x _ u hu).mono fun c _ hc hn => hx ?_
      cases x <;> first | exact hn.elim | exact hn ▸ hc
    · exact spares_early (fun y e' => e ⟨y, e'⟩) hy _

variable {K : ℕ → Prop} {t : Task G} {o : Party G → OutputShares} {d : Transcript G} {j : Party G} {c : ℕ} (h : s.Spares K s')
  (le : m.online ⊆ m'.online)
include h le
theorem Rests.keep {b} (h₀ : Rests o d j c b m s) (k : K c) : Rests o d j c b m' s' :=
  let ⟨hc, a, ha, h'⟩ := h₀
  ⟨le hc, a, h.get k ha, h'⟩
theorem Settled.keep {p x} (h₀ : Settled o d j c p x m s) (k : K c) : Settled o d j c p x m' s' := by
  obtain ⟨hc, a, ha, h1, h2, h3, h4⟩ := h₀
  refine ⟨le hc, a, h.get k ha, h1, h2, h3, ?_⟩
  cases p with
  | send f k => exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, fun e => h.1.1 (h4.2.2.2.2 e)⟩
  | _ => exact h4
theorem Framed.keep {fr : Frame G} (h₀ : Framed o j fr m s) (k : ∀ y ∈ fr, y.1 j ∈ m.online → K (y.1 j)) : Framed o j fr m' s' :=
  fun y hy => (h₀ y hy).keep h le (k y hy (h₀ y hy).1)
theorem Raw.keep {new opens fr P p x S} (h₀ : Raw t g o d j c new opens fr P p x m s S) (k : c ∈ m.online → K c)
    (k' : ∀ y ∈ fr, y.1 j ∈ m.online → K (y.1 j)) : Raw t g o d j c new opens fr P p x m' s' S :=
  h₀.imp_right (Or.imp (fun h₁ => ⟨h₁.1, fun e => ⟨(h₁.2 e).1, (h₁.2 e).2.1.keep h le k', (h₁.2 e).2.2.keep h le (k (h₁.2 e).2.2.1)⟩⟩)
    fun h₁ => ⟨h₁.1, h₁.2.1.keep h le k', h₁.2.2.keep h le (k h₁.2.2.1)⟩)
omit h le
theorem Raw.spared {new opens fr P p x S} (h₀ : Raw t g o d j c new opens fr P p x m s S) (h : s.Spares (· ∈ m.online) s')
    (le : m.online ⊆ m'.online) : Raw t g o d j c new opens fr P p x m' s' S := h₀.keep h le id fun _ _ => id
theorem Raw.free {new opens fr P p x S} (h₀ : Raw t g o d j c new opens fr P p x m z.2.1 S) (hf : Free (strict G g) m z z')
    (le : m.Le m') : Raw t g o d j c new opens fr P p x m' z'.2.1 S := h₀.spared (spares_free hf) le.2.1
end MoulinHelped
