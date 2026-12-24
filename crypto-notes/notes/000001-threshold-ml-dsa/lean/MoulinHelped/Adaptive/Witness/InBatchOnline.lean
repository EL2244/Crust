import MoulinHelped.Adaptive.Witness.Falls
import MoulinHelped.Adaptive.Witness.Same
/-! # After an early fall: the steps after the commit point

The state s is that of the static game with no corrupt party, and s' that of the game in which j has fallen. Runs of j are missing in s',
so f gives the number in s' of each run of another party. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Early
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} {g : Tables} {j : Party G} {f : ℕ → ℕ} {B : List (Party G × KeyInfo × Vals)} {s s' : State G}

theorem host_online [Bad] (x : OnlineMove G) (w : World G) (s : State G) :
    host real (.online x) (w, s) = (fun y => (y.1, w, y.2)) <$> State.answer realHooks x s := by
  simp only [host, answer, StateT.run_map, Functor.map_map]; rfl
/-- The private part that spoils each tag that fails in the static game. -/
def spoil (a : OnlineRun G) (tags : List (Tag G)) (r : Broadcast G) (p : Private G) : Private G := { p with spoiled := {i | i ∈ p.spoiled ∨ ∀ τ ∈ tags,
  ¬ (τ.1 = i ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = a.log.head?.elim r.list (fun y => if y.1.spread then p.received false else r.list) i)} }
theorem take_spoil (a : OnlineRun G) {tags tags' : List (Tag G)} (h : ∀ e ∈ tags, e.1 ≠ j → e ∈ tags') (r : Broadcast G) (p : Private G) :
    @Run.take (Bad.of {j}) G _ _ _ _ _ a tags' (fun _ => False) r (spoil a tags r p) = @Run.take (Bad.of (G := G) ∅) G _ _ _ _ _ a tags (fun _ => False) r p := by
  unfold Run.take
  refine bind_congr fun k => ?_
  cases e : a.log.head? with
  | none => rfl
  | some y =>
    refine congrArg (fun S : Finset (Party G) => some (if y.1.lists ∧ (if y.1.spread then p.received false else r.list) a.party ≠ y.2.entry a.party
      then Sum.inl Response.quiet else S.min.elim (.inr (k r (if y.1.spread then p.received false else r.list))) (.inl <| .complaint ·))) ?_
    ext i
    simp only [mem_filter, spoil, e, Option.elim_some, corrupt_at, mem_univ, true_and, false_or, notMem_empty, not_false_eq_true, mem_singleton]
    exact and_congr_right fun _ => ⟨fun u => u.elim id fun u => .inr fun t m w => u.2 t (h t m (w.1 ▸ u.1)) w, .inl⟩
structure At (j : Party G) (B : List (Party G × KeyInfo × Vals)) (f : ℕ → ℕ) (s s' : State G) : Prop where
  runs : ∀ (c : ℕ) a, s.runs[c]? = some a → a.party ≠ j → s'.runs[f c]? = some a
  inj : ∀ (c c' : ℕ) a a', s.runs[c]? = some a → s.runs[c']? = some a' → a.party ≠ j → a'.party ≠ j → f c = f c' → c = c'
  tags : ∀ e ∈ s.tags, e.1 ≠ j → e ∈ s'.tags
  stored : s'.stored.filter (·.1 ≠ j) = s.stored.filter (·.1 ≠ j)
  reports : ∀ e ∈ s.reports, e.1 ≠ j → e ∈ s'.reports
  mine : ∀ y ∈ s'.stored, y.1 = j → y ∈ B
  sessions : s'.sessions ⊆ s.sessions
theorem At.spent (h : At j B f s s') (n : ℕ) : At j B f { s with attemptsSpent := n } s' := ⟨h.runs, h.inj, h.tags, h.stored, h.reports, h.mine, h.sessions⟩
theorem of_set {α} {l : List α} {c i : ℕ} {b a : α} (e : (l.set c b)[i]? = some a) : i = c ∧ a = b ∨ i ≠ c ∧ l[i]? = some a := by
  by_cases u : c = i
  · subst u
    rw [List.getElem?_set_self'] at e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact .inl ⟨rfl, rfl⟩
  · rw [List.getElem?_set_ne u] at e; exact .inr ⟨Ne.symm u, e⟩
theorem of_add {α} {l : List α} {i : ℕ} {b a : α} (e : (l ++ [b])[i]? = some a) : i = l.length ∧ a = b ∨ i < l.length ∧ l[i]? = some a := by
  rcases lt_or_ge i l.length with u | u
  · rw [List.getElem?_append_left u] at e; exact .inr ⟨u, e⟩
  · rw [List.getElem?_append_right u] at e
    have := (List.getElem?_eq_some_iff.1 e).1
    exact .inl ⟨by simp at this; omega, List.mem_singleton.1 (List.mem_of_getElem? e)⟩
/-- A run of j changes or begins, and tags of j are added, in s alone. -/
theorem At.setMine (h : At j B f s s') {c} {b : OnlineRun G} (hb : b.party = j) {l : List (Tag G)} (hl : ∀ e ∈ l, e.1 = j) :
    At j B f { s with runs := s.runs.set c b, tags := l ++ s.tags } s' :=
  have k {i a} (e : (s.runs.set c b)[i]? = some a) (n : a.party ≠ j) : s.runs[i]? = some a := (of_set e).elim (fun u => absurd (u.2 ▸ hb) n) (·.2)
  ⟨fun i a e n => h.runs i a (k e n) n, fun i i' a a' e e' n n' => h.inj i i' a a' (k e n) (k e' n') n n',
    fun e m n => (List.mem_append.1 m).elim (fun u => absurd (hl e u) n) fun u => h.tags e u n, h.stored, h.reports, h.mine, h.sessions⟩
theorem At.addMine (h : At j B f s s') {b : OnlineRun G} (hb : b.party = j) : At j B f { s with runs := s.runs ++ [b] } s' :=
  have k {i a} (e : (s.runs ++ [b])[i]? = some a) (n : a.party ≠ j) : s.runs[i]? = some a := (of_add e).elim (fun u => absurd (u.2 ▸ hb) n) (·.2)
  ⟨fun i a e n => h.runs i a (k e n) n, fun i i' a a' e e' n n' => h.inj i i' a a' (k e n) (k e' n') n n', h.tags, h.stored, h.reports, h.mine, h.sessions⟩
theorem At.set (h : At j B f s s') {c} {a : OnlineRun G} (ha : s.runs[c]? = some a) (n : a.party ≠ j) (b : OnlineRun G) (l : List (Tag G)) :
    At j B f { s with runs := s.runs.set c b, tags := l ++ s.tags } { s' with runs := s'.runs.set (f c) b, tags := l ++ s'.tags } := by
  refine ⟨fun i x e m => ?_, fun i i' x x' e e' m m' q => ?_, fun e m n => List.mem_append.2 ((List.mem_append.1 m).imp_right fun u => h.tags e u n),
    h.stored, h.reports, h.mine, h.sessions⟩
  · obtain ⟨rfl, rfl⟩ | ⟨u, e⟩ := of_set e
    · exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 (h.runs _ a ha n)).1
    · exact (List.getElem?_set_ne fun q => u (h.inj _ _ _ _ ha e n m q).symm).trans (h.runs i x e m)
  · obtain ⟨u, -⟩ | ⟨-, d⟩ := of_set e <;> obtain ⟨u', -⟩ | ⟨-, d'⟩ := of_set e'
    exacts [u.trans u'.symm, h.inj _ _ _ _ (u ▸ ha) d' n m' q, h.inj _ _ _ _ d (u' ▸ ha) m n q, h.inj _ _ _ _ d d' m m' q]
theorem At.add (h : At j B f s s') (b : OnlineRun G) :
    At j B (update f s.runs.length s'.runs.length) { s with runs := s.runs ++ [b] } { s' with runs := s'.runs ++ [b] } := by
  have lt {i x} (e : s.runs[i]? = some x) (m : x.party ≠ j) : f i < s'.runs.length := (List.getElem?_eq_some_iff.1 (h.runs i x e m)).1
  refine ⟨fun i x e m => ?_, fun i i' x x' e e' m m' q => ?_, h.tags, h.stored, h.reports, h.mine, h.sessions⟩
  · obtain ⟨rfl, rfl⟩ | ⟨u, e⟩ := of_add e
    · simp
    · rw [update_of_ne u.ne]; exact (List.getElem?_append_left (lt e m)).trans (h.runs i x e m)
  · obtain ⟨u, -⟩ | ⟨u, d⟩ := of_add e <;> obtain ⟨u', -⟩ | ⟨u', d'⟩ := of_add e'
    · exact u.trans u'.symm
    · rw [u, update_self, update_of_ne u'.ne] at q; have := lt d' m'; omega
    · rw [u', update_self, update_of_ne u.ne] at q; have := lt d m; omega
    · rw [update_of_ne u.ne, update_of_ne u'.ne] at q; exact h.inj _ _ _ _ d d' m m' q
theorem modify_set {α} {l : List α} {c} {a : α} (ha : l[c]? = some a) (φ : α → α) : l.modify c φ = l.set c (φ a) := by
  refine List.ext_getElem? fun i => ?_
  by_cases u : c = i
  · subst u; rw [List.getElem?_modify_eq, ha, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1]; rfl
  · rw [List.getElem?_modify_ne _ _ u, List.getElem?_set_ne u]
theorem settle_mine [Bad] {c : ℕ} : ∀ (p : PostCommit G (Option ReadyBatch)) (s : State G) (a : OnlineRun G), At j B f s s' → s.runs[c]? = some a → a.party = j →
    ∀ y ∈ (fixed g (State.settle realHooks c p s)).support, At j B f y.2 s'
  | .fail, s, _, h, _, _, y, m => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact h
  | .done b, s, a, h, e, n, y, m => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    simp only [modify_set e]
    exact h.setMine (l := []) (by exact n) nofun
  | .send o k, s, a, h, e, n, y, m => by
    simp only [State.settle, e, Option.elim_some, realHooks, pure_bind, Option.getD_some, Up.fixed_pure, PMF.mem_support_pure_iff] at m
    subst m
    simp only [Run.send]
    split_ifs
    exacts [h.setMine (l := [_]) (by exact n) fun _ u => List.mem_singleton.1 u ▸ n, h.setMine (l := []) (by exact n) nofun]
  | .ask x k, s, a, h, e, n, y, m => by
    simp only [State.settle, e, Option.elim_some, Up.fixed_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨⟨v, s₁⟩, h₁, h₂⟩ := m
    have : At j B f s₁ s' ∧ s₁.runs = s.runs := by
      cases x <;> simp only [realHooks, id, State.serve, Up.fixed_map, Up.fixed_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h₁
      case store => cases h₁; exact ⟨⟨h.runs, h.inj, h.tags, h.stored.trans (List.filter_cons_of_neg (by simp [n])).symm, h.reports, h.mine, h.sessions⟩, rfl⟩
      case report =>
        cases h₁
        exact ⟨⟨h.runs, h.inj, h.tags, h.stored, fun x u w => (List.mem_cons.1 u).elim (fun q => absurd (q ▸ n) w) (h.reports x · w), h.mine, h.sessions⟩, rfl⟩
      case spend => obtain ⟨_, -, q⟩ := h₁; cases q; exact ⟨⟨h.runs, h.inj, h.tags, h.stored, h.reports, h.mine, List.subset_cons_of_subset _ h.sessions⟩, rfl⟩
      all_goals obtain ⟨_, -, q⟩ := h₁; cases q; exact ⟨⟨h.runs, h.inj, h.tags, h.stored, h.reports, h.mine, h.sessions⟩, rfl⟩
    exact settle_mine (k v) s₁ a this.1 (this.2 ▸ e) n y h₂
theorem settle_other {B₁ B₂ : Bad} {c : ℕ} : ∀ (p : PostCommit G (Option ReadyBatch)) (s s' : State G) (a : OnlineRun G), At j B f s s' → s.runs[c]? = some a →
    a.party ≠ j → ∀ y ∈ (fixed g (State.settle (@realHooks B₁ G) c p s)).support,
      ∃ s₂', (y.1, s₂') ∈ (fixed g (State.settle (@realHooks B₂ G) (f c) p s')).support ∧ At j B f y.2 s₂'
  | .fail, s, s', a, h, _, _, y, m => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    exact ⟨s', (PMF.mem_support_pure_iff _ _).2 rfl, h⟩
  | .done b, s, s', a, h, e, n, y, m => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    refine ⟨_, (PMF.mem_support_pure_iff _ _).2 (Prod.ext (by simp only [e, h.runs c a e n]) rfl), ?_⟩
    simp only [modify_set e, modify_set (h.runs c a e n)]
    exact h.set e n _ []
  | .send o k, s, s', a, h, e, n, y, m => by
    have e' := h.runs c a e n
    simp only [State.settle, e, e', Option.elim_some, realHooks, pure_bind, Option.getD_some, Up.fixed_pure, PMF.mem_support_pure_iff] at m ⊢
    subst m
    refine ⟨_, rfl, ?_⟩
    simp only [Run.send]
    split_ifs
    exacts [h.set e n _ [_], h.set e n _ []]
  | .ask x k, s, s', a, h, e, n, y, m => by
    have e' := h.runs c a e n
    simp only [State.settle, e, e', Option.elim_some, Up.fixed_bind, PMF.mem_support_bind_iff] at m ⊢
    obtain ⟨⟨v, s₁⟩, h₁, h₂⟩ := m
    have : ∃ s₁', (v, s₁') ∈ (fixed g ((@realHooks B₂ G).lift (s'.serve a x))).support ∧ At j B f s₁ s₁' ∧ s₁.runs = s.runs := by
      cases x <;> simp only [realHooks, id, State.serve, Up.fixed_map, Up.fixed_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h₁ ⊢
      case store =>
        cases h₁
        exact ⟨_, rfl, ⟨h.runs, h.inj, h.tags, by simp only [List.filter_cons, h.stored], h.reports,
          fun y u w => (List.mem_cons.1 u).elim (fun q => absurd ((congrArg (·.1) q).symm.trans w) n) (h.mine y · w), h.sessions⟩, rfl⟩
      case report =>
        cases h₁
        exact ⟨_, rfl, ⟨h.runs, h.inj, h.tags, h.stored, fun x u w => List.mem_cons.2 ((List.mem_cons.1 u).imp_right (h.reports x · w)), h.mine, h.sessions⟩, rfl⟩
      case spend => obtain ⟨u, m, q⟩ := h₁; cases q; exact ⟨_, ⟨_, m, rfl⟩, ⟨h.runs, h.inj, h.tags, h.stored, h.reports, h.mine, List.cons_subset_cons _ h.sessions⟩, rfl⟩
      all_goals obtain ⟨u, m, q⟩ := h₁; cases q; exact ⟨_, ⟨_, m, rfl⟩, ⟨h.runs, h.inj, h.tags, h.stored, h.reports, h.mine, h.sessions⟩, rfl⟩
    obtain ⟨s₁', m₁, h', r⟩ := this
    obtain ⟨s₂', m₂, h''⟩ := settle_other (k v) s₁ s₁' a h' (r ▸ e) n y h₂
    exact ⟨s₂', ⟨_, m₁, m₂⟩, h''⟩
theorem At.share (h : At j B f s s') (t : Task G) {i} (n : i ≠ j) : s'.share t i = s.share t i := by
  have k (key : KeyInfo) (l : List (Party G × KeyInfo × Vals)) : l.find? (fun y => y.1 = i ∧ y.2.1 = key) = (l.filter (·.1 ≠ j)).find? fun y => y.1 = i ∧ y.2.1 = key := by
    rw [List.find?_filter]
    congr 1; funext y
    by_cases u : y.1 = i <;> simp [u, n]
  cases t <;> simp only [State.share]
  all_goals rw [k _ s.stored, k _ s'.stored, h.stored]
/-- The entry of another party past its commit point. -/
theorem enter_other (h : At j B f s s') {e : Entry G} (n : e.party ≠ j) {y}
    (m : y ∈ (fixed g (@State.enter (Bad.of (G := G) ∅) G _ _ (@realHooks (Bad.of (G := G) ∅) G) e s)).support) :
    ∃ f' s₂', (y.1, s₂') ∈ (fixed g (@State.enter (Bad.of {j}) G _ _ (@realHooks (Bad.of {j}) G) e s')).support ∧ At j B f' y.2 s₂' := by
  simp only [State.enter, h.share _ n] at m ⊢
  split at m
  all_goals
    simp only [Up.fixed_bind, PMF.mem_support_bind_iff] at m ⊢
    obtain ⟨v, m₁, m₂⟩ := m
    obtain ⟨s₂', m', h'⟩ := settle_other (B₂ := Bad.of {j}) (c := s.runs.length) _ _ _ _ (h.add _) List.getElem?_concat_length (by exact n) _ m₂
    rw [update_self] at m'
    exact ⟨_, s₂', ⟨v, m₁, m'⟩, h'⟩
theorem enter_mine [Bad] (h : At j B f s s') {e : Entry G} (n : e.party = j) {y} (m : y ∈ (fixed g (State.enter realHooks e s)).support) :
    At j B f y.2 s' := by
  simp only [State.enter] at m
  split at m
  all_goals
    simp only [Up.fixed_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨v, -, m₂⟩ := m
    exact settle_mine (c := s.runs.length) _ _ _ (h.addMine (by exact n)) List.getElem?_concat_length (by exact n) _ m₂
theorem next_other (h : At j B f s s') {c r p y} {a : OnlineRun G} (ha : s.runs[c]? = some a) (n : a.party ≠ j)
    (m : y ∈ (fixed g (@State.answer (Bad.of (G := G) ∅) G _ _ (@realHooks (Bad.of (G := G) ∅) G) (.next c r p) s)).support) :
    ∃ s₂', (y.1, s₂') ∈ (fixed g (@State.answer (Bad.of {j}) G _ _ (@realHooks (Bad.of {j}) G) (.next (f c) r (spoil a s.tags r p)) s')).support ∧ At j B f y.2 s₂' := by
  simp only [State.answer, ha, h.runs c a ha n, take_spoil a h.tags] at m ⊢
  have b := h.set ha n { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } []
  split at m
  · rename_i v _
    cases v with
    | inl u => obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, b⟩
    | inr k => exact settle_other k _ _ _ b (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) n _ m
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, h⟩
theorem next_mine [Bad] (h : At j B f s s') {c r p y} (n : ∀ a ∈ s.runs[c]?, a.party = j)
    (m : y ∈ (fixed g (State.answer realHooks (.next c r p) s)).support) : At j B f y.2 s' := by
  simp only [State.answer] at m
  split at m
  · rename_i a ha
    have b := h.setMine (c := c) (b := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) (n a ha) (l := []) nofun
    split at m
    · rename_i v _
      cases v with
      | inl u => obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact b
      | inr k => exact settle_mine k _ _ b (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) (n a ha) _ m
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact h
/-- An opening has no counterpart, or it is an opening at another party. -/
theorem sign_any {B₁ B₂ : Bad} (h : At j B f s s') {c ts msg y} (m : y ∈ (fixed g (@State.answer B₁ G _ _ (@realHooks B₁ G) (.sign c ts msg) s)).support) :
    At j B f y.2 s' ∨ ts ≠ [] ∧ ∃ f' s₂', ∃ o : Party G × Task G, ((y.1, [(o.1, o.2, ts.length)]), s₂') ∈
      (fixed g (State.open (@realHooks B₂ G) (f c) ts msg s')).support ∧ At j B f' y.2 s₂' := by
  have quiet (m : y ∈ (fixed g (pure (.quiet, s))).support) : At j B f y.2 s' := by obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact h
  simp only [State.answer] at m
  split at m
  swap; · exact .inl (quiet m)
  rename_i a ha
  split at m
  swap; · exact .inl (quiet m)
  rename_i pool hp
  generalize (if @Task.IsSpender B₁ G a.transcript.task a.party then ts.length else 0) = k at m
  split at m
  swap; · exact .inl (quiet m)
  rename_i ok
  let left : OnlineRun G := { a with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) }
  let new : OnlineRun G := ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
  by_cases n : a.party = j
  · exact .inl (@settle_mine G g j f B s' B₁ s.runs.length _ _ new (((h.setMine (c := c) (b := left) n (l := []) nofun).addMine (b := new) n).spent _) (by simp) n _ m)
  · obtain ⟨s₂', m', h'⟩ := settle_other (B₂ := B₂) (c := s.runs.length) _ _ _ new (((h.set ha n left []).add new).spent _) (by simp) n _ m
    refine .inr ⟨ok.1, _, s₂', (a.party, a.transcript.task), ?_, h'⟩
    simp only [List.length_set, update_self] at m'
    simp only [State.open, h.runs c a ha n, hp, if_pos (And.intro ok.1 (And.intro ok.2.1 ok.2.2.1)), Up.fixed_map, PMF.mem_support_map_iff]
    exact ⟨_, m', rfl⟩
theorem sign_fast [Bad] (c ts msg) (s : State G) : Leaves (fun y => y.2.fast = s.fast) (State.answer realHooks (.sign c ts msg) s) := by
  simp only [State.answer]
  split
  swap; · rfl
  split
  swap; · rfl
  generalize (if Task.IsSpender _ _ then ts.length else 0) = k
  split
  swap; · rfl
  exact leaves_mono (fun _ h => h.1) ((blind_settle _ _).fast _)
end MoulinHelped.Adaptive.Witness.Early
