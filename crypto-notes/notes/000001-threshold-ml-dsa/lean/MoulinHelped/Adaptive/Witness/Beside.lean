import MoulinHelped.Adaptive.Witness.Falls
import MoulinHelped.Adaptive.Witness.Same
/-! # A phase goes on after a fall

The state s is that of the static game with no corrupt party, and s' that of the game in which j has fallen. The adversary gives each
other party the replies of the static path, and it spoils the tags that fail there. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} {g : Tables} {j : Party G}

/-- The runs and tags of parties other than j agree. -/
structure Beside (j : Party G) (s s' : State G) : Prop where
  runs : ∀ (c : ℕ) a, s.runs[c]? = some a → a.party ≠ j → s'.runs[c]? = some a
  tags : ∀ e ∈ s.tags, e.1 ≠ j → e ∈ s'.tags
/-- Both states gain the same tags, shares and sessions, j gains no tag, and no session of four rounds moves in the second. -/
def Gain (j : Party G) (s s₂ s' s₂' : State G) : Prop := ∃ a b c, (∀ e ∈ a, e.1 ≠ j) ∧ s₂.tags = a ++ s.tags ∧ s₂'.tags = a ++ s'.tags ∧
  s₂.stored = b ++ s.stored ∧ s₂'.stored = b ++ s'.stored ∧ s₂.sessions = c ++ s.sessions ∧ s₂'.sessions = c ++ s'.sessions ∧ s₂'.fast = s'.fast
theorem Beside.refl (s : State G) : Beside j s s := ⟨fun _ _ h _ => h, fun _ h _ => h⟩
theorem Beside.trans {s s' s'' : State G} (h : Beside j s s') (h' : Beside j s' s'') : Beside j s s'' :=
  ⟨fun c a e n => h'.runs c a (h.runs c a e n) n, fun e m n => h'.tags e (h.tags e m n) n⟩
theorem beside_without (z : Stand G) (j : Party G) : Beside j (static z).2 (z.without j).s :=
  ⟨fun c a e n => by
    show (z.s.runs.map _)[c]? = _
    rw [List.getElem?_map, show z.s.runs[c]? = some a from e, Option.map_some, if_neg n], fun _ h _ => h⟩
/-- From s to s₂ only runs and tags of j are new, and no session is lost. -/
def Only (j : Party G) (s s₂ : State G) : Prop := Beside j s₂ s ∧ ∀ e ∈ s.sessions, e ∈ s₂.sessions
theorem Only.refl (s : State G) : Only j s s := ⟨.refl s, fun _ h => h⟩
theorem Only.trans {s s' s'' : State G} (h : Only j s s') (h' : Only j s' s'') : Only j s s'' :=
  ⟨h'.1.trans h.1, fun e m => h'.2 e (h.2 e m)⟩
theorem serve_keeps {s : State G} {a : OnlineRun G} {x : Ask} {y} (h : y ∈ (fixed g (s.serve a x)).support) :
    y.2.runs = s.runs ∧ y.2.tags = s.tags ∧ ∀ e ∈ s.sessions, e ∈ y.2.sessions := by
  cases x <;> simp only [State.serve, Up.fixed_map, Up.fixed_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h
  case store | report => subst h; exact ⟨rfl, rfl, fun _ m => m⟩
  case spend => obtain ⟨_, -, rfl⟩ := h; exact ⟨rfl, rfl, fun _ m => List.mem_cons_of_mem _ m⟩
  all_goals obtain ⟨_, -, rfl⟩ := h; exact ⟨rfl, rfl, fun _ m => m⟩
theorem only_set {s : State G} {c : ℕ} {b : OnlineRun G} (hb : b.party = j) {tags : List (Tag G)} (ht : ∀ e ∈ tags, e.1 ≠ j → e ∈ s.tags) :
    Only j s { s with runs := s.runs.set c b, tags := tags } := by
  refine ⟨⟨fun i a e n => ?_, ht⟩, fun _ m => m⟩
  by_cases u : c = i
  · subst u
    rw [List.getElem?_set_self'] at e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact absurd hb n
  · rwa [List.getElem?_set_ne u] at e
theorem settle_only {ρ : Pad G} {c : ℕ} : ∀ (p : PostCommit G (Option ReadyBatch)) (s : State G), (∀ a ∈ s.runs[c]?, a.party = j) →
    ∀ y ∈ (fixed g (State.settle (withPad ρ) c p s)).support, Only j s y.2
  | .fail, s, _, y, h => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact .refl s
  | .done b, s, hc, y, h => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    refine ⟨⟨fun i a e n => ?_, fun _ m _ => m⟩, fun _ m => m⟩
    by_cases u : c = i
    · subst u
      rw [List.getElem?_modify_eq] at e
      obtain ⟨a', e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact absurd (hc a' e') n
    · rwa [List.getElem?_modify_ne _ _ u] at e
  | .send f k, s, hc, y, h => by
    rw [State.settle] at h
    cases e : s.runs[c]? with
    | none => rw [e] at h; obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact .refl s
    | some a =>
      simp only [e, Option.elim_some, pure_bind, Option.getD_some, Up.fixed_pure, PMF.mem_support_pure_iff] at h
      subst h
      refine only_set (by exact hc a e) fun t m n => ?_
      simp only [Run.send] at m
      split_ifs at m
      · exact (List.mem_cons.1 m).resolve_left fun u => n (u ▸ hc a e)
      · exact m
  | .ask x k, s, hc, y, h => by
    rw [State.settle] at h
    cases e : s.runs[c]? with
    | none => rw [e] at h; obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact .refl s
    | some a =>
      simp only [e, Option.elim_some, Up.fixed_bind, PMF.mem_support_bind_iff] at h
      obtain ⟨⟨v, s₁⟩, h₁, h₂⟩ := h
      obtain ⟨e₁, e₂, e₃⟩ := serve_keeps (a := a) h₁
      exact Only.trans ⟨⟨fun i b u _ => e₁ ▸ u, fun t m _ => e₂ ▸ m⟩, e₃⟩ (settle_only (k v) s₁ (e₁ ▸ hc) y h₂)
theorem answer_only [Bad] {s s₂ : State G} {x : OnlineMove G} {c : ℕ} (hx : (∃ r p, x = .next c r p) ∨ ∃ ts msg, x = .sign c ts msg)
    (hc : ∀ a ∈ s.runs[c]?, a.party = j) {y} (hs : (y, s₂) ∈ (fixed g (State.answer realHooks x s)).support) : Only j s s₂ := by
  have quiet {y : Response G} (h : (y, s₂) ∈ (fixed g (pure (.quiet, s))).support) : Only j s s₂ := by
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h); exact .refl _
  obtain ⟨r, p, rfl⟩ | ⟨ts, msg, rfl⟩ := hx <;> simp only [State.answer] at hs <;> split at hs <;> try exact quiet hs
  all_goals rename_i a ha; split at hs <;> try exact quiet hs
  · rename_i v _
    have o := only_set (s := s) (c := c) (b := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) (hc a ha)
      fun _ m _ => m
    cases v with
    | inl u => obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 hs); exact o
    | inr k => exact o.trans (settle_only (ρ := State.padded) k _ (fun b e => by
        rw [Option.mem_def, List.getElem?_set_self', ha] at e
        obtain rfl := Option.some.inj e; exact hc a ha) _ hs)
  · split_ifs at hs <;> try exact quiet hs
    all_goals
      refine Only.trans ?_ (settle_only (ρ := State.padded) _ _ (fun b e => ?_) _ hs)
      · refine ⟨⟨fun i b e n => ?_, fun _ m _ => m⟩, fun _ m => m⟩
        rcases lt_or_ge i s.runs.length with u | u
        · rw [List.getElem?_append_left (by rwa [List.length_set])] at e
          exact (only_set (s := s) (by exact hc a ha) fun _ m _ => m).1.runs i b e n
        · rw [List.getElem?_append_right (by rwa [List.length_set])] at e
          obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e)
          exact absurd (hc a ha) n
      · rw [Option.mem_def, List.getElem?_append_right (by rw [List.length_set])] at e
        obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e)
        exact hc a ha
theorem host_online [Bad] (x : OnlineMove G) (w : World G) (s : State G) :
    host real (.online x) (w, s) = (fun y => (y.1, w, y.2)) <$> State.answer realHooks x s := by
  simp only [host, answer, StateT.run_map, Functor.map_map]; rfl
theorem Gain.refl (s s' : State G) : Gain j s s s' s' := ⟨[], [], [], nofun, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Gain.trans {s s₁ s₂ s' s₁' s₂' : State G} (h : Gain j s s₁ s' s₁') (h' : Gain j s₁ s₂ s₁' s₂') : Gain j s s₂ s' s₂' := by
  obtain ⟨a, b, c, n, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := h
  obtain ⟨a', b', c', n', f₁, f₂, f₃, f₄, f₅, f₆, f₇⟩ := h'
  exact ⟨a' ++ a, b' ++ b, c' ++ c, fun e m => (List.mem_append.1 m).elim (n' e) (n e), by rw [f₁, e₁, List.append_assoc],
    by rw [f₂, e₂, List.append_assoc], by rw [f₃, e₃, List.append_assoc], by rw [f₄, e₄, List.append_assoc],
    by rw [f₅, e₅, List.append_assoc], by rw [f₆, e₆, List.append_assoc], f₇.trans e₇⟩
theorem serve_pair {s : State G} (s' : State G) {a : OnlineRun G} {x : Ask} {y} (h : y ∈ (fixed g (s.serve a x)).support) :
    ∃ s₁', (y.1, s₁') ∈ (fixed g (s'.serve a x)).support ∧ Gain j s y.2 s' s₁' := by
  cases x <;> simp only [State.serve, Up.fixed_map, Up.fixed_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h ⊢
  case store => subst h; exact ⟨_, rfl, [], [_], [], nofun, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case report => subst h; exact ⟨_, rfl, .refl _ _⟩
  case spend => obtain ⟨u, m, rfl⟩ := h; exact ⟨_, ⟨u, m, rfl⟩, [], [], [_], nofun, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals obtain ⟨u, m, rfl⟩ := h; exact ⟨_, ⟨u, m, rfl⟩, .refl _ _⟩
theorem Beside.set {s s' : State G} (h : Beside j s s') {c : ℕ} (hc : c < s'.runs.length) (b : OnlineRun G) (l : List (Tag G)) :
    Beside j { s with runs := s.runs.set c b, tags := l ++ s.tags } { s' with runs := s'.runs.set c b, tags := l ++ s'.tags } := by
  refine ⟨fun i a e n => ?_, fun e m n => List.mem_append.2 ((List.mem_append.1 m).imp_right fun u => h.tags e u n)⟩
  by_cases u : c = i
  · subst u
    rw [List.getElem?_set_self'] at e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact List.getElem?_set_self hc
  · rw [List.getElem?_set_ne u] at e ⊢; exact h.runs i a e n
/-- The steps of a run of another party have the same outcomes in both states. -/
theorem settle_pair {ρ ρ' : Pad G} {c : ℕ} : ∀ (p : PostCommit G (Option ReadyBatch)) (s s' : State G) (a : OnlineRun G), Beside j s s' → s.runs[c]? = some a →
    a.party ≠ j → ∀ y ∈ (fixed g (State.settle (withPad ρ) c p s)).support, ∃ s₂', (y.1, s₂') ∈ (fixed g (State.settle (withPad ρ') c p s')).support ∧
      Beside j y.2 s₂' ∧ Gain j s y.2 s' s₂' ∧ y.2.runs.length = s.runs.length ∧ s₂'.runs.length = s'.runs.length
  | .fail, s, s', a, h, _, _, y, m => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    exact ⟨s', (PMF.mem_support_pure_iff _ _).2 rfl, h, .refl _ _, rfl, rfl⟩
  | .done b, s, s', a, h, e, n, y, m => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    refine ⟨{ s' with runs := s'.runs.modify c (·.ready b) }, (PMF.mem_support_pure_iff _ _).2 (by rw [h.runs c a e n, e]),
      ⟨fun i a' e' n' => ?_, h.tags⟩, .refl _ _, List.length_modify .., List.length_modify ..⟩
    by_cases u : c = i
    · subst u
      rw [List.getElem?_modify_eq] at e' ⊢
      rwa [h.runs c a e n, ← e]
    · rw [List.getElem?_modify_ne _ _ u] at e' ⊢; exact h.runs i a' e' n'
  | .send f k, s, s', a, h, e, n, y, m => by
    have e' := h.runs c a e n
    simp only [State.settle, e, e', Option.elim_some, pure_bind, Option.getD_some, Up.fixed_pure, PMF.mem_support_pure_iff] at m ⊢
    subst m
    have lt := (List.getElem?_eq_some_iff.1 e').1
    refine ⟨_, rfl, ?_, ?_, List.length_set, List.length_set⟩ <;> simp only [Run.send] <;> split_ifs
    exacts [h.set lt _ [_], h.set lt _ [], ⟨[_], [], [], fun _ u => List.mem_singleton.1 u ▸ n, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .refl _ _]
  | .ask x k, s, s', a, h, e, n, y, m => by
    have e' := h.runs c a e n
    simp only [State.settle, e, e', Option.elim_some, Up.fixed_bind, PMF.mem_support_bind_iff] at m ⊢
    obtain ⟨⟨v, s₁⟩, h₁, h₂⟩ := m
    obtain ⟨s₁', h₁', gain⟩ := serve_pair (j := j) s' (a := a) h₁
    obtain ⟨e₁, e₂, -⟩ := serve_keeps (a := a) h₁
    obtain ⟨f₁, f₂, -⟩ := serve_keeps (a := a) h₁'
    obtain ⟨s₂', h₂', b, gain', l, l'⟩ := settle_pair (k v) s₁ s₁' a
      ⟨fun i b u w => f₁ ▸ h.runs i b (e₁ ▸ u) w, fun t u w => f₂ ▸ h.tags t (e₂ ▸ u) w⟩ (e₁ ▸ e) n y h₂
    exact ⟨s₂', ⟨_, h₁', h₂'⟩, b, gain.trans gain', l.trans (congrArg _ e₁), l'.trans (congrArg _ f₁)⟩
/-- The adversary spoils the tags that fail when no party is corrupt. -/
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
/-- A reply to a run of another party. -/
theorem beside_next {s s₂ : State G} {z : Stand G} (hz : z.falls = [j]) (h : Beside j s z.s) {c r p y} {a : OnlineRun G}
    (ha : s.runs[c]? = some a) (hj : a.party ≠ j)
    (hs : (y, s₂) ∈ (fixed g (@State.answer (Bad.of (G := G) ∅) G _ _ (@realHooks (Bad.of (G := G) ∅) G) (.next c r p) s)).support) :
    ∃ p' s₂', Path g z [.move (.online (.next c r p'))] { z with s := s₂' } ∧ Beside j s₂ s₂' ∧ Gain j s s₂ z.s s₂' ∧
      s₂.runs.length = s.runs.length ∧ s₂'.runs.length = z.s.runs.length := by
  have hf : z.fallen = {j} := by simp [Stand.fallen, hz]
  have ha' := h.runs c a ha hj
  suffices ∃ s₂', (y, s₂') ∈ (fixed g (@State.answer (Bad.of z.fallen) G _ _ (@realHooks (Bad.of z.fallen) G) (.next c r (spoil a s.tags r p)) z.s)).support ∧
      Beside j s₂ s₂' ∧ Gain j s s₂ z.s s₂' ∧ s₂.runs.length = s.runs.length ∧ s₂'.runs.length = z.s.runs.length by
    obtain ⟨s₂', m, rest⟩ := this
    refine ⟨spoil a s.tags r p, s₂', .cons _ z y _ _ _ ?_ (.nil _), rest⟩
    show _ ∈ (fixed g (_ <$> @host (Bad.of z.fallen) G _ _ (@real G (Bad.of z.fallen)) _ (z.w, z.s))).support
    rw [@host_online G (Bad.of z.fallen), Up.fixed_map, Up.fixed_map, PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨_, m, rfl⟩
  rw [hf]
  simp only [State.answer, ha, ha', take_spoil a h.tags] at hs ⊢
  have lt := (List.getElem?_eq_some_iff.1 ha').1
  have b := h.set lt { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } []
  split at hs
  · rename_i v _
    cases v with
    | inl u =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 hs)
      exact ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, b, .refl _ _, List.length_set, List.length_set⟩
    | inr k =>
      obtain ⟨s₂', m, b', gain, l, l'⟩ := settle_pair (ρ := @State.padded (Bad.of (G := G) ∅) G) (ρ' := @State.padded (Bad.of {j}) G) k _ _ _ b (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) hj _ hs
      exact ⟨s₂', m, b', gain, l.trans List.length_set, l'.trans List.length_set⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 hs)
    exact ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, h, .refl _ _, rfl, rfl⟩
/-- An opening at another party, while both lists of runs have one length. -/
theorem beside_sign {s s₂ : State G} {z : Stand G} (hz : z.falls = [j]) (h : Beside j s z.s) {c ts msg y} {a : OnlineRun G}
    (ha : s.runs[c]? = some a) (hj : a.party ≠ j) (hl : z.s.runs.length = s.runs.length) (hn : s₂.runs.length ≠ s.runs.length)
    (hs : (y, s₂) ∈ (fixed g (@State.answer (Bad.of (G := G) ∅) G _ _ (@realHooks (Bad.of (G := G) ∅) G) (.sign c ts msg) s)).support) :
    ∃ s₂', Path g z [.move (.online (.sign c ts msg))] { z with s := s₂', opened := z.opened ++ [(a.party, a.transcript.task, ts.length)] } ∧
      Beside j s₂ s₂' ∧ Gain j s s₂ z.s s₂' ∧ s₂'.runs.length = s₂.runs.length := by
  have ha' := h.runs c a ha hj
  have quiet (m : (y, s₂) ∈ (fixed g (pure (.quiet, s))).support) : False := hn (by rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 m)).2])
  simp only [State.answer, ha] at hs
  split at hs
  swap; · exact (quiet hs).elim
  rename_i pool hp
  by_cases ok : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧
    s.attemptsSpent + (if @Task.IsSpender (Bad.of (G := G) ∅) G a.transcript.task a.party then ts.length else 0) ≤ G.maxAttempts
  swap; · rw [if_neg ok] at hs; exact (quiet hs).elim
  rw [if_pos ok] at hs
  let left : OnlineRun G := { a with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) }
  let new : OnlineRun G := ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
  have b₀ (n : ℕ) : Beside j { s with attemptsSpent := n, runs := s.runs.set c left ++ [new] } { z.s with runs := z.s.runs.set c left ++ [new] } :=
    ⟨fun i b (e : (s.runs.set c left ++ [new])[i]? = _) n => (by
      rcases lt_or_ge i s.runs.length with u | u
      · rw [List.getElem?_append_left (by rw [List.length_set]; omega)] at e ⊢
        exact (h.set (List.getElem?_eq_some_iff.1 ha').1 left []).runs i b e n
      · rw [List.getElem?_append_right (by rw [List.length_set]; omega), List.length_set] at e ⊢
        rwa [hl] : (z.s.runs.set c left ++ [new])[i]? = _), h.tags⟩
  obtain ⟨s₂', m, b, gain, l, l'⟩ := settle_pair (ρ := @State.padded (Bad.of (G := G) ∅) G) (ρ' := @State.padded (Bad.of z.fallen) G) _ _ _ new (b₀ _) (by simp) hj _ hs
  refine ⟨s₂', .cons _ z y _ _ _ ?_ (.nil _), b, gain, by simp only [l, l', List.length_append, List.length_set, hl]⟩
  show _ ∈ (fixed g (_ <$> State.open (@realHooks (Bad.of z.fallen) G) c ts msg z.s)).support
  simp only [State.open, ha', hp, if_pos (And.intro ok.1 (And.intro ok.2.1 ok.2.2.1)), Up.fixed_map, PMF.map_comp, PMF.mem_support_map_iff, hl]
  exact ⟨_, m, rfl⟩
/-- A reply or an opening at a run of j, or at no run, has no counterpart. -/
theorem beside_skip {s s₂ s' : State G} (h : Beside j s s') {x : OnlineMove G} {c : ℕ} (hx : (∃ r p, x = .next c r p) ∨ ∃ ts msg, x = .sign c ts msg)
    (hc : ∀ a ∈ s.runs[c]?, a.party = j) {y} (hs : (y, s₂) ∈ (fixed g (@State.answer (Bad.of (G := G) ∅) G _ _ (@realHooks (Bad.of (G := G) ∅) G) x s)).support) :
    Beside j s₂ s' := (@answer_only G g j (Bad.of (G := G) ∅) _ _ _ _ hx hc _ hs).1.trans h
theorem beside_still {y y₂ : GameState G} {xs : List (Move G)} (hs : @Still G (Bad.of (G := G) ∅) g y xs y₂)
    (hx : ∀ x ∈ xs, ∃ c r p, x = .online (.next c r p)) : ∀ {z : Stand G}, z.falls = [j] → Beside j y.2 z.s → (∀ e ∈ y.2.sessions, e ∈ y₂.2.sessions) ∧
    ∃ ys s₂', Path g z ys { z with s := s₂' } ∧ Beside j y₂.2 s₂' ∧ (∀ e ∈ s₂'.tags, e ∈ z.s.tags ∨ e.1 ≠ j) ∧ (∀ e ∈ z.s.tags, e ∈ s₂'.tags) ∧
      (∀ e ∈ z.s.stored, e ∈ s₂'.stored) ∧ (∀ e ∈ z.s.sessions, e ∈ s₂'.sessions) ∧ (∀ e ∈ s₂'.sessions, e ∈ z.s.sessions ∨ e ∈ y₂.2.sessions) ∧
      s₂'.fast = z.s.fast := by
  induction hs with
  | nil y => exact fun _ h => ⟨fun _ m => m, [], _, .nil _, h, fun _ m => .inl m, fun _ m => m, fun _ m => m, fun _ m => m, fun _ m => .inl m, rfl⟩
  | cons x y r y' xs y'' h₁ _ ih =>
    intro z hz h
    obtain ⟨c, b, p, rfl⟩ := hx x List.mem_cons_self
    obtain ⟨w, s⟩ := y
    rw [@host_online G (Bad.of (G := G) ∅), Up.fixed_map, PMF.mem_support_map_iff] at h₁
    obtain ⟨⟨u, s₁⟩, h₁, e⟩ := h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    replace ih := @ih fun x m => hx x (List.mem_cons_of_mem _ m)
    by_cases hc : ∀ a ∈ s.runs[c]?, a.party = j
    · have o := @answer_only G g j (Bad.of (G := G) ∅) _ _ _ _ (.inl ⟨b, p, rfl⟩) hc _ h₁
      obtain ⟨m, rest⟩ := ih hz (o.1.trans h)
      exact ⟨fun e u => m e (o.2 e u), rest⟩
    · simp only [not_forall] at hc
      obtain ⟨a, ha, hj⟩ := hc
      obtain ⟨p', s₁', hp, hb, ⟨lt, ls, lss, n, -, t₂, -, u₂, v₁, v₂, v₃⟩, -⟩ := beside_next hz h ha hj h₁
      obtain ⟨m, ys, s₂', hp', hb', f₁, f₂, f₃, f₄, f₅, f₆⟩ := ih (z := { z with s := s₁' }) hz hb
      simp only [t₂, u₂, v₁, v₂, List.mem_append] at m f₁ f₂ f₃ f₄ f₅
      exact ⟨fun e u => m e (.inr u), _, s₂', hp.append hp', hb', fun e u => (f₁ e u).elim (·.elim (fun k => .inr (n e k)) .inl) .inr,
        fun e u => f₂ e (.inr u), fun e u => f₃ e (.inr u), fun e u => f₄ e (.inr u),
        fun e u => (f₅ e u).elim (·.elim (fun k => .inr (m e (.inl k))) .inl) .inr, f₆.trans v₃⟩
/-- A static path of replies after the commit point. -/
theorem beside_path {w : World G} {s s₂ : State G} {xs : List (Move G)} (hx : ∀ x ∈ xs, ∃ c r p, x = .online (.next c r p))
    (hs : @Still G (Bad.of (G := G) ∅) g (w, s) xs (w, s₂)) {z : Stand G} (hz : z.falls = [j]) (h : Beside j s z.s) :
    ∃ ys s₂', Path g z ys { z with s := s₂' } ∧ Beside j s₂ s₂' ∧ (∀ e ∈ s₂'.tags, e ∈ z.s.tags ∨ e.1 ≠ j) ∧ (∀ e ∈ z.s.tags, e ∈ s₂'.tags) ∧
      (∀ e ∈ z.s.stored, e ∈ s₂'.stored) ∧ (∀ e ∈ z.s.sessions, e ∈ s₂'.sessions) ∧ (∀ e ∈ s₂'.sessions, e ∈ z.s.sessions ∨ e ∈ s₂.sessions) ∧
      s₂'.fast = z.s.fast :=
  (beside_still hs hx hz h).2
end MoulinHelped.Adaptive.Witness
