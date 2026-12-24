import Block.Joined.Proof.Game.Plan
/-! # Drawing for the sessions that are named and not yet fetched -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
variable [p : Params] (Q : Caps) (bad : ℕ → Prop) (s : Pair)

def drawOf (t : Task) (N : Named) : PMF (ℕ → Fetched) :=
  (totals s t).bind fun x => Extra.law.map (deliver bad t N x)
def setDrawn (b : Prep) (sid : ℕ) (f : ℕ → Fetched) : Prep := { b with drawn := update b.drawn sid f }
def fillOne (sid : ℕ) (b : Prep) : PMF Prep := match b.named sid, b.drawn sid with
  | some x, none => (drawOf bad s x.1 x.2).map (setDrawn b sid)
  | _, _ => .pure b
def fill : List ℕ → Prep → PMF Prep | [], b => .pure b | sid :: L, b => (fill L b).bind (fillOne bad s sid)
/-- A fetch, as a distribution. -/
def fetchP (i sid : ℕ) (t : Task) (new : Bool) (b : Prep) : PMF (Option Fetched × Prep) :=
  (b.may bad i sid t new).elim (.pure (none, b)) fun N =>
    ((b.drawn sid).elim (drawOf bad s t N) .pure).map fun f => (some (f i), b.give i sid new f)
variable {Q bad s}
theorem may_named {b : Prep} {i sid t new N} (h : b.may bad i sid t new = some N) : b.named sid = some (t, N) := by
  obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e; rw [hx, ← c.1]
theorem fillOne_cases (sid) (b : Prep) : fillOne bad s sid b = .pure b ∧ (b.named sid = none ∨ b.drawn sid ≠ none) ∨
    ∃ x, b.named sid = some x ∧ b.drawn sid = none ∧ fillOne bad s sid b = (drawOf bad s x.1 x.2).map (setDrawn b sid) := by
  unfold fillOne
  cases b.named sid <;> cases b.drawn sid <;> simp
theorem fillOne_pure {sid} {b : Prep} (h : b.named sid = none ∨ b.drawn sid ≠ none) : fillOne bad s sid b = .pure b := by
  rcases fillOne_cases (bad := bad) (s := s) sid b with c | ⟨x, c, c', -⟩
  exacts [c.1, by simp_all]
theorem fillOne_draw {sid x} {b : Prep} (h : b.named sid = some x) (h' : b.drawn sid = none) :
    fillOne bad s sid b = (drawOf bad s x.1 x.2).map (setDrawn b sid) := by rw [fillOne, h, h']
theorem fetch_fillOne (i sid' t new sid) (b : Prep) :
    ((fetchP bad s i sid' t new b).bind fun r => (fillOne bad s sid r.2).map (r.1, ·)) =
      (fillOne bad s sid b).bind (fetchP bad s i sid' t new) := by
  have may (f) : (setDrawn b sid f).may bad i sid' t new = b.may bad i sid' t new := rfl
  rcases fillOne_cases (bad := bad) (s := s) sid b with ⟨e, c⟩ | ⟨x, c, c', e⟩
  · rw [e, PMF.pure_bind, fetchP]
    cases hm : b.may bad i sid' t new with
    | none => simp only [Option.elim_none, PMF.pure_bind, e, PMF.pure_map]
    | some N =>
      simp only [Option.elim_some, PMF.bind_map]
      refine congrArg _ (funext fun f => ?_)
      rw [comp_apply, fillOne_pure (b := b.give i sid' new f) (c.imp id fun h => ?_), PMF.pure_map]; · rfl
      show update b.drawn sid' (some f) sid ≠ none
      by_cases h' : sid = sid'
      · subst h'; simp
      · rwa [update_of_ne h']
  · rw [e, PMF.bind_map]
    simp only [comp_def, fetchP, may]
    cases hm : b.may bad i sid' t new with
    | none => simp only [Option.elim_none, PMF.pure_bind, e, PMF.map_comp]; rfl
    | some N =>
      simp only [Option.elim_some, PMF.bind_map, comp_def]
      by_cases h' : sid' = sid
      · subst h'
        cases (may_named hm).symm.trans c
        simp only [c', Option.elim_none, setDrawn, update_self, Option.elim_some, PMF.pure_map]
        refine congrArg _ (funext fun f => ?_)
        rw [fillOne_pure (.inr (by simp [Prep.give])), PMF.pure_map]
        simp only [Prep.give, update_idem]
      · have this (f) : fillOne bad s sid (b.give i sid' new f) = (drawOf bad s x.1 x.2).map (setDrawn (b.give i sid' new f) sid) :=
          fillOne_draw c ((update_of_ne (Ne.symm h') ..).trans c')
        simp only [this, setDrawn, update_of_ne h', PMF.map_comp]
        simp only [← PMF.bind_pure_comp, comp_def]
        rw [PMF.bind_comm]
        simp only [Prep.give, setDrawn, update_comm h']
theorem fetch_fill (i sid' t new) : ∀ L (b : Prep), ((fetchP bad s i sid' t new b).bind fun r => (fill bad s L r.2).map (r.1, ·)) =
    (fill bad s L b).bind (fetchP bad s i sid' t new)
  | [], b => by simp only [fill, PMF.pure_map, PMF.pure_bind]; exact PMF.bind_pure _
  | sid :: L, b => by
    rw [fill, PMF.bind_bind, ← funext (fetch_fillOne i sid' t new sid), ← PMF.bind_bind, ← fetch_fill i sid' t new L b, PMF.bind_bind]
    simp only [fill, PMF.map_bind, PMF.bind_map, comp_def]
/-- What a fill keeps. -/
theorem fill_keeps : ∀ L (b : Prep), ∀ b' ∈ (fill bad s L b).support, b'.named = b.named ∧ b'.count = b.count ∧
    (b'.joined = b.joined ∧ b'.coins = b.coins) ∧
    (∀ sid, b.named sid = none → b'.drawn sid = b.drawn sid) ∧
    ∀ sid, b.drawn sid ≠ none ∨ sid ∈ L ∧ b.named sid ≠ none → b'.drawn sid ≠ none
  | [], b, b', h => by rw [fill, PMF.mem_support_pure_iff] at h; subst h; simp
  | sid :: L, b, b', h => by
    obtain ⟨b₁, h₁, h₂⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨k1, k2, k3, k4, k5⟩ := fill_keeps L b b₁ h₁
    rcases fillOne_cases (bad := bad) (s := s) sid b₁ with ⟨e, c⟩ | ⟨x, c, c', e⟩ <;> rw [e] at h₂
    · cases (PMF.mem_support_pure_iff _ _).1 h₂
      refine ⟨k1, k2, k3, k4, fun j hj => ?_⟩
      rcases hj with hj | ⟨hj, hn⟩
      · exact k5 j (.inl hj)
      · rcases List.mem_cons.1 hj with rfl | hj
        exacts [c.resolve_left (k1 ▸ hn), k5 j (.inr ⟨hj, hn⟩)]
    · obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₂
      refine ⟨k1, k2, k3, fun j hj => (update_of_ne (fun e => by subst e; rw [k1, hj] at c; cases c) ..).trans (k4 j hj), fun j hj => ?_⟩
      show update b₁.drawn sid (some f) j ≠ none
      by_cases e : j = sid
      · subst e; simp
      · rw [update_of_ne e]
        exact k5 j (hj.imp id fun h => ⟨(List.mem_cons.1 h.1).resolve_left e, h.2⟩)
theorem name_fill {sid' t N} : ∀ L (b : Prep), (∀ sid ∈ L, b.named sid ≠ none) →
    fill bad s L (b.name Q bad sid' t N) = (fill bad s L b).map (·.name Q bad sid' t N)
  | [], b, _ => by rw [fill, fill, PMF.pure_map]
  | sid :: L, b, h => by
    rw [fill, fill, name_fill L b fun j hj => h j (List.mem_cons_of_mem _ hj), PMF.bind_map, PMF.map_bind]
    refine bind_support fun b₁ h₁ => ?_
    have hn : b₁.named sid ≠ none := (fill_keeps L b b₁ h₁).1 ▸ h sid List.mem_cons_self
    have e : (b₁.name Q bad sid' t N).named sid = b₁.named sid := by
      unfold Prep.name; dsimp only; split_ifs with c
      exacts [update_of_ne (fun e => hn (by rw [e]; exact c.1)) .., rfl]
    have e' : (b₁.name Q bad sid' t N).drawn = b₁.drawn := by unfold Prep.name; dsimp only; split_ifs <;> rfl
    have e'' (f) : setDrawn (b₁.name Q bad sid' t N) sid f = (setDrawn b₁ sid f).name Q bad sid' t N := by
      have c : (setDrawn b₁ sid f).Tossed sid' t ↔ b₁.Tossed sid' t := by cases t <;> rfl
      unfold Prep.name; simp only [c]; unfold setDrawn; dsimp only; split_ifs <;> rfl
    rw [comp_apply]
    rcases fillOne_cases (bad := bad) (s := s) sid b₁ with ⟨c, c'⟩ | ⟨x, c, c', d⟩
    · rw [c, fillOne_pure (by rwa [e, e']), PMF.pure_map]
    · rw [d, fillOne_draw (e.trans c) (e' ▸ c'), PMF.map_comp, funext e'']; rfl
/-- A change that reads and writes neither names nor draws commutes with a fill. -/
theorem aside_fill {φ : Prep → Prep} (h1 : ∀ b, (φ b).named = b.named) (h2 : ∀ b, (φ b).drawn = b.drawn)
    (h3 : ∀ b sid f, setDrawn (φ b) sid f = φ (setDrawn b sid f)) : ∀ L (b : Prep), fill bad s L (φ b) = (fill bad s L b).map φ
  | [], b => by rw [fill, fill, PMF.pure_map]
  | sid :: L, b => by
    rw [fill, fill, aside_fill h1 h2 h3 L b, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun b₁ => ?_)
    rw [comp_apply]
    rcases fillOne_cases (bad := bad) (s := s) sid b₁ with ⟨c, c'⟩ | ⟨x, c, c', d⟩
    · rw [c, fillOne_pure (by rwa [h1, h2]), PMF.pure_map]
    · rw [d, fillOne_draw (h1 b₁ ▸ c) (h2 b₁ ▸ c'), PMF.map_comp, funext (h3 b₁ sid)]; rfl
theorem join_fill (sid L) (b : Prep) : fill bad s L (b.join sid) = (fill bad s L b).map (·.join sid) :=
  aside_fill (φ := (·.join sid)) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) L b
theorem toss_fill (sid k L) (b : Prep) : fill bad s L (b.toss sid k) = (fill bad s L b).map (·.toss sid k) :=
  aside_fill (φ := (·.toss sid k)) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) L b
end Block.Joined
