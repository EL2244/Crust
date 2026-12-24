import Seed.Proof.SessionSigned

/-! # Tools for Carries: programs with no draws under a pure host, and rounds on states that differ in points alone -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Wrap
open Classical Common

section Ev
variable {Q α β τ τ' : Type} {R : Q → Type} (H : (y : Q) → τ → R y × τ)

/-- The result of a program under a pure host. A draw takes any value that it can take. -/
def ev : Prog Q R α → τ → α × τ
  | .ret a, t => (a, t)
  | .draw p k, t => ev (k p.support_nonempty.some) t
  | .ask x k, t => ev (k (H x t).1) (H x t).2
/-- The program makes no draw. -/
def Plain : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ r, Plain (k r)

theorem law_ev {p : Prog Q R α} (h : Plain p) (t : τ) :
    lawWith (fun y t => PMF.pure (H y t)) p t = PMF.pure (ev H p t) := by
  induction p generalizing t with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask x k ih => simp only [lawWith, PMF.pure_bind, ev]; exact ih _ (h _) _
theorem ev_pure (a : α) (t : τ) : ev H (pure a) t = (a, t) := rfl
theorem ev_bind (p : Prog Q R α) (f : α → Prog Q R β) (t : τ) :
    ev H (p >>= f) t = ev H (f (ev H p t).1) (ev H p t).2 := by
  induction p generalizing t with
  | ret a => rfl
  | draw p k ih => exact ih _ t
  | ask x k ih => exact ih _ _
theorem ev_map (g : α → β) (p : Prog Q R α) (t : τ) : ev H (g <$> p) t = (g (ev H p t).1, (ev H p t).2) :=
  ev_bind H p _ t
theorem ev_call (x : Q) (t : τ) : ev H (call x) t = H x t := rfl
theorem ev_ite {c : Prop} [Decidable c] (p q : Prog Q R α) (t : τ) :
    ev H (if c then p else q) t = if c then ev H p t else ev H q t := by split <;> rfl
theorem ev_proj {H' : (y : Q) → τ' → R y × τ'} (f : τ → τ') (h : ∀ y t, H' y (f t) = ((H y t).1, f (H y t).2))
    (p : Prog Q R α) (t : τ) : ev H' p (f t) = ((ev H p t).1, f (ev H p t).2) := by
  induction p generalizing t with
  | ret a => rfl
  | draw p k ih => exact ih _ t
  | ask x k ih => simp only [ev, h]; exact ih _ _
theorem Plain.pure (a : α) : Plain (pure a : Prog Q R α) := trivial
theorem Plain.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Plain p) (hf : ∀ a, Plain (f a)) : Plain (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem Plain.map {g : α → β} {p : Prog Q R α} (h : Plain p) : Plain (g <$> p) := h.bind fun _ => trivial
theorem Plain.call (x : Q) : Plain (call x : Prog Q R (R x)) := fun _ => trivial
theorem Plain.ite {c : Prop} [Decidable c] {p q : Prog Q R α} (h : Plain p) (h' : Plain q) :
    Plain (if c then p else q) := by split <;> assumption
end Ev

section Near
open Finset _root_.Seed _root_.Seed.Session
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types} {q q' : Plan p τ} {e e' : Env p τ}
  {m m' m₁ : Member p τ} {x : Inbox p τ} {y : Post p τ}

/-- The second state is the first but for the points that it holds. -/
def Near (m m' : Member p τ) : Prop :=
  ∃ h, m' = { m with held := h } ∧ ∀ i, (h i).map (·.1) = (m.held i).map (·.1)

theorem receive_fst (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) (i : F) :
    ((receive q e m x i).map (·.1)).map (·.1) = match x i with
      | some (.deal d, _) => if i ∈ members e m then some d else none | _ => none := by
  unfold receive
  rcases x i with _ | ⟨b, part, c⟩
  · rfl
  · cases b <;> try rfl
    dsimp only
    split_ifs
    · rfl
    · split <;> rfl
    · rfl

/-- What two sides of a round share. -/
structure Alike (q q' : Plan p τ) (e e' : Env p τ) : Prop where
  s : e'.s = e.s
  me : e'.me = e.me
  vk : e'.vk = e.vk
  ek : (q'.kem.keygen e'.seed).1 = (q.kem.keygen e.seed).1
  low : q'.low = q.low
  decCoin : q'.decCoin = q.decCoin
  decShown : q'.decShown = q.decShown
  decCol : q'.decCol = q.decCol
  unflat : q'.unflat = q.unflat

theorem settle_near (hs : e'.s = e.s) (hn : Near m m') (h : settle q e m = some (m₁, y)) :
    ∃ r ∈ settle q' e' m', Near m₁ r.1 := by
  obtain ⟨hd, rfl, hh⟩ := hn
  cases e'
  dsimp only at hs
  subst hs
  have hc : (fun i => ((hd i).map (·.1)).filter fun _ => p.T e.s ≤ (m.tally i).1 ∧ (m.tally i).2 = ∅) =
      fun i => ((m.held i).map (·.1)).filter fun _ => p.T e.s ≤ (m.tally i).1 ∧ (m.tally i).2 = ∅ := by
    funext i; rw [hh]
  unfold settle at h ⊢
  dsimp only at h ⊢
  rw [hc]
  split_ifs at h with c1 c2 <;> cases h
  · exact ⟨_, (if_neg c1).trans (if_pos c2), hd, rfl, hh⟩
  · exact ⟨_, (if_neg c1).trans (if_neg c2), hd, rfl, hh⟩

theorem round_eq {s : Option Step} (hl : m.last = s) : Session.round q e m x = match (generalizing := false) s with
    | none => join q e m | some .join => deal q e m x | some .deal => state q e m x | some .state => answer q e m x
    | some .answer => file q e m x | some .file => echo q e m x | some .echo => coin q e m x
    | some .coin => spread q e m x | some .spread => gather q e m x | some .gather => «show» q e m x
    | some .show => none := by subst hl; rfl

/-- The count of goods and the complainers, as the step answer makes them. -/
def tallyOf (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) : F → ℕ × Finset F := fun i =>
  match m.held i with
  | some d => (#(said q e m x i d.1 true), (said q e m x i d.1 false).erase i) | none => (0, ∅)
theorem answer_eq (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) : ∃ c b, answer q e m x =
    if ∀ i, (tallyOf q e m x i).2 = ∅ then settle q e { m with tally := tallyOf q e m x } else
      plain { m with tally := tallyOf q e m x, last := some .answer } c b := ⟨_, _, rfl⟩

theorem answer_near (hs : e'.s = e.s) (hn : Near m m') (h : answer q e m x = some (m₁, y))
    (hr : runOf q' e' m' = runOf q e m)
    (hi : ∀ i d, m.held i = some d → q'.id (runOf q e m) i d.1 = q.id (runOf q e m) i d.1) :
    ∃ r ∈ answer q' e' m' x, Near m₁ r.1 := by
  obtain ⟨hd, rfl, hh⟩ := hn
  obtain ⟨c1, b1, e1⟩ := answer_eq q e m x
  obtain ⟨c2, b2, e2⟩ := answer_eq q' e' { m with held := hd } x
  have ht : tallyOf q' e' { m with held := hd } x = tallyOf q e m x := by
    funext i
    have := hh i
    unfold tallyOf
    dsimp only
    rcases h1 : hd i with _ | d <;> rcases h2 : m.held i with _ | d' <;> rw [h1, h2] at this <;>
      simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at this
    simp only [said, members, hs, this, hr, hi i d' h2]
  rw [e1] at h
  rw [e2, ht]
  split_ifs at h ⊢ with c
  · refine settle_near hs ?_ h
    exact ⟨hd, rfl, hh⟩
  · cases h; exact ⟨_, rfl, hd, rfl, hh⟩

theorem round_near (a : Alike q q' e e') (hn : Near m m') (h : Session.round q e m x = some (m₁, y))
    (hr : m.last = some .state ∨ m.last = some .gather → runOf q' e' m' = runOf q e m)
    (hi : m.last = some .state → ∀ i d, m.held i = some d → q'.id (runOf q e m) i d.1 = q.id (runOf q e m) i d.1)
    (ho : m.last = some .answer → ∀ i j d, m.held i = some d → (reopens q' e' m' x i j d.1 ↔ reopens q e m x i j d.1)) :
    ∃ r ∈ Session.round q' e' m' x, Near m₁ r.1 := by
  obtain ⟨hd, rfl, hh⟩ := hn
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  cases e'
  cases q'
  dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9
  subst a1 a2 a3 a5 a6 a7 a8 a9
  obtain ⟨s, hl⟩ : ∃ s, m.last = s := ⟨_, rfl⟩
  rw [round_eq hl] at h
  rw [round_eq (m := { m with held := hd }) hl]
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> dsimp only at h ⊢
  · cases h; exact ⟨_, rfl, hd, rfl, hh⟩
  · unfold deal at h ⊢
    dsimp only at h ⊢
    rw [a4]
    obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; refine ⟨_, Option.mem_def.2 (if_pos c), ?_⟩; exact ⟨hd, rfl, hh⟩
  · cases h
    refine ⟨_, rfl, _, rfl, fun i => ?_⟩
    dsimp only
    rw [receive_fst, receive_fst]
    rfl
  · exact answer_near (e := e) rfl ⟨hd, rfl, hh⟩ h (hr (.inl hl)) (hi hl)
  · unfold file at h ⊢
    refine settle_near (e := e) rfl ?_ h
    refine ⟨hd, ?_, hh⟩
    dsimp only
    congr 1
    funext i
    congr 1
    refine Finset.filter_congr fun j _ => not_congr ?_
    have := hh i
    rcases h1 : hd i with _ | d <;> rcases h2 : m.held i with _ | d' <;> rw [h1, h2] at this <;>
      simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at this
    · simp
    · simp only [Option.mem_def, Option.some.injEq, exists_eq_left', this]
      exact ho hl i j d' h2
  · unfold echo at h ⊢
    dsimp only at h ⊢
    split_ifs at h with c
    cases h; refine ⟨_, Option.mem_def.2 (if_neg c), ?_⟩; exact ⟨hd, rfl, hh⟩
  · unfold coin at h ⊢
    by_cases c : #{j ∈ members e m | ∃ a, x j = some (.echo, a)} < p.T e.s
    · rw [if_pos c] at h; cases h
    · rw [if_neg c] at h; cases h; refine ⟨_, Option.mem_def.2 (if_neg c), ?_⟩; exact ⟨hd, rfl, hh⟩
  · unfold spread at h ⊢
    obtain ⟨W, hW, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨_, Option.map_eq_some_iff.2 ⟨W, hW, rfl⟩, hd, rfl, hh⟩
  · unfold gather at h ⊢
    obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨W, hW, rfl⟩, hd, rfl, hh⟩
  · unfold «show» at h ⊢
    obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨_, Option.bind_eq_some_iff.2 ⟨W, hW, Option.bind_eq_some_iff.2 ⟨g, hg, rfl⟩⟩, hd, ?_, hh⟩
    have e1 := hr (.inr hl)
    dsimp only
    unfold tableOf
    rw [e1]
    rfl
  · cases h

/-- A dealer's post is held only from a member. -/
theorem round_held (h : Session.round q e m x = some (m₁, y)) (i : F) (hi : (m₁.held i).isSome) :
    (m.held i).isSome ∨ i ∈ p.committee e.s := by
  have st : ∀ {m : Member p τ}, settle q e m = some (m₁, y) → m₁.held = m.held := fun h => by
    unfold settle at h
    dsimp only at h
    split_ifs at h <;> cases h <;> rfl
  unfold Session.round at h
  split at h
  · cases h; exact .inl hi
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; exact .inl hi
  · cases h
    right
    have := receive_fst q e m x i
    dsimp only at hi
    rcases hx : receive q e m x i with _ | r
    · rw [hx] at hi; cases hi
    · rw [hx] at this
      split at this
      · split_ifs at this with c
        · exact (Finset.mem_filter.1 c).1
        · cases this
      · cases this
  · unfold answer at h
    dsimp only at h
    split_ifs at h
    · rw [st h] at hi; exact .inl hi
    · cases h; exact .inl hi
  · rw [st h] at hi; exact .inl hi
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    cases h; exact .inl hi
  · unfold coin at h
    split_ifs at h <;> cases h <;> exact .inl hi
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact .inl hi
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; exact .inl hi
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; exact .inl hi
  · cases h

/-- The step after a round: a dealing follows the join alone, and a join the start. -/
theorem round_last (h : Session.round q e m x = some (m₁, y)) :
    ((y.2.1 matches .deal _) = true ↔ m₁.last = some .deal) ∧ (m₁.last = some .deal ↔ m.last = some .join) ∧
      (m₁.last = some .join ↔ m.last = none) ∧ m₁.last ≠ none := by
  have st : ∀ {m' : Member p τ}, settle q e m' = some (m₁, y) → (y.2.1 matches .deal _) = false ∧
      (m₁.last = some .echo ∨ m₁.last = some .file) := fun h => by
    unfold settle at h
    dsimp only at h
    split_ifs at h <;> cases h
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inr rfl⟩
  unfold Session.round at h
  split at h <;> rename_i hl <;> rw [hl]
  · cases h; simp
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; simp
  · cases h; simp
  · unfold answer at h
    dsimp only at h
    split_ifs at h
    · obtain ⟨h1, h2 | h2⟩ := st h <;> simp [h1, h2]
    · cases h; simp
  · obtain ⟨h1, h2 | h2⟩ := st h <;> simp [h1, h2]
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    cases h; simp
  · unfold coin at h
    split_ifs at h <;> cases h <;> simp
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h; simp
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; simp
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; simp
  · cases h
end Near

end Refine.Seed.SessionTop.Proof.Wrap
