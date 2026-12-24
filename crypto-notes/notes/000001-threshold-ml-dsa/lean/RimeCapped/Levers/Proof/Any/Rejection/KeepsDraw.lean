import RimeCapped.Levers.Proof.Any.Rejection.KeepsPut
/-! # A new attempt keeps the records in order -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open RimeCapped.Any.Teams (update_some)
variable {G : Sharing} {κ : Choice} {A : Mat} {key : Key G} {t : Shared G} {i : Party G} {slot : ℕ} {join : Option (Join G)} {l : G.ρ.Low}
  {keys : G.ρ.Keys}

/-- The attempt n is named by the join. -/
def Joins (join : Option (Join G)) (n : Name G) : Prop := ∃ x ∈ join, n.1 ∈ x.S.honest ∧ n.2 = x.num n.1
namespace Wf
variable (W : Wf key t) (may : t.MayDraw i slot join)
include W may
theorem joins_free {n u} (h : t.log.attempts n = some u) (j : Joins join n) : u.stage = .drawn ∧ u.team = none := by
  obtain ⟨x, hx, a, b⟩ := j
  obtain ⟨-, q, r⟩ := may.2.2 x hx
  have e : n.1 ≠ i := fun e => by
    have : n = t.next i := Prod.ext e (b.trans (e ▸ q))
    rw [this, W.next_none] at h; cases h
  obtain ⟨u', p, z⟩ := r n.1 (mem_erase.2 ⟨e, a⟩)
  rw [← b, Option.mem_def, h] at p
  exact Option.some.inj p ▸ z
omit may in
theorem drawn_old {n u} (h : t.log.attempts n = some u) : (t.drawn κ i slot join l keys).log.attempts n =
    some (if Joins join n then { u with team := some (t.next i) } else u) := by
  have e : n ≠ t.next i := fun e => by rw [e, W.next_none] at h; cases h
  rw [Shared.drawn, drawn_attempts, update_of_ne e, h, Option.map_some]; exact congrArg some (if_congr .rfl rfl rfl)
theorem drawn_kept {n u m} (h : t.log.attempts n = some u) (a : u.team = some m ∨ u.stage ≠ .drawn) :
    (t.drawn κ i slot join l keys).log.attempts n = some u := by
  rw [W.drawn_old h, if_neg fun j => ?_]
  have := W.joins_free may h j
  rcases a with a | a
  · rw [this.2] at a; cases a
  · exact a this.1
omit W may in
theorem drawn_new : (t.drawn κ i slot join l keys).log.attempts (t.next i) =
    some ⟨slot, if Joins join (t.next i) then some (t.next i) else none, .drawn, none, ⟨l, none, 0, 0, 0⟩⟩ := by
  rw [Shared.drawn, drawn_attempts, update_self, Option.map_some, Joins]; split_ifs <;> rfl
theorem drawn_cases {n u'} (h : (t.drawn κ i slot join l keys).log.attempts n = some u') :
    t.log.attempts n = some u' ∧ ¬ Joins join n ∨ u'.stage = .drawn ∧ u'.kept = none ∧ u'.val.tried = none ∧
      (n = t.next i ∨ (t.log.attempts n).isSome) ∧ u'.team = if Joins join n then some (t.next i) else none := by
  by_cases e : n = t.next i
  · subst e; rw [drawn_new] at h; obtain rfl := Option.some.inj h; exact .inr ⟨rfl, rfl, rfl, .inl rfl, rfl⟩
  rcases hu : t.log.attempts n with _ | u
  · rw [Shared.drawn, drawn_attempts, update_of_ne e, hu] at h; cases h
  rw [W.drawn_old hu] at h
  obtain rfl := Option.some.inj h
  by_cases j : Joins join n
  · have s := (W.joins_free may hu j).1
    simp only [if_pos j]
    exact .inr ⟨s, W.unkept _ _ hu (by simp [s]), W.untried _ _ hu s, .inr rfl, trivial⟩
  · simp only [if_neg j]; exact .inl ⟨trivial, j⟩
omit may in
theorem drawn_team {m T} (h : t.log.teams m = some T) : (t.drawn κ i slot join l keys).log.teams m = some T := by
  have e : m ≠ t.next i := fun e => by rw [e, W.next_team] at h; cases h
  rw [Shared.drawn, drawn_teams]
  cases join
  exacts [h, (update_of_ne e ..).trans h]
omit W may in
theorem drawn_team_cases {m T} (h : (t.drawn κ i slot join l keys).log.teams m = some T) :
    t.log.teams m = some T ∨ m = t.next i ∧ ∃ x ∈ join, T = ⟨x.S, x.num, l + x.base, x.offsets, keys, none, 0⟩ := by
  rw [Shared.drawn, drawn_teams] at h
  cases join
  · exact .inl h
  · rcases update_some h with ⟨a, b⟩ | ⟨-, h⟩
    exacts [.inr ⟨a, _, rfl, b⟩, .inl h]
theorem drawn : Wf key (t.drawn κ i slot join l keys) where
  holder j hj := by
    have e : j ≠ i := fun e => (mem_names.1 (W.next_mem may)).1 (e ▸ hj)
    exact (congrArg Books.slots (update_of_ne e ..)).trans (W.holder j hj)
  named n u h := by
    have up (j) : (t.books j).att ≤ ((t.drawn κ i slot join l keys).books j).att := by
      by_cases e : j = i
      · subst e; simp [Shared.drawn, Books.drawn]
      · simp [Shared.drawn, e]
    have old (v) (h : t.log.attempts n = some v) := And.imp_right (·.trans_le (up _)) (W.named n v h)
    rcases W.drawn_cases may h with ⟨h, -⟩ | ⟨-, -, -, rfl | h, -⟩
    · exact old _ h
    · exact ⟨W.next_mem may, by simp [Shared.drawn, Shared.next, Books.drawn]⟩
    · obtain ⟨v, h⟩ := Option.isSome_iff_exists.1 h; exact old _ h
  team n u m h e := by
    rcases W.drawn_cases may h with ⟨h, -⟩ | ⟨-, -, -, -, z⟩
    · obtain ⟨T, a, b⟩ := W.team n u m h e; exact ⟨T, W.drawn_team a, b⟩
    · rw [e] at z
      split_ifs at z with j
      obtain rfl := Option.some.inj z
      obtain ⟨x, rfl, a, b⟩ := j
      exact ⟨_, update_self .., a, b.symm⟩
  member m T h := by
    rcases drawn_team_cases h with h | ⟨rfl, x, rfl, rfl⟩
    · obtain ⟨a, b, c⟩ := W.member m T h
      refine ⟨a, b, fun k hk => ?_⟩
      obtain ⟨u, p, q⟩ := c k hk
      exact ⟨u, W.drawn_kept may p (.inl q), q⟩
    · obtain ⟨a, b, c⟩ := may.2.2 x rfl
      refine ⟨a, b, fun k hk => ?_⟩
      have j : Joins (some x) (k, x.num k) := ⟨x, rfl, hk, rfl⟩
      by_cases e : k = i
      · subst e
        have e' : (k, x.num k) = t.next k := Prod.ext rfl b
        dsimp only
        rw [e'] at j ⊢
        exact ⟨_, drawn_new, if_pos j⟩
      · obtain ⟨u, p, -⟩ := c k (mem_erase.2 ⟨e, hk⟩)
        exact ⟨_, W.drawn_old p, by rw [if_pos j]⟩
  untried n u h s := by
    rcases W.drawn_cases may h with ⟨h, -⟩ | ⟨-, -, z, -⟩
    exacts [W.untried n u h s, z]
  unkept n u h s := by
    rcases W.drawn_cases may h with ⟨h, -⟩ | ⟨-, z, -⟩
    exacts [W.unkept n u h s, z]
  kept n u h s := by
    rcases W.drawn_cases may h with ⟨h, -⟩ | ⟨z, -⟩
    exacts [W.kept n u h s, by simp [z] at s]
  offset n u v e m T h a b c d := by
    rcases W.drawn_cases may h with ⟨h, -⟩ | ⟨-, z, -⟩
    · obtain ⟨T', p, -⟩ := W.team n u m h c
      obtain rfl : T' = T := Option.some.inj ((W.drawn_team p).symm.trans d)
      exact W.offset n u v e m _ h a b c p
    · rw [z] at a; cases a
  aimed m T I y h a k hk := by
    rcases drawn_team_cases h with h | ⟨-, x, -, rfl⟩
    · obtain ⟨u, v, p, q, r, s⟩ := W.aimed m T I y h a k hk
      exact ⟨u, v, W.drawn_kept (m := m) may p (.inr fun e => by simp [e] at s), q, r, s⟩
    · cases a
  fit m T h a := by
    rcases drawn_team_cases h with h | ⟨-, x, -, rfl⟩
    exacts [W.fit m T h a, absurd rfl a]
  flagged n u h s := by
    rcases W.drawn_cases may h with ⟨h', -⟩ | ⟨z, -⟩
    · obtain ⟨T, I, y, ⟨-, b, ⟨m, c, d⟩, e⟩, z⟩ := W.flagged n u h' s
      exact ⟨T, I, y, ⟨h, b, ⟨m, c, W.drawn_team d⟩, e⟩, z⟩
    · simp [z] at s
  taken n h := by
    obtain ⟨u, m, T, a, b, c, d⟩ := W.taken n h
    refine ⟨u, m, T, W.drawn_kept may a (.inl b), b, W.drawn_team c, fun k hk => ?_⟩
    obtain ⟨u', p, q⟩ := d k hk
    exact ⟨u', W.drawn_kept (m := m) may p (.inr (by simp [q])), q⟩
end Wf
end RimeCapped.Levers.Any.Teams
