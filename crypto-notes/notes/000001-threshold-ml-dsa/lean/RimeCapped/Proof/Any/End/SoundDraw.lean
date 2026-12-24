import RimeCapped.Proof.Any.End.SoundPut
/-! # Any T of N: a draw keeps the invariant -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {g : Bytes → Out} {u : Joint S} {T : Table}

/-- The attempt m belongs to the team that a draw joins. -/
def Joins (join : Option (Join G)) (m : Name G) : Prop := ∃ x ∈ join, m.1 ∈ x.S.honest ∧ m.2 = x.num m.1
section
variable (l : Log G) (n : Name G) (ℓ : ℕ) (join : Option (Join G)) (k : G.ρ.Low) (keys : G.ρ.Keys) (v : G.ρ.Index) (τ : Sim.Toss G)
theorem drawn_attempts (m : Name G) : (l.drawn n ℓ join k keys v τ).attempts m =
    (update l.attempts n (some ⟨ℓ, none, .drawn, none, v⟩) m).map fun w => if Joins join m then { w with team := some n } else w := by
  cases join <;> simp [Core.Record.drawn, Core.Record.put, Joins]
theorem drawn_teams : (l.drawn n ℓ join k keys v τ).teams =
    join.elim l.teams fun x => update l.teams n (some ⟨x.S, x.num, k + x.base, keys, none, τ⟩) := by cases join <;> rfl
theorem drawn_aimed : (l.drawn n ℓ join k keys v τ).aimed = l.aimed := by cases join <;> rfl
theorem drawn_flagged : (l.drawn n ℓ join k keys v τ).flagged = l.flagged := by cases join <;> rfl
end
theorem members_iff {x : Join G} {n : Name G} (h1 : n.1 ∈ x.S.honest) (h2 : x.num n.1 = n.2) (shown t c m) :
    (∃ l, (Sim.arm shown t n.1 x c).members n l = m) ↔ m.1 ∈ x.S.honest ∧ m.2 = x.num m.1 := by
  constructor
  · rintro ⟨l, rfl⟩
    refine Fin.cases ⟨h1, h2.symm⟩ (fun j => ⟨?_, rfl⟩) l
    exact mem_of_mem_erase (mem_toList.1 (List.getElem_mem j.2))
  · rintro ⟨h3, h4⟩
    by_cases e : m.1 = n.1
    · exact ⟨0, Prod.ext e.symm (h2.symm.trans (e ▸ h4.symm))⟩
    · obtain ⟨j, hj, e'⟩ := List.mem_iff_getElem.1 (mem_toList.2 (mem_erase.2 ⟨e, h3⟩))
      exact ⟨Fin.succ ⟨j, hj⟩, Prod.ext e' ((congrArg x.num e').trans h4.symm)⟩
theorem mem_armOf {shown : Key G} {t i join τ y} (h : armOf shown t i join τ = some y) :
    ∃ x, join = some x ∧ τ.o.isSome ∧ y = Sim.arm shown t i x τ.c := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hx
  exact ⟨x, h1, (of_decide_eq_true h2).1, rfl⟩

theorem Sound.draw (h : Sound g (u, T)) {shown : Key G} {i ℓ join} (keys k τ t)
    (hj : ∀ x ∈ join, u.s.log.MayJoin (i, (u.b.books i).att) x) : Sound g (u.drawn i ℓ join keys k τ (armOf shown t i join τ), T) := by
  obtain ⟨n, hn⟩ : ∃ n : Name G, n = (i, (u.b.books i).att) := ⟨_, rfl⟩
  have hi : i = n.1 := by rw [hn]
  obtain ⟨l, hl⟩ : ∃ l, l = u.s.log.drawn n ℓ join (Row.low k) keys k τ := ⟨_, rfl⟩
  have new {m w} (e : u.s.log.attempts m = some w) : m ≠ n := by rintro rfl; have := h.drawn _ w e; rw [hn] at this; exact lt_irrefl _ this
  have newt {m w} (e : u.s.log.teams m = some w) : m ≠ n := let ⟨_, e, _⟩ := (h.member m w e).2 m (h.member m w e).1; new e
  have free {m} (j : Joins join m) (ne : m ≠ n) : ∃ w, u.s.log.attempts m = some w ∧ w.team = none := by
    obtain ⟨x, hx, h1, h2⟩ := j
    obtain ⟨-, h3, h4⟩ := hn ▸ hj x hx
    obtain ⟨w, hw, -, e⟩ := h4 m.1 (mem_erase.2 ⟨fun e => ne (Prod.ext e (h2.trans (e ▸ h3))), h1⟩)
    exact ⟨w, by rw [← h2] at hw; exact hw, e⟩
  have forth {m w0} (e : u.s.log.attempts m = some w0) :
      ∃ w, l.attempts m = some w ∧ w.stage = w0.stage ∧ ∀ m', w0.team = some m' → w.team = some m' := by
    rw [hl, drawn_attempts, update_of_ne (new e), e]
    refine ⟨_, rfl, by split_ifs <;> rfl, fun m' e' => ?_⟩
    split_ifs with j
    · obtain ⟨w, h1, h2⟩ := free j (new e)
      cases e.symm.trans h1; cases h2.symm.trans e'
    · exact e'
  have back {m w} (e : l.attempts m = some w) : (m = n ∨ ∃ w0, u.s.log.attempts m = some w0 ∧ w.stage = w0.stage) ∧
      ∀ m', w.team = some m' → Joins join m ∧ m' = n ∨ ∃ w0, u.s.log.attempts m = some w0 ∧ w0.team = some m' := by
    rw [hl, drawn_attempts] at e
    obtain ⟨w0, h0, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨(update_some h0).imp (·.1) fun x => ⟨w0, x.2, by split_ifs <;> rfl⟩, fun m' e' => ?_⟩
    split_ifs at e' with j
    · exact .inl ⟨j, (Option.some.inj e').symm⟩
    · obtain ⟨-, rfl⟩ | ⟨-, h1⟩ := update_some h0
      exacts [(nomatch e'), .inr ⟨w0, h1, e'⟩]
  have joined {m} (j : Joins join m) : ∃ w, l.attempts m = some w ∧ w.team = some n := by
    simp only [hl, drawn_attempts, if_pos j]
    by_cases e : m = n
    · subst e; rw [update_self]; exact ⟨_, rfl, rfl⟩
    · obtain ⟨w, h1, -⟩ := free j e
      rw [update_of_ne e, h1]; exact ⟨_, rfl, rfl⟩
  have keep {m w} (e : u.s.log.teams m = some w) : l.teams m = some w := by
    rw [hl, drawn_teams]; cases join
    exacts [e, (update_of_ne (newt e) _ _).trans e]
  have made {x} (e : join = some x) : l.teams n = some ⟨x.S, x.num, Row.low k + x.base, keys, none, τ⟩ := by
    rw [hl, drawn_teams, e]; exact update_self ..
  have teams {m w} (e : l.teams m = some w) :
      u.s.log.teams m = some w ∨ m = n ∧ ∃ x, join = some x ∧ w = ⟨x.S, x.num, Row.low k + x.base, keys, none, τ⟩ := by
    rw [hl, drawn_teams] at e; cases join
    exacts [.inl e, (update_some e).symm.imp (·.2) fun x => ⟨x.1, _, rfl, x.2⟩]
  have old {m w z} (e : l.teams m = some w) (a : w.aim = some z) : u.s.log.teams m = some w := by
    obtain e | ⟨-, x, -, rfl⟩ := teams e
    exacts [e, (nomatch a)]
  have members {y m} (e : armOf shown t i join τ = some y) : (∃ j, y.members n j = m) ↔ Joins join m := by
    obtain ⟨x, rfl, -, rfl⟩ := mem_armOf e
    obtain ⟨h1, h2, -⟩ := hn ▸ hj x rfl
    rw [hi, members_iff h1 h2]; simp [Joins]
  have att (j) : (u.b.books j).att ≤ (update u.b.books i ((u.b.books i).drawn 1) j).att := by
    by_cases e : j = i
    · subst e; rw [update_self]; exact Nat.le_succ _
    · rw [update_of_ne e]
  unfold Joint.drawn drawnBox
  rw [← hn, ← hl]
  refine ⟨h.loaded, h.table, fun m w e => ?_, fun m w m' e e' => ?_, fun m w e => ?_, fun m w z e a => h.met m w z (old e a) a,
    fun lost m w z m' w' z' e a e' a' => h.unique lost m w z m' w' z' (old e a) a (old e' a') a', fun y e => ?_, fun m w z e a all => ?_,
    fun m y e => ?_, fun m x m' e e' => ?_, fun m y e => ?_, fun m x e r => ?_⟩
  · obtain rfl | ⟨w0, h0, -⟩ := (back e).1
    · rw [hn]; dsimp only; rw [update_self]; exact Nat.lt_succ_self _
    · exact (h.drawn m w0 h0).trans_le (att _)
  · obtain ⟨⟨x, hx, j⟩, rfl⟩ | ⟨w0, h0, e0⟩ := (back e).2 m' e'
    · exact ⟨_, made hx, j⟩
    · obtain ⟨t', h1, h2⟩ := h.team m w0 m' h0 e0
      exact ⟨t', keep h1, h2⟩
  · obtain e | ⟨rfl, x, hx, rfl⟩ := teams e
    · refine ⟨(h.member m w e).1, fun m' hm => ?_⟩
      obtain ⟨w0, h0, e0⟩ := (h.member m w e).2 m' hm
      obtain ⟨w', h1, -, h2⟩ := forth h0
      exact ⟨w', h1, h2 _ e0⟩
    · obtain ⟨h1, h2, -⟩ := hn ▸ hj x hx
      exact ⟨⟨h1, h2.symm⟩, fun m' hm => joined ⟨x, hx, hm⟩⟩
  · obtain ⟨h1, m, w, I, h2, h3⟩ := h.written y e
    exact ⟨by rw [hl]; dsimp only; rw [drawn_aimed]; exact h1, m, w, I, keep h2, h3⟩
  · rw [hl]; dsimp only; rw [drawn_flagged]
    refine h.flagged m w z (old e a) a fun m' hm => ?_
    obtain ⟨w0, h0, -⟩ := (h.member m w (old e a)).2 m' hm
    obtain ⟨w1, h1, s⟩ := all m' hm
    obtain ⟨w2, h2, e2, -⟩ := forth h0
    cases h1.symm.trans h2
    exact ⟨w0, h0, e2 ▸ s⟩
  · by_cases e' : m = n
    · subst e'; dsimp only at e; rw [update_self] at e; obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
    · exact h.plan m y ((update_of_ne e' _ _).symm.trans e)
  · obtain ⟨x0, h0, rfl⟩ := Option.map_eq_some_iff.1 e
    split_ifs at e' with j
    · obtain ⟨y, hy, j⟩ := j
      cases e'; exact joined ((members hy).1 j)
    · obtain ⟨-, rfl⟩ | ⟨-, h1⟩ := update_some h0
      · exact nomatch e'
      · obtain ⟨w0, h2, h3⟩ := h.lead m x0 m' h1 e'
        obtain ⟨w, h4, -, h5⟩ := forth h2
        exact ⟨w, h4, h5 _ h3⟩
  · by_cases e' : m = n
    · subst e'; dsimp only at e; rw [update_self] at e
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨x, hx, o, ey⟩ := mem_armOf hy
      exact ⟨_, made hx, o, by rw [ey]; rfl, fun m' hm => (members hy).2 ⟨x, hx, hm⟩⟩
    · obtain ⟨t', h1, h2⟩ := h.armed m y ((update_of_ne e' _ _).symm.trans e)
      exact ⟨t', keep h1, h2⟩
  · obtain ⟨x0, h0, rfl⟩ := Option.map_eq_some_iff.1 e
    have r0 : x0.responded := by split_ifs at r <;> exact r
    obtain ⟨-, rfl⟩ | ⟨-, h1⟩ := update_some h0
    · exact nomatch r0
    · obtain ⟨w0, h2, h3⟩ := h.responded m x0 h1 r0
      obtain ⟨w, h4, h5, -⟩ := forth h2
      exact ⟨w, h4, h5.trans h3⟩
end RimeCapped.Any.End
