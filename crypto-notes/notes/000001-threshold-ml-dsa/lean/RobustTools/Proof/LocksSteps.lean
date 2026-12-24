import RobustTools.Proof.LocksHosts
/-! What one strict step of a tally or of a lock changes. -/
noncomputable section
namespace RobustTools.Proof.Lock
open Finset Function Classical Common Tallying
open Committing (State)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f}

/-- The simulation of tallies as a host. -/
abbrev tallyHost (G : Tallying H f) := under (ro (V := fun _ : G.commits.Hash => G.Dg) fun _ => unif G.Dg)
  (steps ideal (fun L κ j a d => L.Others κ a.P j ∧ (L.goal κ a d).Tight a.rings) True)
abbrev Tally (G : Tallying H f) := (G.commits.State × G.Log) × Tab fun _ : G.commits.Hash => G.Dg

theorem seat_put (s : G.commits.State) (κ j x κ' l) : (s.put κ j x).seat κ' l = if κ' = κ ∧ l = j then some x else s.seat κ' l := by
  simp only [State.put]
  by_cases a : κ' = κ
  · subst a
    by_cases b : l = j
    · subst b; simp
    · simp [b]
  · simp [a]

/-- The frame under which a sender has committed. -/
def frame (s : G.commits.State) (κ : G.Key) (j : H) : Option G.Frame := (s.seat κ j).map (·.frame)
/-- All honest senders have committed where a seat says so. -/
def Full (s : G.commits.State) : Prop := ∀ κ j x, s.seat κ j = some x → x.full → ∀ l ∈ x.frame.P \ G.corrupt, frame s κ l ≠ none
/-- A step that commits nothing. -/
structure Still (u u' : G.commits.State × G.Log) : Prop where
  frame : frame u'.1 = frame u.1
  full : Full u.1 → Full u'.1
  made : u'.2.made = u.2.made
  foul : u'.2.foul = u.2.foul

theorem Still.rfl {u : G.commits.State × G.Log} : Still u u := ⟨.refl _, id, .refl _, .refl _⟩

theorem still_put {s : G.commits.State} {L : G.Log} {κ j x x'} (e : s.seat κ j = some x) (fr : x'.frame = x.frame)
    (full : x'.full → x.full ∨ s.Others κ x.frame.P j) : Still (s, L) (s.put κ j x', L) := by
  have same : frame (s.put κ j x') = frame s := by
    funext κ' l
    simp only [frame, seat_put]
    split_ifs with c
    · rw [c.1, c.2, e, Option.map_some, Option.map_some, fr]
    · rfl
  refine ⟨same, fun h κ' l y hy k l' hl' => ?_, rfl, rfl⟩
  rw [same]
  rw [seat_put] at hy
  split_ifs at hy with c
  · obtain rfl := Option.some.inj hy
    obtain ⟨rfl, rfl⟩ := c
    rw [fr] at hl'
    rcases full k with k | k
    · exact h _ _ _ e k l' hl'
    · by_cases d : l' = l
      · simp [frame, d, e]
      · simpa [frame] using k l' (mem_erase.2 ⟨d, hl'⟩)
  · exact h _ _ _ hy k l' hl'

variable {u : Tally G}
theorem mem_tally {x : G.commits.Act G.Own} {r} (hr : r ∈ (tallyHost G x u).support) : ((r.1, r.2.1), r.2.2) ∈
    (lawWith (ro (V := fun _ : G.commits.Hash => G.Dg) fun _ => unif G.Dg)
      (steps ideal (fun L κ j a d => L.Others κ a.P j ∧ (L.goal κ a d).Tight a.rings) True x u.1) u.2).support := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact hy

theorem tally_hash {z r} (hr : r ∈ (tallyHost G (.hash z) u).support) : Still u.1 r.2.1 := by
  obtain ⟨y, -, e⟩ := mem_lawWith_map.1 (mem_tally hr)
  rw [← show u.1 = r.2.1 from congrArg (·.1.2) e]
  exact .rfl
theorem tally_root {κ j ρ r} (hr : r ∈ (tallyHost G (.root κ j ρ) u).support) : Still u.1 r.2.1 := by
  rw [show r.2.1 = ((u.1.1.reveal κ j ρ).2, u.1.2) from congrArg (·.1.2) (mem_lawWith_pure.1 (mem_tally hr))]
  unfold State.reveal
  split
  · rename_i e
    split_ifs
    · exact still_put e rfl .inr
    · exact .rfl
  · exact .rfl
theorem tally_give {κ j r} (hr : r ∈ (tallyHost G (.give κ j) u).support) : Still u.1 r.2.1 := by
  rw [show r.2.1 = ((u.1.1.give κ j).2, u.1.2) from congrArg (·.1.2) (mem_lawWith_pure.1 (mem_tally hr))]
  unfold State.give
  split
  · rename_i e
    split_ifs
    · exact still_put e rfl .inl
    · exact .rfl
  · exact .rfl
theorem tally_free {b r} (hr : r ∈ (tallyHost G (.free b) u).support) : Still u.1 r.2.1 := by
  obtain ⟨y, hy, e⟩ := mem_lawWith_map.1 (mem_tally hr)
  rw [← show (_, y.1.2) = r.2.1 from congrArg (·.1.2) e]
  have := (mem_lawWith_sample.1 hy).1
  simp only [ideal] at this
  split at this
  · rw [(PMF.mem_support_pure_iff _ _).1 this]
    exact ⟨rfl, id, rfl, rfl⟩
  · obtain ⟨β, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
    rw [← e]
    exact ⟨rfl, id, rfl, rfl⟩
theorem tally_list {κ j E r} (hr : r ∈ (tallyHost G (.list κ j E) u).support) :
    Still u.1 r.2.1 ∧ (r.1 = some True → ∃ x, u.1.1.seat κ j = some x ∧ x.full) := by
  obtain ⟨y, hy, e⟩ := mem_lawWith_map.1 (mem_tally hr)
  rw [← show (y.1.2, u.1.2) = r.2.1 from congrArg (·.1.2) e, ← show y.1.1 = r.1 from congrArg (·.1.1) e]
  have none' (hy : y ∈ (lawWith (ro (V := fun _ : G.commits.Hash => G.Dg) fun _ => unif G.Dg) (pure (none, u.1.1)) u.2).support) :
      Still u.1 (y.1.2, u.1.2) ∧ (y.1.1 = some True → ∃ x, u.1.1.seat κ j = some x ∧ x.full) := by
    rw [mem_lawWith_pure.1 hy]; exact ⟨.rfl, nofun⟩
  unfold State.test at hy
  split at hy
  · rename_i e'
    split at hy
    · split_ifs at hy
      · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy
        exact ⟨still_put e' rfl .inl, fun e => ⟨_, e', ((of_eq_true (Option.some.inj e)).2 trivial).1⟩⟩
      · exact none' hy
    · exact none' hy
  · exact none' hy
theorem tally_commit {κ j a d r} (hr : r ∈ (tallyHost G (.commit κ j a d) u).support) (op : u.1.1.Open κ j a) :
    (∀ κ' l, frame r.2.1.1 κ' l = if κ' = κ ∧ l = j then some a else frame u.1.1 κ' l) ∧ (Full u.1.1 → Full r.2.1.1) ∧
    (∀ κ' l, (r.2.1.2.made κ' l).map (·.1) = if κ' = κ ∧ l = j then some a else (u.1.2.made κ' l).map (·.1)) ∧
    (r.2.1.2.foul → u.1.2.foul ∨ u.1.2.Fouls κ j a) := by
  have := mem_tally hr
  obtain ⟨⟨s, L⟩, T⟩ := u
  simp only [steps, if_pos op] at this
  obtain ⟨y, hy, this⟩ := mem_lawWith_seq.1 this
  obtain ⟨z, hz, this⟩ := mem_lawWith_seq.1 this
  obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (mem_lawWith_sample.1 hy).1
  obtain ⟨salt, -, hz⟩ := mem_lawWith_seq.1 hz
  obtain ⟨g, -, hz⟩ := mem_lawWith_seq.1 hz
  rw [show r.2.1 = (z.1.2, y.1.2) from congrArg (·.1.2) (mem_lawWith_pure.1 this), mem_lawWith_pure.1 hz, ← e]
  have fr (κ' l) (s' : G.commits.State) (x : G.commits.Seat) :
      frame (s'.put κ j x) κ' l = if κ' = κ ∧ l = j then some x.frame else frame s' κ' l := by
    simp only [frame, seat_put]; split_ifs <;> rfl
  refine ⟨fun κ' l => fr .., fun h κ' l x hx k l' hl' => ?_, fun κ' l => ?_, id⟩
  · rw [fr]
    rw [seat_put] at hx
    split_ifs at hx with c
    · obtain rfl := Option.some.inj hx; exact k.elim
    · split_ifs
      · exact nofun
      · exact h _ _ _ hx k l' hl'
  · by_cases c : κ' = κ
    · subst c
      by_cases c' : l = j
      · subst c'; simp
      · simp [c']
    · simp [c]

section Locks
variable {S : Locking H} {v : S.State × Tb S}
theorem mem_lock {x : S.Act} {r} (hr : r ∈ (lockHost S True x v).support) :
    ((r.1, r.2.1), r.2.2) ∈ (lawWith (lazyHash S) (Locking.steps True x v.1) v.2).support := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact hy
theorem lock_hash {z r} (hr : r ∈ (lockHost S True (.hash z) v).support) : r.2.1 = v.1 := by
  obtain ⟨y, -, e⟩ := mem_lawWith_map.1 (mem_lock hr)
  exact (congrArg (·.1.2) e).symm
theorem lock_test {x P notes pre r} (hr : r ∈ (lockHost S True (.test x P notes pre) v).support) :
    r.2.1 = v.1 ∧ (r.1 → ∀ l ∈ P, ∀ y, v.1.noted x l = some (y, notes l) → v.1.locked x l) := by
  obtain ⟨y, -, e⟩ := mem_lawWith_map.1 (mem_lock hr)
  refine ⟨(congrArg (·.1.2) e).symm, fun ok => ?_⟩
  rw [← show _ = r.1 from congrArg (·.1.1) e] at ok
  exact ok.2 trivial
theorem lock_lock {x j r} (hr : r ∈ (lockHost S True (.lock x j) v).support) :
    r.2.1.noted = v.1.noted ∧ ∀ x' l, r.2.1.locked x' l → v.1.locked x' l ∨ (x' = x ∧ l = j) := by
  rw [show r.2.1 = _ from congrArg (·.1.2) (mem_lawWith_pure.1 (mem_lock hr))]
  exact ⟨rfl, fun _ _ h => h.imp_right fun c => ⟨c.1, c.2.1⟩⟩
theorem lock_note {x j r} (hr : r ∈ (lockHost S True (.note x j) v).support) : (r.1 = none ∧ r.2.1 = v.1) ∨
    j ∉ S.corrupt ∧ v.1.noted x j = none ∧ ∃ y h, r.1 = some h ∧
      r.2.1 = { v.1 with noted := update v.1.noted x (update (v.1.noted x) j (some (y, h))) } := by
  have := mem_lock hr
  simp only [Locking.steps] at this
  split_ifs at this with c
  · obtain ⟨y, -, this⟩ := mem_lawWith_seq.1 this
    obtain ⟨h, -, this⟩ := mem_lawWith_seq.1 this
    have e := mem_lawWith_pure.1 this
    exact .inr ⟨c.1, c.2, _, _, congrArg (·.1.1) e, congrArg (·.1.2) e⟩
  · have e := mem_lawWith_pure.1 this
    exact .inl ⟨congrArg (·.1.1) e, congrArg (·.1.2) e⟩
end Locks

end RobustTools.Proof.Lock
