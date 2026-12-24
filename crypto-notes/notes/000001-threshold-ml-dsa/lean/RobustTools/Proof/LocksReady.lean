import RobustTools.Proof.LocksSteps
/-! Under strict tallies and strict locks no party is ready beside an honest preparer that has not passed or has opened. -/
noncomputable section
namespace RobustTools.Proof
namespace Lock
open Finset Function Classical Common Tallying
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f} {Seed : Type} [Fintype Seed] [Nonempty Seed]

/-- What ties the memory of the preparers to the states of tallies and locks. -/
structure Inv (m : G.Memory) (t : G.commits.State × G.Log) (v : (G.locks Seed).State) : Prop where
  seat : ∀ κ j a, frame t.1 κ j = some a ↔ ∃ y, m.sent a.blind j = some (κ, a, y)
  made : ∀ κ j, (t.2.made κ j).map (·.1) = frame t.1 κ j
  sent : ∀ b j z, m.sent b j = some z → z.2.1.blind = b ∧ j ∈ z.2.1.P \ G.corrupt ∧ m.note b j = some (z.2.2 j)
  same : ∀ b l z b' l' z', m.sent b l = some z → m.sent b' l' = some z' → z.1 = z'.1 → z.2 = z'.2
  note : ∀ b j h, m.note b j = some h → j ∉ G.corrupt ∧ ∃ y, v.noted b j = some (y, h)
  full : Full t.1
  passed : ∀ κ j, m.passed κ j → ∃ b y, m.sent b j = some (κ, y) ∧ ¬ m.dead b j ∧ ∀ l ∈ y.1.P \ G.corrupt, frame t.1 κ l ≠ none
  locked : ∀ b j, v.locked b j → ∃ z, m.sent b j = some z ∧ m.passed z.1 j
  ready : ∀ κ j, m.ready κ j → ∃ b y, m.sent b j = some (κ, y) ∧ ∀ l ∈ y.1.P \ G.corrupt, m.passed κ l
  fair : ¬ t.2.foul

variable {m : G.Memory} {t t' : G.commits.State × G.Log} {v : (G.locks Seed).State}

theorem Inv.still (i : Inv m t v) (k : Still t t') : Inv m t' v :=
  ⟨k.frame ▸ i.seat, k.frame ▸ k.made ▸ i.made, i.sent, i.same, i.note, k.full i.full, k.frame ▸ i.passed, i.locked, i.ready,
    k.foul ▸ i.fair⟩

/-- Two commits under one key lie in one batch. -/
theorem Inv.one (i : Inv m t v) {b b' l l' κ y y'} (e : m.sent b l = some (κ, y)) (e' : m.sent b' l' = some (κ, y')) : y = y' ∧ b = b' := by
  obtain rfl : y = y' := i.same _ _ _ _ _ _ e e' rfl
  exact ⟨rfl, (i.sent _ _ _ e).1.symm.trans (i.sent _ _ _ e').1⟩

theorem Inv.whole (i : Inv m t v) : ¬ m.Torn := by
  rintro ⟨κ, j, b, y, r, e, l, hl, bad⟩
  obtain ⟨b', y', e', all⟩ := i.ready κ j r
  obtain ⟨rfl, rfl⟩ := i.one e e'
  refine bad.elim (· (all l hl)) fun d => ?_
  obtain ⟨b', y', e', alive, -⟩ := i.passed κ l (all l hl)
  exact alive ((i.one e e').2 ▸ d)

theorem live_some {κ j y} (h : m.live κ j = some y) : m.sent y.1.blind j = some (κ, y) ∧ ¬ m.dead y.1.blind j := by
  unfold Memory.live at h
  split_ifs at h with c
  exact Option.some.inj h ▸ c.choose_spec

theorem put_eq {A B C : Type} (g : A → B → C) (a b c a' b') :
    update g a (update (g a) b c) a' b' = if a' = a ∧ b' = b then c else g a' b' := by
  by_cases k : a' = a
  · subst k
    by_cases k' : b' = b
    · subst k'; simp
    · simp [k']
  · simp [k]

/-- A commit that keeps the promises. -/
theorem Inv.commit (i : Inv m t v) {κ j a d notes} (en : Enters m j a notes) (ok : ¬ m.Fouls κ j a notes) {T r}
    (hr : r ∈ (tallyHost G (.commit κ j a d) (t, T)).support) (foul : Prop) :
    Inv { m with sent := update m.sent a.blind (update (m.sent a.blind) j (some (κ, a, notes))), foul := foul } r.2.1 v := by
  simp only [Memory.Fouls, not_or, not_exists, not_and] at ok
  have honest : j ∈ a.P \ G.corrupt := mem_sdiff.2 ⟨en.2.2.2.1, (i.note _ _ _ en.1).1⟩
  have new : frame t.1 κ j = none := by
    cases e : frame t.1 κ j with
    | none => rfl
    | some a' => obtain ⟨y, e⟩ := (i.seat _ _ _).1 e; exact ((((ok.2 _ _ _ e).1 rfl).1 rfl)).elim
  obtain ⟨fr, full, made, fl⟩ := tally_commit hr ⟨honest, by simpa [frame] using new, en.2.2.2.2⟩
  have old {b l z} (e : m.sent b l = some z) : ¬ (b = a.blind ∧ l = j) := fun c => by rw [c.1, c.2, en.2.1] at e; cases e
  have grow {κ' l} (h : frame t.1 κ' l ≠ none) : frame r.2.1.1 κ' l ≠ none := by rw [fr]; split_ifs; exacts [nofun, h]
  refine ⟨fun κ' l a' => ?_, fun κ' l => by rw [made, fr, i.made], fun b l z e => ?_, fun b l z b' l' z' e e' k => ?_, i.note, full i.full,
    fun κ' l p => ?_, fun b l p => ?_, fun κ' l p => ?_, fun bad => (fl bad).elim i.fair ?_⟩
  · simp only [fr, put_eq]
    by_cases c : κ' = κ ∧ l = j
    · obtain ⟨rfl, rfl⟩ := c
      rw [if_pos ⟨rfl, rfl⟩]
      refine ⟨fun e => by obtain rfl := Option.some.inj e; exact ⟨notes, if_pos ⟨rfl, rfl⟩⟩, fun ⟨y, e⟩ => ?_⟩
      split_ifs at e
      · cases e; rfl
      · exact (((ok.2 _ _ _ e).1 rfl).1 rfl).elim
    · rw [if_neg c, i.seat]
      refine exists_congr fun y => ⟨fun e => by rw [if_neg (old e), e], fun e => ?_⟩
      split_ifs at e with c'
      · cases e; exact absurd ⟨rfl, c'.2⟩ c
      · exact e
  · simp only [put_eq] at e
    split_ifs at e with c
    · cases e; obtain ⟨rfl, rfl⟩ := c; exact ⟨rfl, honest, en.1⟩
    · exact i.sent _ _ _ e
  · simp only [put_eq] at e e'
    split_ifs at e e'
    · cases e; cases e'; rfl
    · cases e; exact (not_not.1 ((ok.2 _ _ _ e').1 k.symm).2).symm
    · cases e'; exact not_not.1 ((ok.2 _ _ _ e).1 k).2
    · exact i.same _ _ _ _ _ _ e e' k
  · obtain ⟨b, y, e, alive, all⟩ := i.passed κ' l p
    exact ⟨b, y, by simp only [put_eq, if_neg (old e), e], alive, fun l' hl' => grow (all l' hl')⟩
  · obtain ⟨z, e, p⟩ := i.locked b l p
    exact ⟨z, by simp only [put_eq, if_neg (old e), e], p⟩
  · obtain ⟨b, y, e, all⟩ := i.ready κ' l p
    exact ⟨b, y, by simp only [put_eq, if_neg (old e), e], all⟩
  · have back {κ' l y} (e : t.2.made κ' l = some y) : ∃ z, m.sent y.1.blind l = some (κ', y.1, z) :=
      (i.seat _ _ _).1 (by rw [← i.made, e]; rfl)
    rintro (c | c | c | ⟨l, y, e, c⟩ | ⟨-, -, κ', -, l, y, e, c, -, all⟩)
    · exact c honest
    · exact ok.1 c
    · exact c (by simpa using (i.made κ j).trans new)
    · obtain ⟨z, e⟩ := back e
      exact c (congrArg Prod.fst (not_not.1 ((ok.2 _ _ _ e).1 rfl).2))
    · obtain ⟨z, e⟩ := back e
      have same : y.1.P = a.P := not_not.1 ((ok.2 _ _ _ e).2 c)
      obtain ⟨y', e'⟩ := Option.ne_none_iff_exists'.1 (all j (mem_erase.2 ⟨fun k => old e ⟨c, k.symm⟩, same ▸ honest⟩))
      obtain ⟨z', e'⟩ := back e'
      exact old e' ⟨(i.one e' e).2.trans c, rfl⟩

abbrev sides (G : Tallying H f) (Seed : Type) [Fintype Seed] [Nonempty Seed] := beside (tallyHost G) (lockHost (G.locks Seed) True)

theorem step (x : G.Step Seed) (m : G.Memory) (u : Tally G × (G.locks Seed).State × Tb (G.locks Seed)) (i : Inv m u.1.1 u.2.1) :
    ∀ r ∈ (lawWith (sides G Seed) (guarded x m) u).support, Inv r.1.2 r.2.1.1 r.2.2.1 := by
  intro r hr
  have stay {y} (hr : r ∈ (lawWith (sides G Seed) (pure (y, m)) u).support) : Inv r.1.2 r.2.1.1 r.2.2.1 := by
    rw [mem_lawWith_pure.1 hr]; exact i
  unfold guarded at hr
  split_ifs at hr with br
  · exact stay hr
  cases x <;> simp only [ending] at hr
  case hash =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    exact (mem_left hy).2 ▸ i.still (tally_hash (mem_left hy).1)
  case hash' =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    exact (mem_right hy).2 ▸ lock_hash (mem_right hy).1 ▸ i
  case note b j =>
    obtain ⟨⟨a, u'⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨hy, e⟩ := mem_right hy
    rcases lock_note hy with ⟨rfl, e'⟩ | ⟨honest, new, y, h, rfl, e'⟩
    · exact e ▸ e' ▸ i
    have old {b' l z} (k : m.note b' l = some z) : ¬ (b' = b ∧ l = j) := fun c => by
      obtain ⟨-, y, k⟩ := i.note _ _ _ k
      rw [c.1, c.2, new] at k; cases k
    dsimp only at e e' ⊢
    rw [e, e']
    refine { i with sent := fun b' l z k => ?_, note := fun b' l z k => ?_ }
    · simpa only [put_eq, if_neg (old (i.sent _ _ _ k).2.2)] using i.sent _ _ _ k
    · simp only [put_eq] at k ⊢
      split_ifs at k ⊢ with c
      · cases k; exact ⟨c.2 ▸ honest, y, rfl⟩
      · exact i.note _ _ _ k
  case commit =>
    split_ifs at hr with en
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact (mem_left hy).2 ▸ i.commit en (fun c => br ⟨en, c⟩) (mem_left hy).1 _
    · exact stay hr
  case root =>
    split_ifs at hr
    · exact stay hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact (mem_left hy).2 ▸ i.still (tally_root (mem_left hy).1)
  case give =>
    split_ifs at hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact (mem_left hy).2 ▸ i.still (tally_give (mem_left hy).1)
    · exact stay hr
  case «open» b j =>
    split_ifs at hr with c
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      have i' : Inv m y.2.1.1 y.2.2.1 := (mem_left hy).2 ▸ i.still (tally_free (mem_left hy).1)
      refine { i' with passed := fun κ l p => ?_ }
      obtain ⟨b', z, e, alive, all⟩ := i'.passed κ l p
      refine ⟨b', z, e, fun d => d.elim alive ?_, all⟩
      rintro ⟨rfl, rfl⟩
      exact c.2 _ e p
    · exact stay hr
  case list κ j E =>
    split at hr
    · rename_i y lv
      obtain ⟨e, alive⟩ := live_some lv
      obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨still, full⟩ := tally_list (mem_left ha).1
      have i' : Inv m a.2.1.1 a.2.2.1 := (mem_left ha).2 ▸ i.still still
      split_ifs at hr with ok
      · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
        obtain ⟨noted, locked⟩ := lock_lock (mem_right hz).1
        obtain ⟨x, hx, all⟩ := full ok
        have fr : x.frame = y.1 := Option.some.inj ((congrArg (Option.map _) hx).symm.trans ((i.seat κ j y.1).2 ⟨_, e⟩))
        dsimp only at noted locked ⊢
        rw [(mem_right hz).2]
        refine { i' with note := noted ▸ i'.note, passed := fun κ' l p => p.elim (i'.passed κ' l) ?_, locked := fun b l p => ?_
                         ready := fun κ' l p => ?_ }
        · rintro ⟨rfl, rfl⟩
          exact ⟨_, y, e, alive, fun l' hl' => still.frame ▸ i.full _ _ _ hx all l' (fr ▸ hl')⟩
        · rcases locked b l p with p | ⟨rfl, rfl⟩
          · obtain ⟨w, k, p⟩ := i'.locked b l p
            exact ⟨w, k, .inl p⟩
          · exact ⟨_, e, .inr ⟨rfl, rfl⟩⟩
        · obtain ⟨b, w, k, all⟩ := i'.ready κ' l p
          exact ⟨b, w, k, fun l' hl' => .inl (all l' hl')⟩
      · rw [mem_lawWith_pure.1 hr]; exact i'
    · exact stay hr
  case ready κ j pre =>
    split at hr
    · rename_i y lv
      obtain ⟨e, -⟩ := live_some lv
      split_ifs at hr with p
      · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
        obtain ⟨same, strict⟩ := lock_test (mem_right hz).1
        dsimp only at same strict ⊢
        rw [(mem_right hz).2, same]
        split_ifs with ok
        · refine { i with ready := fun κ' l q => q.elim (i.ready κ' l) ?_ }
          rintro ⟨rfl, rfl⟩
          refine ⟨_, y, e, fun l' hl' => ?_⟩
          obtain ⟨b, y', e', -, all⟩ := i.passed _ _ p
          obtain ⟨rfl, -⟩ := i.one e e'
          obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (all l' hl')
          obtain ⟨w, k⟩ := (i.seat _ _ _).1 ha
          obtain ⟨rfl, -⟩ := i.one e k
          obtain ⟨-, s, hs⟩ := i.note _ _ _ (i.sent _ _ _ k).2.2
          obtain ⟨w', k', q⟩ := i.locked _ _ (strict ok l' (mem_sdiff.1 hl').1 s hs)
          obtain rfl := Option.some.inj (k.symm.trans k')
          exact q
        · exact i
      · exact stay hr
    · exact stay hr

/-- The first memory. -/
abbrev blank (G : Tallying H f) : G.Memory :=
  ⟨fun _ _ => none, fun _ _ => none, fun _ _ => False, fun _ _ => False, fun _ _ => False, False⟩

theorem first : Inv (blank G) (.start _, .start) (.start (G.locks Seed)) :=
  ⟨fun _ _ _ => ⟨nofun, nofun⟩, fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, id⟩
end Lock
open Common Classical Lock Tallying

theorem ready_of (tallies : Tallies) : Ready := fun H _ f G Seed _ _ ok A n hashes tests ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ => by
  let B : Both G Seed Prop := (·.2.Torn) <$> A.serve guarded (blank G)
  have one : G.played (latched ((fun r => r.2.Torn ∧ ¬ r.2.foul) <$> A.serve ending (blank G))) True ≤ mean (G.played (latched B)) ind := by
    rw [← mean_ind_true]
    simp only [played, mean_bind, mean_map, Env.mean_law]
    refine mean_mono _ fun w _ => mean_mono _ fun T _ => ?_
    rw [mean_lawWith_serve _ _ _ _ _ fun r => ind r.1.1, mean_lawWith_serve _ _ _ _ _ fun r => ind r.1.1,
      mean_latched _ _ _ fun r => ind r.1, mean_latched _ _ _ fun r => ind r.1, mean_lawWith_map, mean_lawWith_map]
    exact guarded_le A Memory.Torn _ _
  have bound : n.Bound (latched B) := by
    refine ⟨latched_calls (.map (guarded_calls ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k₁ _)), latched_calls (.map (guarded_calls ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k₂ _)),
      latched_calls (.map (guarded_calls ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k₃ _)), latched_calls (.map (guarded_calls ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k₄ _)),
      latched_calls (.map (guarded_calls ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k₅ _))⟩ <;> intros <;> first | rfl | (rename_i z; cases z <;> rfl)
  refine one.trans ((tallies H f G ok _ _ n bound ind ind_le_one).trans ?_)
  rw [add_comm (G.commits.bound n)]
  refine add_le_add_left ?_ _
  rw [simulated, Env.mean_law]
  refine (mean_pure _ _).le.trans ((mean_lawWith_serve _ _ _ _ _
    fun r : (Prop × G.commits.State × G.Log) × _ => if r.1.2.2.foul then 1 else ind r.1.1).le.trans ?_)
  refine (mean_latched (tallyHost G) B _ fun r => if r.2.1.2.foul then 1 else ind r.1).le.trans ?_
  refine (locks_beside (tallyHost G) B (m := hashes) (n := tests) (.map (guarded_calls ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k₆ _))
    (.map (guarded_calls ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k₇ _)) _ (ψ := fun r => if r.2.1.2.foul then 1 else ind r.1)
    fun r => by split_ifs; exacts [le_rfl, ind_le_one _]).trans ?_
  any_goals (intros; rfl)
  refine (add_le_add (b := 0) ?_ le_rfl).trans (zero_add _).le
  rw [mean_lawWith_map]
  refine mean_le _ fun r hr => ?_
  have i := lawWith_serve_inv (g := sides G Seed) (Inv := fun m u => Inv m u.1.1 u.2.1) step A first r hr
  rw [if_neg i.fair, ind_neg i.whole]

end RobustTools.Proof
