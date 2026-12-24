import Seed.Proof.SessionInvMono
/-! # The invariant at the steps from the join to the count of dealers -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable {π ρ : Pr} {i j : F} {x : Inbox p w.τ} {m : Member p w.τ} {y : Post p w.τ}

theorem rank_eq {τ : Types} {m : Member p τ} {s : Step} (h : m.last = some s) : m.rank = s.rank := by
  simp [Member.rank, h]
theorem at_self (h2 : 2 ≤ (σ.mem π).rank) : At σ π (σ.run π) (w.point π) := ⟨rfl, rfl, h2⟩
/-- A process that runs is not exposed. -/
theorem not_C (hi : Inv z σ) (h2 : 2 ≤ (σ.mem π).rank) (hn : p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt) :
    w.point π ∉ σ.C (σ.run π) := fun a =>
  hn (hi.book.owner π (hi.book.tail (((at_self h2).mem_exposedIn hi _).1 a)))

theorem good_join (hi : Inv z σ) (hle : σ.Le σ') (hl : (σ.mem π).last = none)
    (ho : join w.plan (w.env z π) (σ.mem π) = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  cases ho
  have r1 : (σ'.mem π).rank = 1 := by rw [hm]; rfl
  have r0 : (σ.mem π).rank = 0 := by simp [Member.rank, hl]
  refine ⟨good_extend hi hle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl⟩
  · have := (hi.good π).zero
    unfold GZero at this ⊢
    rw [r0] at this
    rw [r1, hm]
    simpa using this
  all_goals omega

theorem good_deal (hw : w.Ok N B ε η) (hi : Inv z σ) (hle : σ.Le σ') (hl : (σ.mem π).last = some .join)
    (hx : ∀ j b, x j = some b → Counts z σ π j b.1)
    (ho : deal w.plan (w.env z π) (σ.mem π) x = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  unfold deal at ho
  dsimp only at ho
  obtain ⟨⟨c1, c2⟩, ho⟩ := Option.ite_none_right_eq_some.1 ho
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj ho)
  rw [h1.trans hm.symm] at c1 h2
  replace hm := hm.trans h1.symm
  replace c2 : (σ'.mem π).joins (w.point π) = some (w.keys π) := by rw [hm]; exact c2
  have r1 : (σ'.mem π).rank = 2 := by rw [hm]; rfl
  have r0 : (σ.mem π).rank = 1 := rank_eq hl
  refine ⟨good_extend hi hle ?_ (fun _ _ => ⟨c2, ⟨mem_dom.2 ⟨hw.point π, ?_⟩, c1⟩, fun j a e => ?_⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · have := (hi.good π).zero
    unfold GZero at this ⊢
    rw [r0] at this
    rw [r1, hm]
    simpa using this.2
  · exact Option.isSome_iff_exists.2 ⟨_, c2⟩
  · rw [hm] at e
    dsimp only at e
    split at e
    · rename_i ek vk c hj
      obtain ⟨e1, e⟩ := Option.ite_none_right_eq_some.1 e
      have hc := hx j _ hj
      rw [Counts, if_pos hl] at hc
      refine ⟨e1, hc.2.imp (fun a => hle.corrupt a) fun ⟨ρ, a1, a2, a3⟩ => ⟨ρ, a1, a2, ?_⟩⟩
      exact (Option.some.inj e).symm.trans (hi.log _ _ _ a3).2
    · cases e
  any_goals omega
  subst h2
  exact ⟨r1.ge, rfl, dealing_eq π _⟩

theorem receive_cases {τ : Types} {q : Plan p τ} {e : Env p τ} {m : Member p τ} {x : Inbox p τ} {d o v}
    (h : receive q e m x i = some ((d, o), v)) : (∃ a, x i = some (.deal d, a)) ∧ i ∈ members e m ∧
      ((i = e.me ∧ o = some (sharing q e m e.me).1 ∧ v = some true) ∨ i ≠ e.me ∧ ((∃ y, q.part (some y) = d.1 e.me ∧
        o = checked q e m i e.me d (q.kem.decaps (q.kem.keygen e.seed).2 y.1) y.2 ∧ v = some o.isSome) ∨
        o = none ∧ v = none)) := by
  unfold receive at h
  split at h
  · rename_i d' part c hx
    split_ifs at h with h1 h2
    · cases h
      exact ⟨⟨_, hx⟩, h1, .inl ⟨h2, rfl, rfl⟩⟩
    · split at h
      · rename_i y hy
        cases h
        exact ⟨⟨_, hx⟩, h1, .inr ⟨h2, .inl ⟨y, by simpa using (Option.filter_eq_some_iff.1 hy).2, rfl, rfl⟩⟩⟩
      · cases h
        exact ⟨⟨_, hx⟩, h1, .inr ⟨h2, .inr ⟨rfl, rfl⟩⟩⟩
  · cases h

theorem good_state (hi : Inv z σ) (hle : σ.Le σ') (hl : (σ.mem π).last = some .deal)
    (hn : p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt) (hx : ∀ j b, x j = some b → Counts z σ π j b.1)
    (ho : state w.plan (w.env z π) (σ.mem π) x = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  cases ho
  have r1 : (σ'.mem π).rank = 3 := by rw [hm]; rfl
  have r0 : (σ.mem π).rank = 2 := rank_eq hl
  have er := hle.run r0.ge
  have acc : ∀ i d (a : Part p w.τ), w.plan.part (some a) = d.1 (w.point π) →
      checked w.plan (w.env z π) (σ.mem π) i (w.point π) d (w.decaps (.inl π) a.1) a.2 =
        accepted z (σ.run π) i (w.point π) d := fun i d a e => by
    rw [accepted, ← e, ← keyAt_keys (r := σ.run π) ((hi.good π).joins r0.ge).1]
    rfl
  refine ⟨good_extend hi hle ?_ ?_ (fun _ _ i d o e => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_, r1.ge, by rw [er]; rfl,
    fun i b id e => ?_⟩
  · have := (hi.good π).zero
    unfold GZero at this ⊢
    rw [r0] at this
    rw [r1, hm]
    simpa using this.2.2
  · omega
  · rw [hm] at e
    obtain ⟨⟨_, v⟩, e, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨⟨a, e1⟩, e2, e3⟩ := receive_cases e
    have hd : i ∈ σ.C (σ.run π) ∨ d = hdealing z (σ.run π) i :=
      (counts_cases hi r0.ge (hx i _ e1)).2.imp_right fun ⟨ρ, a1, a2⟩ => by
        obtain ⟨-, b1, b2⟩ := hi.log _ _ _ a2
        rw [context, hl] at b1
        rw [b2, ← a1, ← Ctx.run.inj b1]
        rfl
    rw [er]
    refine ⟨e2, hd.imp_left fun a => hle.C _ a, fun h => ?_, fun h y hy => ?_⟩
    · subst h
      refine ⟨hd.resolve_left (not_C hi r0.ge hn), ?_⟩
      rcases e3 with e3 | e3
      · rw [e3.2.1, sharing_eq]
        rfl
      · exact absurd rfl e3.1
    · rcases e3 with e3 | ⟨-, ⟨a, b1, b2, -⟩ | ⟨b1, -⟩⟩
      · exact absurd e3.1 h
      · exact (acc i d a b1).symm.trans (b2.symm.trans hy)
      · rw [b1] at hy
        cases hy
  any_goals omega
  obtain ⟨⟨⟨d, o⟩, v⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨b', e3, e4⟩ := Option.map_eq_some_iff.1 e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  refine ⟨d, o, by rw [hm]; exact Option.map_eq_some_iff.2 ⟨_, e1, rfl⟩, by rw [er]; rfl, ?_⟩
  dsimp only at e3
  subst e3
  rw [er]
  rcases (receive_cases e1).2.2 with ⟨-, b1, b2⟩ | ⟨b0, ⟨a, b1, b2, b3⟩ | ⟨-, b2⟩⟩
  · cases b2
    exact ⟨fun _ => by rw [b1]; rfl, nofun⟩
  · cases b3
    refine ⟨id, fun h => ⟨b0, by rw [← show _ = d.1 (w.point π) from b1]; rfl, ?_⟩⟩
    exact (acc i d a b1).symm.trans (b2.symm.trans (Option.isSome_eq_false_iff.1 h |> Option.isNone_iff_eq_none.1))
  · cases b2

/-- A statement that counts under the run's context was made by an exposed member or on the maker's own check. -/
theorem said_cases (hi : Inv z σ) (hl : (σ.mem π).last = some .state)
    (hx : ∀ j b, x j = some b → Counts z σ π j b.1) {m : Member p w.τ} {d b}
    (h : j ∈ said w.plan (w.env z π) m x i d b) : j ∈ w.membersOf (σ.run π) ∧ (j ∈ σ.C (σ.run π) ∨
      ∃ ρ o, At σ ρ (σ.run π) j ∧ (σ.mem ρ).held i = some (d, o) ∧ (b = true → o.isSome) ∧
        (b = false → accepted z (σ.run π) i j d = none)) := by
  obtain ⟨-, t, a, c, e1, e2⟩ := mem_filter.1 h
  have r0 : (σ.mem π).rank = 3 := rank_eq hl
  refine (counts_cases hi (by omega) (hx j _ e1)).imp_right fun h => h.imp_right fun ⟨ρ, a1, a2⟩ => ?_
  obtain ⟨b0, b1, b2⟩ := hi.log _ _ _ a2
  rw [context, hl] at b1
  have er : σ.run ρ = σ.run π := (Ctx.run.inj b1).symm
  obtain ⟨d', o, c1, c2, c3, c4⟩ := b2 i _ _ e2
  obtain rfl : d = d' := (Prod.ext_iff.1 (Prod.ext_iff.1 c2).2).2
  exact ⟨ρ, o, ⟨er, a1, by omega⟩, c1, c3, fun hb => by rw [← er, ← a1]; exact (c4 hb).2.2⟩

theorem good_settle (hi : Inv z σ) (hle : σ.Le σ') (h3 : 3 ≤ (σ.mem π).rank) (h5 : (σ.mem π).rank < 5) {t}
    (ht : ∀ i d o, (σ.mem π).held i = some (d, o) → Goods (σ.run π) σ i d (t i).1)
    (ho : settle w.plan (w.env z π) { σ.mem π with tally := t } = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  have er := hle.run (π := π) (by omega)
  have z0 := (hi.good π).zero
  obtain ⟨-, -, -, z4, z5, z6, z7⟩ := z0
  have hc : (σ'.mem π).counted = (fun i => (((σ.mem π).held i).map (·.1)).filter
      fun _ => p.T (w.attempt π) ≤ (t i).1 ∧ (t i).2 = ∅) →
      ¬ #(dealers (w.env z π) (σ'.mem π)) < p.T (w.attempt π) → GCounted z σ' π := fun e hd => by
    refine ⟨fun i d a => ?_, not_lt.1 hd⟩
    rw [e] at a
    obtain ⟨a1, a2⟩ := Option.filter_eq_some_iff.1 a
    obtain ⟨⟨_, o⟩, a3, rfl⟩ := Option.map_eq_some_iff.1 a1
    obtain ⟨J, b1, b2, b3⟩ := (ht i _ o a3).mono hi hle
    rw [(hle.mem π).held h3, er]
    exact ⟨⟨o, a3⟩, J, b1, (of_decide_eq_true a2).1.trans b2, b3⟩
  unfold settle plain at ho
  dsimp only at ho
  split_ifs at ho with c1 c2
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj ho)
    replace hm := hm.trans h1.symm
    have r1 : (σ'.mem π).rank = 6 := by rw [hm]; rfl
    refine ⟨good_extend hi hle ?_ ?_ ?_ ?_ (fun _ _ => hc (by rw [hm]; rfl) (by rw [hm]; exact c1))
      (fun _ _ => ⟨fun j a e => ?_, fun a => absurd (by rw [hm]; exact c2) a⟩) ?_ ?_ ?_ ?_, ?_⟩
    · unfold GZero
      rw [r1, hm]
      simp only [z5, z6, z7]
      omega
    any_goals omega
    · rw [hm] at e
      rw [show _ = (σ.mem π).files j from rfl, z4 (by omega)] at e
      cases e
    · subst h2
      exact ⟨r1.ge, by rw [hm]; rfl⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj ho)
    replace hm := hm.trans h1.symm
    have r1 : (σ'.mem π).rank = 5 := by rw [hm]; rfl
    refine ⟨good_extend hi hle ?_ ?_ ?_ ?_ (fun _ _ => hc (by rw [hm]; rfl) (by rw [hm]; exact c1)) ?_ ?_ ?_ ?_ ?_, ?_⟩
    · unfold GZero
      rw [r1, hm]
      simp only [z5, z6, z7]
      exact ⟨by omega, by omega, by omega, fun _ => z4 (by omega), by omega, by omega, by omega⟩
    any_goals omega
    subst h2
    exact ⟨r1.ge, by rw [hm]; rfl, by rw [hm]; rfl⟩

theorem good_answer (hw : w.Ok N B ε η) (hi : Inv z σ) (hle : σ.Le σ') (hl : (σ.mem π).last = some .state)
    (hx : ∀ j b, x j = some b → Counts z σ π j b.1)
    (ho : answer w.plan (w.env z π) (σ.mem π) x = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  have r0 : (σ.mem π).rank = 3 := rank_eq hl
  have er := hle.run (π := π) (by omega)
  have ht : ∀ i d o, (σ.mem π).held i = some (d, o) →
      Goods (σ.run π) σ i d #(said w.plan (w.env z π) (σ.mem π) x i d true) := fun i d o _ =>
    ⟨_, fun j hj => (said_cases hi hl hx hj).1, le_rfl, fun j hj => (said_cases hi hl hx hj).2.imp_right
      fun ⟨ρ, o, a1, a2, a3, _⟩ => by
        obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (a3 rfl)
        exact ⟨ρ, y, a1, a2⟩⟩
  unfold answer at ho
  dsimp only at ho
  split_ifs at ho with c1
  · exact good_settle hi hle r0.ge (by omega) (fun i d o e => by simp only [e]; exact ht i d o e) ho hm
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj ho)
  replace hm := hm.trans h1.symm
  have r1 : (σ'.mem π).rank = 4 := by rw [hm]; rfl
  refine ⟨good_extend hi hle ?_ ?_ ?_ (fun _ i d o e => ?_) ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · have := (hi.good π).zero
    unfold GZero at this ⊢
    rw [r0] at this
    rw [r1, hm]
    simpa using this.2.2
  any_goals omega
  · rw [(hle.mem π).held r0.ge] at e
    rw [er, hm]
    simp only [e]
    exact (ht i d o e).mono hi hle
  subst h2
  refine ⟨r1.ge, by rw [er]; rfl, fun j c o e => ?_⟩
  obtain ⟨⟨c2, -⟩, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨a, -, e⟩ := Option.map_eq_some_iff.1 e
  rw [er]
  refine ⟨(Prod.mk.inj e).1.symm, hle.C _ ?_⟩
  split at c2
  · rename_i d hd
    obtain ⟨c3, c4⟩ := mem_erase.1 c2
    obtain ⟨b1, b2⟩ := said_cases hi hl hx c4
    refine b2.resolve_right fun ⟨ρ, o, b0, _, _, b3⟩ => ?_
    have := b3 rfl
    rw [(((hi.good π).held _ d.1 d.2 hd).2.2.1 rfl).1] at this
    cases this.symm.trans (accepted_honest hw ((hi.good π).joins (by omega)).2.1 (mem_erase.2 ⟨c3, b1⟩)
      (b0.joins hi).2.1 b0.2.1 (b0.joins hi).1)
  · cases c2

theorem good_file (hi : Inv z σ) (hle : σ.Le σ') (hl : (σ.mem π).last = some .answer)
    (ho : file w.plan (w.env z π) (σ.mem π) x = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  have r0 : (σ.mem π).rank = 4 := rank_eq hl
  unfold file at ho
  refine good_settle hi hle (by omega) (by omega) ?_ ho hm
  exact fun i d o e => (hi.good π).tally r0 i d o e
end Seed.Session.Frame
