import ExactSeeds.SlotBatch.Statement.Met
/-! # A line of digits serves a place of another use -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Common Batch

/-- **The pool is used.** In each set-up with the data of `Setup.Met`, some openings that the simulator can show give a line of digits a place of
another use, with another number of bits. -/
theorem pooled {Γ : Profile} {G : SlotRuns.Engine Γ} (J : Setup Γ G) (A C lever brief) (m : J.Met A C lever brief) :
    ∃ r, ∃ o ∈ (openings J.D.batch r).support, ∃ (x : Batch.Use × ℕ) (z : Batch.Use × ℕ × ℕ),
      digitAt J.D.batch r o.digit z.1 z.2.1 z.2.2 = some x ∧ z.1.bits ≠ x.1.bits := by
  obtain ⟨u, pool⟩ := m.pool
  obtain ⟨x, -, fits, small⟩ := m.session []
  obtain ⟨z, parse, -, get, -⟩ := fits.parse (fun _ => Classical.arbitrary _)
  have ord : x.y ∈ J.order (x.name fun _ => Classical.arbitrary _) := by simp [Setup.order, parse, get]
  have zero := (pool _ _ ord).2
  have : ∃ o ∈ (openings J.D.batch x.y.r).support, ∀ i < 36, o.Gives J.D.batch 0 x.y.r .low i := by
    by_contra no
    have one : (openings J.D.batch x.y.r).toOuterMeasure {o | ¬ ∀ i < 36, o.Gives J.D.batch 0 x.y.r .low i} = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun o ho all => no ⟨o, ho, all⟩
    unfold Setup.short at small
    rw [one] at small
    norm_num at small
  obtain ⟨o, ho, gives⟩ := this
  have fills := (gives 0 (by decide)).1.2.1
  have own (s : Bool) : ∃ l, digitAt J.D.batch x.y.r o.digit (.low, s) 0 0 = some (u, l) := by
    obtain ⟨⟨v, l⟩, e⟩ := Option.ne_none_iff_exists'.1 (fills s 0 (J.D.batch.lay .low).pos)
    by_cases hv : v = u
    · exact ⟨l, hv ▸ e⟩
    · exfalso
      unfold digitAt at e
      split at e
      · obtain ⟨n, hn, jn⟩ := Option.map_eq_some_iff.1 e
        have := ((J.D.batch.seat _).kept _ _ _ _ hn).2.1
        rw [jn] at this
        exact absurd (this.trans_eq (zero v hv)) (Nat.not_lt_zero _)
      · cases e
  by_cases hb : u.bits = 6
  · obtain ⟨l, e⟩ := own true
    exact ⟨_, o, ho, (u, l), ((.low, true), 0, 0), e, by rw [hb]; decide⟩
  · obtain ⟨l, e⟩ := own false
    exact ⟨_, o, ho, (u, l), ((.low, false), 0, 0), e, fun w => hb w.symm⟩
end ExactSeeds.SlotBatch.Joined.Witness
