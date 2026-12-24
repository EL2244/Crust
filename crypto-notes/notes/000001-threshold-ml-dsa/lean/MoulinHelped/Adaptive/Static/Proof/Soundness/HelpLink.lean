-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.HelpLink`.
import MoulinHelped.Adaptive.Static.Proof.Soundness.Count
import MoulinHelped.Adaptive.Static.Proof.Soundness.FamCases
import MoulinHelped.Adaptive.Static.Proof.Soundness.HelpFly
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan}

theorem Stop.stage_cases {P : Plan} {t : Task G} (hn : t.receivers = ∅) {γ : List (Got G)} {σ : Stage G}
    (h : P.stage t γ = some (.inl σ)) : σ = .first ∨ σ = .deal ∨ σ = .squares ∨
      ∃ g₁ g₂ g γ', γ = g₁ :: g₂ :: g :: γ' ∧ P.Squared t g.1 ∧
        ((∃ c cur x, reach (P.program (signsOf g.1.sum) (candidateOf t g.1)) P.start (squares P g.1) γ' = some (.inr (c, cur, x)) ∧
            σ = .shows g.1 (γ' = []) c cur) ∨
          ∃ out seen γ'', reach (P.program (signsOf g.1.sum) (candidateOf t g.1)) P.start (squares P g.1) γ' = some (.inl (out, seen, γ'')) ∧
            P.checkStage t out g.1 seen γ'' = some (.inl σ)) := by
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g, γ'⟩⟩⟩
  · simp [Plan.stage] at h; exact .inl h.symm
  · simp [Plan.stage] at h; exact .inr (.inl h.symm)
  · simp [Plan.stage, hn, Plan.engineStage] at h; exact .inr (.inr (.inl h.symm))
  · right; right; right
    simp only [Plan.stage, if_pos hn, Plan.engineStage] at h
    split_ifs at h with hsq
    refine ⟨g₁, g₂, g, γ', rfl, hsq, ?_⟩
    rcases e : reach (P.program (signsOf g.1.sum) (candidateOf t g.1)) P.start (squares P g.1) γ' with _ | (⟨out, seen, γ''⟩ | ⟨c, cur, x⟩)
    · rw [e] at h; cases h
    · rw [e] at h; exact .inr ⟨out, seen, γ'', rfl, h⟩
    · rw [e] at h
      simp only [Option.some.injEq, Sum.inl.injEq] at h
      exact .inl ⟨c, cur, x, rfl, h.symm⟩

theorem Stop.trace_of_reach {P : Plan} {d : Transcript G} {g₁ g₂ g : Got G} {γ' : List (Got G)}
    (hd : d.gots = g₁ :: g₂ :: g :: γ') {out : Outputs Affine} {seen : List OpenedRelation} {γ'' : List (Got G)}
    (h : reach (P.program (signsOf g.1.sum) (candidateOf d.task g.1)) P.start (squares P g.1) γ' = some (.inl (out, seen, γ''))) :
    P.trace d = some (out, seen, γ''.map (·.1)) := by
  have hp : d.past.reverse = g₁.1 :: g₂.1 :: g.1 :: γ'.map (·.1) := by
    have := congrArg (List.map (·.1)) hd
    simpa [Transcript.gots, List.map_map, Function.comp_def] using this
  have hlen : 3 ≤ d.past.length := by
    have := congrArg List.length hp
    simp only [List.length_reverse, List.length_cons, List.length_map] at this
    omega
  have hr3 : d.reply 3 = g.1 := by simp [Transcript.reply, hp]
  have hdrop : d.past.reverse.drop 3 = γ'.map (·.1) := by rw [hp]; rfl
  unfold Plan.trace
  rw [if_pos hlen]
  rw [hr3, hdrop, walk_reach]
  have h' : reach (P.program (signsOf g.1.sum) (candidateOf d.task g.1)) P.start
      ((List.range P.signs).map fun n => (([(cell false n, cell false n)], 0), (g.1.sum n).1) : List OpenedRelation) γ' =
      some (.inl (out, seen, γ'')) := h
  rw [h']
  rfl

theorem Stop.check_stage {P : Plan} {t : Task G} {out : Outputs Affine} {r : Broadcast G} {seen : List OpenedRelation}
    {γ : List (Got G)} {σ : Stage G} (h : P.checkStage t out r seen γ = some (.inl σ)) :
    (∀ l, σ = .c1 l → γ.length = 0) ∧ (∀ l r₀, σ = .c2 l r₀ → l = seen) ∧ (∀ l r₀ τ₂, σ = .c3 l r₀ τ₂ → γ.length = 2) ∧
    (∀ l r₀ τ₂ r₁, σ = .c4 l r₀ τ₂ r₁ → l = seen) ∧ (∀ l r₀ τ₂ r₁ τ₄, σ = .c5 l r₀ τ₂ r₁ τ₄ → γ.length = 4) ∧
    (∀ l r₀ τ₂ r₁ τ₄ r₂, σ = .c6 l r₀ τ₂ r₁ τ₄ r₂ → γ.length = 5) ∧
    (∀ r₃ b c cur, σ ≠ .shows r₃ b c cur) := by
  rcases γ with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, γ⟩⟩⟩⟩⟩⟩
  all_goals simp only [Plan.checkStage] at h
  · cases h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  · rcases e0 : t.coinOf g0 with _ | r0 <;> simp only [e0, Option.elim_some, Option.elim_none] at h
    · cases h
    · cases h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  · rcases e0 : t.coinOf g0 with _ | r0 <;> simp only [e0, Option.elim_some, Option.elim_none] at h
    · cases h
    · cases h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  · rcases e0 : t.coinOf g0 with _ | r0 <;> simp only [e0, Option.elim_some, Option.elim_none] at h
    · cases h
    rcases e2 : t.coinOf g2 with _ | r1 <;> simp only [e2, Option.elim_some, Option.elim_none] at h
    · cases h
    · cases h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  · rcases e0 : t.coinOf g0 with _ | r0 <;> simp only [e0, Option.elim_some, Option.elim_none] at h
    · cases h
    rcases e2 : t.coinOf g2 with _ | r1 <;> simp only [e2, Option.elim_some, Option.elim_none] at h
    · cases h
    · cases h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  · rcases e0 : t.coinOf g0 with _ | r0 <;> simp only [e0, Option.elim_some, Option.elim_none] at h
    · cases h
    rcases e2 : t.coinOf g2 with _ | r1 <;> simp only [e2, Option.elim_some, Option.elim_none] at h
    · cases h
    rcases e4 : t.coinOf g4 with _ | r2 <;> simp only [e4, Option.elim_some, Option.elim_none] at h
    · cases h
    split_ifs at h
    cases h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  · rcases e0 : t.coinOf g0 with _ | r0 <;> simp only [e0, Option.elim_some, Option.elim_none] at h
    · cases h
    rcases e2 : t.coinOf g2 with _ | r1 <;> simp only [e2, Option.elim_some, Option.elim_none] at h
    · cases h
    rcases e4 : t.coinOf g4 with _ | r2 <;> simp only [e4, Option.elim_some, Option.elim_none] at h
    · cases h
    rcases e5 : fit G.point t.dealers.toFinset t.f (fun j => skip (8, 16) (g5.2 j)) with _ | v5 <;>
      simp only [e5, Option.elim_some, Option.elim_none] at h
    all_goals (split_ifs at h <;> (try cases h) <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all))

theorem Stop.reach_within {β : Type} {top : Bool → ℕ} {last : β → Prop} (p : Program Affine β) :
    ∀ (n : Bool → ℕ) (s cl pr : ℕ) (seen : List OpenedRelation) (γ : List (Got G)) (c : List (Relation Affine)) (cur : Bool → ℕ)
      (x : List OpenedRelation), p.Within top last n s cl pr → reach p n seen γ = some (.inr (c, cur, x)) →
      (∀ y ∈ c, Below top y.v ∧ ∀ z ∈ y.pairs, Below top z.1 ∧ Below top z.2) ∧ ∀ b, (assign c cur).2 b ≤ top b := by
  induction p with
  | done b => intro n s cl pr seen γ c cur x _ h; simp [reach] at h
  | fail => intro n s cl pr seen γ c cur x _ h; simp [reach] at h
  | step c' k ih =>
    intro n s cl pr seen γ c cur x hw h
    obtain ⟨-, -, -, -, hcur, hbelow, hk⟩ := hw
    cases γ with
    | nil =>
      simp only [reach, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨hbelow, hcur⟩
    | cons g γ =>
      simp only [reach] at h
      exact ih _ _ _ _ _ _ _ _ _ _ (hk _ (by simp)) h
theorem Stop.stageOk_link (hρ : Fitting ρ) {w : World G} {I : SessionId G} {v : ℕ} (hv : v < 3)
    {a : PrepRun G} (hn : a.transcript.task.receivers = ∅) (hOk : a.transcript.task.Ok) (hk1 : a.transcript.task.slots = 0) {r : Broadcast G} {p : Private G}
    {f : PreCommit G (PrepResult G)} (ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr f))
    (hI : I.1 = a.transcript.task) (hcome : ¬ Stop.Comes ρ w I v a r p) {σ : Stage G}
    (hσ : (ρ a.transcript.task).stage a.transcript.task (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).gots = some (.inl σ)) :
    Stop.StageOk (ρ a.transcript.task) a.transcript.task a.party v σ := by
  have hF := hρ _ hOk hk1
  rcases Stop.stage_cases hn hσ with rfl | rfl | rfl | ⟨g₁, g₂, g, γ', hd, -, ⟨c', cur, x, hre, rfl⟩ | ⟨out, seen, γ'', hre, hch⟩⟩
  · trivial
  · trivial
  · trivial
  · exact Stop.reach_within _ _ _ _ _ _ _ _ _ _ (hF.within g.1.sum g.1) hre
  · have htr : (ρ a.transcript.task).trace (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) = some (out, seen, γ''.map (·.1)) :=
      Stop.trace_of_reach hd hre
    have hheard : Stop.heard ρ { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } = some (seen, γ''.map (·.1)) := by
      simp only [Stop.heard, hk1, if_true, htr, Option.map_some]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Stop.check_stage hch
    have comes : a.party ∈ a.transcript.task.dealers.toFinset → Stop.place v ≤ γ''.length → False := fun hdl hp =>
      hcome ⟨⟨f, ht⟩, by rw [hI, Task.listers_plain hk1]; exact List.mem_toFinset.1 hdl, (seen, γ''.map (·.1)), by rw [hheard]; rfl, by simpa using hp⟩
    cases σ with
    | c1 l => intro hi hv0; subst hv0; exact comes hi (by simp [Stop.place, h1 l rfl])
    | c2 l r0 => rw [h2 l r0 rfl]; exact ⟨Stop.reads_trace_help (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF htr,
        (Stop.trace_len (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF htr).2⟩
    | c3 l r0 t2 => intro hi hv1; subst hv1; exact comes hi (by simp [Stop.place, h3 l r0 t2 rfl])
    | c4 l r0 t2 r1 => rw [h4 l r0 t2 r1 rfl]; exact ⟨Stop.reads_trace_help (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF htr,
        (Stop.trace_len (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hF htr).2⟩
    | c5 l r0 t2 r1 t4 => intro hi hv2; subst hv2; exact comes hi (by simp [Stop.place, h5 l r0 t2 r1 t4 rfl])
    | c6 l r0 t2 r1 t4 r2 =>
      intro hi
      refine comes hi ?_
      rw [h6 l r0 t2 r1 t4 r2 rfl]
      simp only [Stop.place]
      split_ifs
      omega
    | shows r3 b c cur => exact absurd rfl (h7 r3 b c cur)
    | _ => trivial
end MoulinHelped.Adaptive
