import Refine.ChainDesk.Proof.EnsuredSlots
import Refine.ChainDesk.Proof.EnsuredGate
import Refine.ChainDesk.Proof.EnsuredLacked
/-! # The gathering of needs, and their bounds -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
set_option linter.unusedSectionVars false

theorem gathers : Gathers := by
  intro P _ me needs all
  have notme : ∀ x ∈ all, (ofLex x.1).1 ≠ me := by
    intro x hx
    obtain ⟨n, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    simpa using (List.mem_filter.1 hp).2
  have key : ∀ l : List ((P ×ₗ Name) × ℕ × ℕ), Rises (l.foldl add []) ∧
      (∀ x ∈ l, ∃ y ∈ look (l.foldl add []) x.1, y.1 ≤ x.2.1 ∧ x.2.2 ≤ y.2) ∧
      ∀ y ∈ l.foldl add [], (∃ x ∈ l, x.1 = y.1 ∧ x.2.1 = y.2.1) ∧ ∃ x ∈ l, x.1 = y.1 ∧ x.2.2 = y.2.2 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp [Rises]
    | append_singleton l z ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize l.foldl add [] = w at ih ⊢
      obtain ⟨r, lo, hi⟩ := ih
      have up : ∀ {Q : (P ×ₗ Name) × ℕ × ℕ → Prop}, (∃ x ∈ l, Q x) → ∃ x ∈ l ++ [z], Q x :=
        fun ⟨x, hx, h⟩ => ⟨x, List.mem_append_left _ hx, h⟩
      unfold add
      refine ⟨r.put .., fun x hx => ?_, fun y hy => ?_⟩
      · dsimp only
        rw [look_put]
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, a, b⟩ := lo x hx
          split_ifs with c
          · rw [← c, Option.mem_def.1 hy]
            exact ⟨_, rfl, le_trans (min_le_left ..) a, le_trans b (le_max_left ..)⟩
          · exact ⟨y, hy, a, b⟩
        · cases List.mem_singleton.1 hx
          rw [if_pos rfl]
          exact ⟨_, rfl, min_le_right .., le_max_right ..⟩
      · rcases mem_put.1 hy with rfl | ⟨hy, -⟩
        · dsimp only
          cases o : look w z.1 with
          | none => exact ⟨⟨z, by simp, rfl, by simp⟩, z, by simp, rfl, by simp⟩
          | some v =>
            have := hi _ (mem_of_look o)
            simp only [Option.getD_some]
            constructor
            · rcases min_choice v.1 z.2.1 with e | e <;> rw [e]
              exacts [up this.1, ⟨z, by simp, rfl, rfl⟩]
            · rcases max_choice v.2 z.2.2 with e | e <;> rw [e]
              exacts [up this.2, ⟨z, by simp, rfl, rfl⟩]
        · exact ⟨up (hi y hy).1, up (hi y hy).2⟩
  exact ⟨(key all).1, fun x hx => ⟨notme x hx, (key all).2.1 x hx⟩, (key all).2.2⟩

theorem placed_at {posts : ℕ → Option Refine.ChainBoard.Spec.Place} {x} (h : x ∈ placed posts) : x.2 ∈ posts x.1 := by
  obtain ⟨j, -, e⟩ := List.mem_filterMap.1 h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ha

theorem within : Within := by
  intro P _ M B g s hM Codes
  refine ⟨fun c ready read hc x hx => ?_, fun c h gh hl hg x hx => ?_,
    fun names st void me c working closed pool hg hp hs hpool x hx => ?_⟩
  · obtain ⟨⟨e, y⟩, hy, hx⟩ := List.mem_filterMap.1 hx
    obtain ⟨a, b, d⟩ := hc _ hy
    dsimp only at hx
    split_ifs at hx <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exacts [a _ b, a _ d]
  · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact hg _ (((gh.voters y (List.mem_filter.1 hy).1).2.2 z hz).2.2.1.trans hl)
  · have post : ∀ round j (p : Refine.ChainBoard.Spec.Post) heads parts, p.size ≤ M →
        ∀ x ∈ postNeeds g s names st void me round j p heads parts, x.most ≤ B := by
      intro round j p heads parts h1 x hx
      have h2 := hp p.step
      unfold postNeeds at hx
      split at hx
      · split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl
        exacts [h1.trans hM, hg _ h1, h2.trans hM, hg _ h2]
      · cases hx
    have bundle : ∀ round j size d, size ≤ M → ∀ x ∈ bundleNeeds s names round j size d, x.most ≤ B := by
      intro round j size d h1 x hx
      unfold bundleNeeds at hx
      split_ifs at hx
      · cases hx
      · cases List.mem_singleton.1 hx; exact h1.trans hM
    unfold sessionNeeds at hx
    split_ifs at hx
    all_goals first | cases hx; done | skip
    all_goals
      simp only [List.mem_append, List.mem_flatMap] at hx
      rcases hx with (((⟨y, hy, z, hz, hx⟩ | ⟨y, hy, hx⟩) | ⟨e, he, hx⟩) | ⟨y, hy, z, hz, hx⟩) | ⟨e, he, hx⟩
      · exact post _ _ _ _ _ (hs y.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.1 hy).1)) _ _
          (placed_at hz)).1 x hx
      · exact post _ _ _ _ _ (hs _ List.mem_cons_self _ _ (placed_at hy)).1 x hx
      · have := hpool e he
        cases e <;> first | exact post _ _ _ _ _ this x hx | cases hx
      · exact bundle _ _ _ _ ((hs _ List.mem_cons_self _ _ (placed_at hy)).2 z (by simpa using hz)) x hx
      · have := hpool e he
        cases e <;> dsimp only at hx <;> first | cases hx; done | skip
        split_ifs at hx
        exacts [bundle _ _ _ _ this x hx, by cases hx]

end Refine.ChainDesk.Spec
