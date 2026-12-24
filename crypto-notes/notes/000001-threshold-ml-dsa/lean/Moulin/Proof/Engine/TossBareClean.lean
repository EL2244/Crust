import Moulin.Proof.Engine.TossBareCongr
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {w w' : World G} {x : Move F}

theorem World.four_some {μ : Mode F} {d : Digest G} {g : Coin} (h : w.fours.lookup d.near = some g) : w.four μ d = pure (g, w) := by
  simp only [World.four, h]
theorem map_bare_pure {β : Type} (b : β) : (fun r : β × World G => (r.1, r.2.bare)) <$> (pure (b, w) : Mid F _) =
    pure (b, w.bare) := rfl
theorem clean_congr (hb : w.bare = w'.bare) (h : Alike w w' x) : clean ρ s x w = clean ρ s x w' := by
  have hr := World.runs_eq hb
  unfold clean
  cases x with
  | base y =>
    simp only [answer]
    split
    · simp only [Functor.map_map]; exact congrArg (· <$> _) (funext fun r => by simp [hb])
    · simp only [map_bare_pure, hb]
  | look => simp only [answer, map_bare_pure, hr, hb]
  | audit c =>
    simp only [answer, hr]
    cases (w'.runs[c]?.filter fun a => a.kept.isNone) with
    | none => simp only [Option.elim, map_bare_pure, hb]
    | some a =>
      simp only [Option.elim, map_bare_pure]
      rw [World.bare_runs hb]
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [answer_start ρ s _ hs, answer_start ρ s _ ((World.starts_congr hb).1 hs), hr, map_bind, map_bind]
      congr 1; funext y
      rcases y with x | z
      · simp only [settle_eq, Functor.map_map]
        congr 1; funext y'
        have := World.after_congr (World.push_congr hb (.fresh j t x)) (real (F := F) ρ s) w'.runs.length (.fresh j t x) y'
        exact Prod.ext this.1 this.2
      · simp only [map_bare_pure, hb]
    · rw [answer_start_not ρ s _ hs, answer_start_not ρ s _ (mt (World.starts_congr hb).2 hs), map_bare_pure,
        map_bare_pure, hb]
  | reply c r held off =>
    rcases hc : w.runs[c]? with _ | a
    · rw [answer_reply_idle ρ s _ r held off (by simp [hc]), answer_reply_idle ρ s _ r held off (by simp [← hr, hc]),
        map_bare_pure, map_bare_pure, hb]
    rcases hw : a.wait with _ | ⟨e, k⟩
    · rw [answer_reply_idle ρ s _ r held off (by simp [hc, hw]),
        answer_reply_idle ρ s _ r held off (by simp [← hr, hc, hw]), map_bare_pure, map_bare_pure, hb]
    have hc' : w'.runs[c]? = some a := hr ▸ hc
    rw [answer_reply ρ s _ r held off hc hw, answer_reply ρ s _ r held off hc' hw]
    by_cases hA : w.Admits c a e r
    · rw [if_pos hA, if_pos ((World.admits_congr hb).1 hA)]
      obtain ⟨h4, hk⟩ := h a hc e k hw hA
      obtain ⟨g, hf, hf'⟩ : ∃ g, w.fourFor (real ρ s) e a.dg = pure (g, w) ∧
          w'.fourFor (real ρ s) e a.dg = pure (g, w') := by
        unfold World.fourFor
        by_cases he : e = some .four
        · obtain ⟨g, hg, hg'⟩ := h4 he
          exact ⟨g, by rw [if_pos he, World.four_some hg], by rw [if_pos he, World.four_some hg']⟩
        · exact ⟨0, by rw [if_neg he], by rw [if_neg he]⟩
      rw [hf, hf', pure_bind, pure_bind, settle_eq, settle_eq, World.heard_congr hb]
      have hg : w'.got (real (F := F) ρ s) a e r held off g =
          { w.got (real (F := F) ρ s) a e r held off g with coin := w'.coin (e.getD .final) a.dg } := by
        simp only [World.got, World.heard_congr hb]
      have hk' : k (w'.got (real (F := F) ρ s) a e r held off g) = k (w.got (real (F := F) ρ s) a e r held off g) := by
        rw [hg]
        rcases hk with hk | hk
        · exact hk _ _
        · rw [← hk]; rfl
      rw [hk', Functor.map_map, Functor.map_map]
      congr 1; funext y'
      have := World.after_congr hb (real (F := F) ρ s) c (w'.heard (real (F := F) ρ s) a e r off) y'
      exact Prod.ext this.1 this.2
    · rw [if_neg hA, if_neg (mt (World.admits_congr hb).2 hA), map_bare_pure, map_bare_pure, World.drop_congr hb]
  | coin e d =>
    have hS := fun (hS : w.Shows e d) => h hS
    simp only [World.Shows] at hS
    simp only [answer]
    by_cases hS' : (e.pieces d.1 \ G.C).Nonempty ∧ (∀ j ∈ e.pieces d.1 \ G.C, (w.tag e d j).isSome) ∧
        (e = .four → w.NearTagged .one d.rid)
    · have hS'' : (e.pieces d.1 \ G.C).Nonempty ∧ (∀ j ∈ e.pieces d.1 \ G.C, (w'.tag e d j).isSome) ∧
          (e = .four → w'.NearTagged .one d.rid) := by
        have := (World.shows_bare (w := w) (e := e) (d := d)).2 (by simpa only [World.Shows] using hS')
        rw [hb, World.shows_bare] at this
        simpa only [World.Shows] using this
      rw [if_pos hS', if_pos hS'']
      obtain ⟨hc, h4⟩ := hS hS'
      by_cases he : e = .four
      · subst he
        obtain ⟨g, hg, hg'⟩ := h4 rfl
        rw [if_pos rfl, if_pos rfl, World.four_some hg, World.four_some hg', hc]
        simp only [map_pure, hb]
      · rw [if_neg he, if_neg he, hc, map_bare_pure, map_bare_pure, hb]
    · have hS'' : ¬ ((e.pieces d.1 \ G.C).Nonempty ∧ (∀ j ∈ e.pieces d.1 \ G.C, (w'.tag e d j).isSome) ∧
          (e = .four → w'.NearTagged .one d.rid)) := fun h' => hS' (by
        have := (World.shows_bare (w := w') (e := e) (d := d)).2 (by simpa only [World.Shows] using h')
        rw [← hb, World.shows_bare] at this
        simpa only [World.Shows] using this)
      rw [if_neg hS', if_neg hS'', map_bare_pure, map_bare_pure, hb]
  | pass c v =>
    simp only [answer, hr]
    cases hc : w'.runs[c]? with
    | none => simp only [map_bare_pure, hb]
    | some a =>
      have hp : w.passed = w'.passed := (World.bare_eq_iff.1 hb).2.2
      simp only [hp, World.tagged_congr hb]
      split
      · simp only [real, World.entry_congr (ρ := ρ) (s := s) hb a, Functor.map_map]
        congr 1; funext y'
        split
        · exact Prod.ext rfl (by simp [World.bare, (World.bare_eq_iff.1 hb).2.1])
        · exact Prod.ext rfl hb
      · simp only [map_bare_pure, hb]
end Moulin.Engine
