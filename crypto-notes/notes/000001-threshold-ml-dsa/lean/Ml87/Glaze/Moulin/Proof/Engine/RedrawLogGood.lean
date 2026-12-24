import Ml87.Glaze.Moulin.Proof.Engine.RedrawLogRun
import Ml87.Glaze.Moulin.Proof.Engine.RedrawObey
-- A copy of `Moulin.Proof.Engine.RedrawLogGood`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u : Secrets}
  {w w' : World G} {x : Move F}

theorem mem_of_head {P : Finset (Party G)} {h : Party G} (hh : (honest P).head? = some h) : h ∈ P \ G.C := by
  have := List.mem_of_mem_head? hh
  simpa [honest] using this

theorem obeys_steps (hρ : ρ.Ok) {b : Bool} {j : Party G} {t : Task G} (hs : w.Starts ρ j t) (x : FirstDraws G) :
    Obeys (Sends t j) (Holds (scene ρ s t) j (looseOf i u w.runs.length (Run.fresh j t x))
      (freshOf i u w.runs.length (Run.fresh j t x))) [] ((mode (F := F) ρ s π i u b).steps ρ s w.runs.length j t x).run := by
  obtain ⟨ht, hj, -, -⟩ := hs
  replace ht := hρ t ht
  unfold Mode.steps
  split
  · rename_i hh
    have hold : j ∈ t.old := (mem_sdiff.1 (mem_of_head hh)).1
    have hl : (Run.fresh j t x).Leads := hh
    by_cases hc : w.runs.length = i
    · have e1 : looseOf i u w.runs.length (Run.fresh j t x) = u.2 := if_pos ⟨hc, hl⟩
      have e2 : freshOf i u w.runs.length (Run.fresh j t x) = some u.1 := if_pos ⟨hc, hl⟩
      rw [e1, e2]
      have : (mode (F := F) ρ s π i u b).code w.runs.length = veil u := by simp [hybrid, Option.filter, hc]
      rw [this]; exact obeys_veil ht hold x
    · have e1 : looseOf i u w.runs.length (Run.fresh j t x) = x.loose := if_neg fun h => hc h.1
      have e2 : freshOf i u w.runs.length (Run.fresh j t x) = none := if_neg fun h => hc h.1
      rw [e1, e2]
      have : (mode (F := F) ρ s π i u b).code w.runs.length = fun D => D.party := by simp [hybrid, Option.filter, hc]
      rw [this]; exact obeys_member ht hold x
  · rename_i hh
    have hl : ¬ (Run.fresh j t x).Leads := hh
    have e1 : looseOf i u w.runs.length (Run.fresh j t x) = x.loose := if_neg fun h => hl h.2
    have e2 : freshOf i u w.runs.length (Run.fresh j t x) = none := if_neg fun h => hl h.2
    rw [e1, e2]
    split
    · rename_i hold; exact obeys_member ht hold x
    · rename_i hold
      have hnew : j ∈ t.new := by
        rcases mem_union.1 (mem_sdiff.1 hj).1 with h | h
        · exact absurd h hold
        · exact h
      exact obeys_newcomer (mem_sdiff.2 ⟨hnew, hold⟩) x.loose
theorem logged_start (hρ : ρ.Ok) {b : Bool} {j : Party G} {t : Task G} {x : FirstDraws G} {y : Halt G (Option (Kept G))} {w₂ : World G}
    (hs : w.Starts ρ j t) (hy : Next ((mode (F := F) ρ s π i u b).steps ρ s w.runs.length j t x).run y)
    (h₂ : w₂ = ((w.push (.fresh j t x)).after (mode (F := F) ρ s π i u b) w.runs.length (.fresh j t x) y).2) :
    Logged ρ s i u w₂ w.runs.length (runAfter (mode (F := F) ρ s π i u b) (.fresh j t x) y) [] := by
  have hob := (obeys_steps (π := π) (b := b) (F := F) hρ hs x).next hy
  rcases y with (_ | κ) | ⟨m, k⟩
  · exact ⟨rfl, (fun _ _ _ h => by simp at h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  · simp only [runAfter]
    split
    · exact ⟨rfl, (fun _ _ _ h => by simp at h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · rename_i hst
      refine ⟨rfl, (fun _ _ _ h => by simp at h), (fun _ _ h => by cases h), hob, ?_⟩
      intro hlead κ' hκ'
      cases hκ'
      by_contra hs'
      exact hst ⟨hlead, hs'⟩
  · obtain ⟨hS, hK⟩ := hob
    refine ⟨rfl, (fun _ _ _ h => by simp at h), ?_, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    intro e' k' hw'
    rw [show (runAfter (mode (F := F) ρ s π i u b) (.fresh j t x) (.inr (m, k))).wait = some (m.echo, k) from rfl] at hw'
    cases hw'
    refine ⟨m, rfl, ⟨hS, fun _ => rfl, fun e he _ => ?_⟩, hK⟩
    rw [hS.1 rfl] at he; cases he
variable (ρ s i u) in
structure Good (w : World G) : Prop where
  ok : ρ.Ok
  sane : w.Sane ρ
  log : ∀ c a, w.runs[c]? = some a → ∃ hs, Logged ρ s i u w c a hs
  tags : ∀ τ ∈ w.tags, (τ.echo = .one → τ.dg.2.length = 1) ∧
    (τ.echo = .four → τ.dg.1.to.isSome ∧ τ.dg.2.length = before τ.dg.1) ∧
    (τ.echo = .final → ∃ b ∈ w.runs, b.party = τ.party ∧ b.dg = τ.dg ∧ b.kept.isSome)
theorem good_empty (hρ : ρ.Ok) : Good ρ s i u (World.empty (G := G)) :=
  ⟨hρ, sane_empty, fun c a h => by simp [World.empty] at h, fun τ h => by simp [World.empty] at h⟩
theorem gate_keep {w₂ : World G} {c : ℕ} {a : Run G} (hw : w.Sane ρ) (ha : w.runs[c]? = some a)
    (hne : a.wait.isSome ∨ a.kept = none) (h₂ : ∀ c', c' ≠ c → w₂.runs[c']? = w.runs[c']?) {τ : Tag G}
    (hτ : ∃ b ∈ w.runs, b.party = τ.party ∧ b.dg = τ.dg ∧ b.kept.isSome) :
    ∃ b ∈ w₂.runs, b.party = τ.party ∧ b.dg = τ.dg ∧ b.kept.isSome := by
  obtain ⟨b, hb, h1, h2, h3⟩ := hτ
  obtain ⟨c₃, hc₃⟩ := List.mem_iff_getElem?.1 hb
  have hc : c₃ ≠ c := by
    rintro rfl; have hab : a = b := Option.some.inj (ha.symm.trans hc₃); subst hab
    rcases hne with h | h
    · have := hw.kept a hb h3; rw [this] at h; cases h
    · rw [h] at h3; cases h3
  exact ⟨b, List.mem_iff_getElem?.2 ⟨c₃, by rw [h₂ c₃ hc]; exact hc₃⟩, h1, h2, h3⟩
theorem push_getElem? {a : Run G} {c : ℕ} (hc : c ≠ w.runs.length) {b : Run G}
    (h : (w.push a).runs[c]? = some b) : w.runs[c]? = some b := by
  simp only [World.push, List.getElem?_append] at h
  split at h
  · exact h
  · rename_i h'; have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
theorem kept_none (hw : w.Sane ρ) {c : ℕ} {a : Run G} {e k} (ha : w.runs[c]? = some a) (h2 : a.wait = some (e, k)) :
    a.kept = none := by
  rcases h : a.kept with _ | κ
  · rfl
  · have := hw.kept a (List.mem_iff_getElem?.2 ⟨c, ha⟩) (by simp [h]); rw [this] at h2; cases h2
theorem log_step (hg : Good ρ s i u w) (hm : Moves ρ s (mode (F := F) ρ s π i u false) x w w') :
    ∀ c a, w'.runs[c]? = some a → ∃ hs, Logged ρ s i u w' c a hs := by
  have ht : ∀ e d j τ, d.2 ≠ [] → w.tag e d j = some τ → w'.tag e d j = some τ :=
    fun _ _ _ _ hd h => tag_stays₀ hg.sane hm hd h
  have hf : ∀ d g, w.fours.lookup d = some g → w'.fours.lookup d = some g := fun _ _ h => four_stays' hm h
  intro c a ha
  cases hm with
  | stay => exact hg.log c a ha
  | @start _ j t x' y hs _ hy =>
    rw [after_eq] at ha
    by_cases hc : c = w.runs.length
    · subst hc
      rw [List.getElem?_set_self (by simp [World.push])] at ha; cases ha
      exact ⟨[], logged_start hg.ok hs hy rfl⟩
    · rw [List.getElem?_set_ne (Ne.symm hc)] at ha
      obtain ⟨hs', hl⟩ := hg.log c a (push_getElem? hc ha)
      exact ⟨hs', hl.mono ht hf⟩
  | @reply _ c₀ a₀ e k r held off g w₁ y h1 h2 h3 h4 h5 =>
    rw [after_eq] at ha
    have hr₁ : w₁.runs = w.runs := by split at h4; exact fourth_runs h4; rw [h4.2]
    rw [hr₁] at ha
    by_cases hc : c = c₀
    · subst hc
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1] at ha; cases ha
      obtain ⟨hs₀, hl₀⟩ := hg.log c a₀ h1
      exact logged_reply hl₀ (kept_none hg.sane h1 h2) h2 h4 h5 rfl ht hf
    · rw [List.getElem?_set_ne (Ne.symm hc)] at ha
      obtain ⟨hs', hl⟩ := hg.log c a ha; exact ⟨hs', hl.mono ht hf⟩
  | @refuse _ c₀ a₀ _ _ _ h1 _ =>
    simp only [World.drop] at ha
    by_cases hc : c = c₀
    · subst hc
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1] at ha; cases ha
      obtain ⟨hs₀, hl₀⟩ := hg.log c a₀ h1; exact ⟨hs₀, hl₀.drop.mono ht hf⟩
    · rw [List.getElem?_set_ne (Ne.symm hc)] at ha
      obtain ⟨hs', hl⟩ := hg.log c a ha; exact ⟨hs', hl.mono ht hf⟩
  | @audit _ c₀ a₀ h1 _ =>
    simp only [World.drop] at ha
    by_cases hc : c = c₀
    · subst hc
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1] at ha; cases ha
      obtain ⟨hs₀, hl₀⟩ := hg.log c a₀ h1; exact ⟨hs₀, hl₀.drop.mono ht hf⟩
    · rw [List.getElem?_set_ne (Ne.symm hc)] at ha
      obtain ⟨hs', hl⟩ := hg.log c a ha; exact ⟨hs', hl.mono ht hf⟩
  | four _ _ _ h4 =>
    rw [fourth_runs h4] at ha
    obtain ⟨hs', hl⟩ := hg.log c a ha; exact ⟨hs', hl.mono ht hf⟩
  | pass =>
    obtain ⟨hs', hl⟩ := hg.log c a ha; exact ⟨hs', hl.mono ht hf⟩
theorem tags_of_sends {t : Task G} {j : Party G} {hs : Hist G} {m : Sent G} (hS : Sends t j hs m) {d : Digest G}
    (hd : d.2.length = hs.length) (hd1 : d.1 = t) {e : Echo} (he : m.echo = some e) :
    (e = .one → d.2.length = 1) ∧ (e = .four → d.1.to.isSome ∧ d.2.length = before d.1) ∧ e ≠ .final := by
  obtain ⟨-, h1, h4, hg, -⟩ := hS
  refine ⟨fun h => by subst h; rw [hd]; exact h1.1 he, fun h => by subst h; rw [hd, hd1]; exact h4 he, ?_⟩
  rintro rfl; exact hg he
theorem tags_step (hg : Good ρ s i u w) (hm : Moves ρ s (mode (F := F) ρ s π i u false) x w w') :
    ∀ τ ∈ w'.tags, (τ.echo = .one → τ.dg.2.length = 1) ∧
      (τ.echo = .four → τ.dg.1.to.isSome ∧ τ.dg.2.length = before τ.dg.1) ∧
      (τ.echo = .final → ∃ b ∈ w'.runs, b.party = τ.party ∧ b.dg = τ.dg ∧ b.kept.isSome) := by
  intro τ hτ
  cases hm with
  | stay => exact hg.tags τ hτ
  | @start _ j t x' y hs _ hy =>
    rw [after_eq] at hτ ⊢
    rcases List.mem_append.1 hτ with hn | ho
    · have hob := (obeys_steps (π := π) (b := false) (F := F) (i := i) (u := u) hg.ok hs x').next hy
      rcases y with (_ | κ) | ⟨m, k⟩
      · simp [tagsAfter] at hn
      · simp only [tagsAfter] at hn; split at hn
        · simp at hn
        · rename_i hst
          simp only [List.mem_singleton] at hn; subst hn
          refine ⟨by simp, by simp, fun _ => ⟨_, List.mem_iff_getElem?.2 ⟨w.runs.length,
            List.getElem?_set_self (by simp [World.push])⟩, (runAfter_same _ _).1, (runAfter_same _ _).2.1, ?_⟩⟩
          simp [runAfter, hst]
      · simp only [tagsAfter, List.mem_map, Option.mem_toList] at hn
        obtain ⟨e, he, rfl⟩ := hn
        rw [(hob.1.1 rfl)] at he; simp at he
    · obtain ⟨h1, h2, h3⟩ := hg.tags τ ho
      refine ⟨h1, h2, fun hg' => ?_⟩
      obtain ⟨b, hb, hb1, hb2, hb3⟩ := h3 hg'
      obtain ⟨c₃, hc₃⟩ := List.mem_iff_getElem?.1 hb
      have hlt := (List.getElem?_eq_some_iff.1 hc₃).1
      refine ⟨b, List.mem_iff_getElem?.2 ⟨c₃, ?_⟩, hb1, hb2, hb3⟩
      rw [List.getElem?_set_ne (by omega)]; simp only [World.push]; rw [List.getElem?_append_left hlt]; exact hc₃
  | @reply _ c₀ a₀ e k r held off g w₁ y h1 h2 h3 h4 h5 =>
    have hr₁ : w₁.runs = w.runs := by split at h4; exact fourth_runs h4; rw [h4.2]
    have ht₁ : w₁.tags = w.tags := by split at h4; exact fourth_tags h4; rw [h4.2]
    rw [after_eq] at hτ ⊢
    rw [hr₁]
    rcases List.mem_append.1 hτ with hn | ho
    · obtain ⟨hs₀, hl₀⟩ := hg.log c₀ a₀ h1
      obtain ⟨m, rfl, -, hob⟩ := hl₀.wait _ k h2
      have hob' := (hob _).next h5
      rcases y with (_ | κ) | ⟨m', k'⟩
      · simp [tagsAfter] at hn
      · simp only [tagsAfter] at hn; split at hn
        · simp at hn
        · rename_i hst
          simp only [List.mem_singleton] at hn; subst hn
          refine ⟨by simp, by simp, fun _ => ⟨_, List.mem_iff_getElem?.2 ⟨c₀,
            List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1⟩, (runAfter_same _ _).1, (runAfter_same _ _).2.1, ?_⟩⟩
          simp [runAfter, hst]
      · simp only [tagsAfter, List.mem_map, Option.mem_toList] at hn
        obtain ⟨e', he, rfl⟩ := hn
        have hme := Option.eq_some_of_filter_eq_some he
        obtain ⟨t1, t4, tg⟩ := tags_of_sends hob'.1 (d := (w₁.heard (mode (F := F) ρ s π i u false) a₀ m.echo r off).dg)
          (by simp [World.heard, hl₀.length]) rfl hme
        exact ⟨t1, t4, fun h => absurd h tg⟩
    · rw [ht₁] at ho
      obtain ⟨h1', h2', h3'⟩ := hg.tags τ ho
      refine ⟨h1', h2', fun hg' => gate_keep hg.sane h1 (.inl (by simp [h2])) (fun c' hc => ?_) (h3' hg')⟩
      exact List.getElem?_set_ne (Ne.symm hc)
  | @refuse _ c₀ a₀ _ _ _ h1 h2 =>
    obtain ⟨h1', h2', h3'⟩ := hg.tags τ hτ
    exact ⟨h1', h2', fun hg' => gate_keep hg.sane h1 (.inl h2) (fun c' hc => List.getElem?_set_ne (Ne.symm hc)) (h3' hg')⟩
  | @audit _ c₀ a₀ h1 h2 =>
    obtain ⟨h1', h2', h3'⟩ := hg.tags τ hτ
    exact ⟨h1', h2', fun hg' => gate_keep hg.sane h1 (.inr h2) (fun c' hc => List.getElem?_set_ne (Ne.symm hc)) (h3' hg')⟩
  | four _ _ _ h4 =>
    rw [fourth_tags h4] at hτ; rw [fourth_runs h4]; exact hg.tags τ hτ
  | pass => exact hg.tags τ hτ
theorem Good.step (hg : Good ρ s i u w) (hm : Moves ρ s (mode (F := F) ρ s π i u false) x w w') :
    Good ρ s i u w' := ⟨hg.ok, hg.sane.moves hm, log_step hg hm, tags_step hg hm⟩
theorem good (h : Reach ρ s (mode (F := F) ρ s π i u false) w) : Good ρ s i u w := by
  induction h with
  | empty h => exact good_empty h
  | step _ hm ih => exact ih.step hm
end Moulin.Engine.Redraw
