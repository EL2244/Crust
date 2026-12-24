import Ml87.Glaze.Moulin.Proof.Engine.RedrawLogGood
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawLogRun
-- A copy of `MoulinUnaided.Proof.Shared.RedrawLogGood`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u : Secrets}
  {w w' : World G} {x : Move F}

variable (ρ S i u) in
structure Good (w : World G) : Prop where
  ok : ρ.Ok
  sane : w.Sane ρ
  log : ∀ c a, w.runs[c]? = some a → ∃ hs, Logged ρ (S a.dg.1) i u w c a hs
  tags : ∀ τ ∈ w.tags, (τ.echo = .one → τ.dg.2.length = 1) ∧
    (τ.echo = .four → τ.dg.1.to.isSome ∧ τ.dg.2.length = before τ.dg.1) ∧
    (τ.echo = .final → ∃ b ∈ w.runs, b.party = τ.party ∧ b.dg = τ.dg ∧ b.kept.isSome)
theorem good_empty (hρ : ρ.Ok) : Good ρ S i u (World.empty (G := G)) :=
  ⟨hρ, sane_empty, fun c a h => by simp [World.empty] at h, fun τ h => by simp [World.empty] at h⟩
theorem log_step (hg : Good ρ S i u w) (hm : Moves ρ S (mode (F := F) ρ S π i u false) x w w') :
    ∀ c a, w'.runs[c]? = some a → ∃ hs, Logged ρ (S a.dg.1) i u w' c a hs := by
  have ht : ∀ e d j τ, d.2 ≠ [] → w.tag e d j = some τ → w'.tag e d j = some τ :=
    fun _ _ _ _ hd h => tag_stays₀ hg.sane hm.base hd h
  have hf : ∀ d g, w.fours.lookup d = some g → w'.fours.lookup d = some g := fun _ _ h => four_stays' hm.base h
  intro c a ha
  cases hm with
  | stay => exact hg.log c a ha
  | @start _ j t x' y hs _ hy =>
    rw [after_eq] at ha
    by_cases hc : c = w.runs.length
    · subst hc
      rw [List.getElem?_set_self (by simp [World.push])] at ha; cases ha
      rw [(runAfter_same _ _).2.1]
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
      rw [(runAfter_same _ _).2.1]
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
theorem tags_step (hg : Good ρ S i u w) (hm : Moves ρ S (mode (F := F) ρ S π i u false) x w w') :
    ∀ τ ∈ w'.tags, (τ.echo = .one → τ.dg.2.length = 1) ∧
      (τ.echo = .four → τ.dg.1.to.isSome ∧ τ.dg.2.length = before τ.dg.1) ∧
      (τ.echo = .final → ∃ b ∈ w'.runs, b.party = τ.party ∧ b.dg = τ.dg ∧ b.kept.isSome) := by
  intro τ hτ
  cases hm with
  | stay => exact hg.tags τ hτ
  | @start _ j t x' y hs _ hy =>
    rw [after_eq] at hτ ⊢
    rcases List.mem_append.1 hτ with hn | ho
    · have hob := (obeys_steps (S := S) (π := π) (b := false) (F := F) (i := i) (u := u) hg.ok hs x').next hy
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
        obtain ⟨t1, t4, tg⟩ := tags_of_sends hob'.1 (d := (w₁.heard (mode (F := F) ρ S π i u false) a₀ m.echo r off).dg)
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
theorem Good.step (hg : Good ρ S i u w) (hm : Moves ρ S (mode (F := F) ρ S π i u false) x w w') :
    Good ρ S i u w' := ⟨hg.ok, hg.sane.moves hm.base, log_step hg hm, tags_step hg hm⟩
theorem good (h : Reach ρ S (mode (F := F) ρ S π i u false) w) : Good ρ S i u w := by
  induction h with
  | empty h => exact good_empty h
  | step _ hm ih => exact ih.step hm
end MoulinUnaided.Engine.Shared.Redraw
