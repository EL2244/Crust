import Moulin.Proof.Engine.RedrawLogMove
import MoulinUnaided.Carries.Proof.Engine.RunInv
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {w w' : World G} {x : Move F} {μ : Mode F}

theorem four_stays'C (h : MovesC ρ s μ x w w') {d g} (hd : w.fours.lookup d = some g) : w'.fours.lookup d = some g := by
  cases h with
  | stay => exact hd
  | start => rw [after_fours]; exact hd
  | reply _ _ _ h4 =>
    rw [after_fours]; split at h4
    · exact fourth_lookup h4 hd
    · rw [h4.2]; exact hd
  | refuse => exact hd
  | audit => exact hd
  | four _ _ _ h4 => exact fourth_lookup h4 hd
  | pass => exact hd
theorem tags_newC (hw : w.Sane ρ) (h : MovesC ρ s μ x w w') {τ : Tag G} (hm : τ ∈ w.tags) (hd : τ.dg.2 ≠ []) :
    ∃ τs, w'.tags = τs ++ w.tags ∧ ∀ τ' ∈ τs, τ'.party = τ.party → τ'.dg.near ≠ τ.dg.near := by
  have hw' := hw.movesC h
  cases h with
  | start =>
    obtain ⟨τs, hτ, hτs⟩ := after_tags (μ := μ) _ _ _ _
    refine ⟨τs, hτ, fun τ' hτ' _ e => hd (List.eq_nil_of_length_eq_zero ?_)⟩
    rw [← Digest.length_of_near e, (hτs τ' hτ').2]; rfl
  | @reply _ c a e' k r held off g w₁ y h1 h2 h3 h4 _ =>
    obtain ⟨τs, hτ, hτs⟩ := after_tags (μ := μ) w₁ c (w₁.heard μ a e' r off) y
    have ht₁ : w₁.tags = w.tags := by split at h4; exact fourth_tags h4; rw [h4.2]
    rw [ht₁] at hτ
    refine ⟨τs, hτ, fun τ' hτ' hj hn => ?_⟩
    have hdg := hw'.tag_dg (hτ ▸ List.mem_append_left _ hτ') (hτ ▸ List.mem_append_right _ hm) hj hn
    obtain ⟨hs', hd'⟩ := hτs τ' hτ'
    obtain ⟨a₂, ha₂, hs₂, -, hsuf⟩ := hw.tags τ hm
    obtain ⟨c₂, hc₂⟩ := List.mem_iff_getElem?.1 ha₂
    have e2 : τ.dg.2 = r :: a.dg.2 := by rw [← hdg, hd']; rfl
    have hsuf' : r :: a.dg.2 <:+ a₂.dg.2 := e2 ▸ hsuf
    have same : c₂ = c → False := by
      rintro rfl; rw [h1] at hc₂; cases hc₂
      exact absurd hsuf'.length_le (by simp)
    apply same
    have hl := getLast?_of_suffix hsuf' (List.cons_ne_nil _ _)
    by_cases h0 : a.dg.2 = []
    · rw [h0, List.getLast?_singleton] at hl
      have n₂ := (hw.nonce c₂ a₂ hc₂ r hl).1
      have n := (h3.1 h0).1
      rw [hs₂, ← hj, hs'] at n₂; change r.nonces a.party = _ at n₂; rw [n] at n₂; cases n₂; rfl
    · obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil h0
      rw [hbl, List.getLast?_cons_cons] at hl
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (by simp : (b :: l).getLast?.isSome)
      exact (hw.unique h1 hc₂ (by rw [hs₂, ← hj, hs']; rfl) (by rw [hbl, hz]) (by rw [hl, hz])).symm
  | four _ _ _ h4 => exact ⟨[], fourth_tags h4, nofun⟩
  | _ => exact ⟨[], rfl, nofun⟩
theorem tag_stays₀C (hw : w.Sane ρ) (h : MovesC ρ s μ x w w') {e d j τ} (hd : d.2 ≠ []) (ht : w.tag e d j = some τ) :
    w'.tag e d j = some τ := by
  obtain ⟨hm, h1, -, h3⟩ := World.tag_some ht
  obtain ⟨τs, e1, hτs⟩ := tags_newC hw h hm (ne_nil_of_near (Digest.near_of_held h3) hd)
  rw [World.tag, e1, find?_append_none fun τ' hτ' => decide_eq_false fun h' =>
    hτs τ' hτ' (h'.1.trans h1.symm) (Digest.near_of_held (h'.2.2.trans h3.symm))]
  exact ht
theorem nearTag_staysC (hw : w.Sane ρ) (h : MovesC ρ s μ x w w') {e d j τ} (hd : d.2 ≠ []) (ht : w.nearTag e d j = some τ) :
    w'.nearTag e d j = some τ := by
  obtain ⟨hm, h1, -, h3⟩ := World.nearTag_some ht
  obtain ⟨τs, e1, hτs⟩ := tags_newC hw h hm (ne_nil_of_near h3 hd)
  rw [World.nearTag, e1, find?_append_none fun τ' hτ' => decide_eq_false fun h' =>
    hτs τ' hτ' (h'.1.trans h1.symm) (h'.2.2.trans h3.symm)]
  exact ht
end Moulin.Engine.Redraw
