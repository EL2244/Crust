import Refine.GraupelReshare.Refused.Proof.Win
/-! # What is left of the loss on the crates' calls -/
noncomputable section
namespace Refine.GraupelReshare.Refused.Left
open Classical Finset Function Common Common.Threshold _root_.Graupel Graupel.Reshare Common.Threshold.Refused.Proof
variable (D : Deployment) (W : Tables)
abbrev M := D.modelWith (D.step W)
def OnLine (w : Log (D.schemeWith (D.step W))) : Prop :=
  ∀ i r h new aux, (w.heeded none).Started i r (.reshare h new aux) → ∃ p, new = Reshare.committee p
theorem move (x g) (u : OnLine D W g.log) : Leaves (fun r => OnLine D W r.2.log) ((M D W).answer x g) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact fun _ => u
  · rw [Model.answer]
    split_ifs
    · intro seed j r h new aux ⟨o, n, m⟩
      obtain ⟨m, keep⟩ := mem_heeded.1 m
      rcases List.mem_cons.1 m with m | m
      · obtain ⟨rfl, rfl, rfl, eo, en⟩ := Event.step.inj m
        rcases Refused.refuses D W j r h new aux seed (g.state j) with e | e
        · exact absurd ⟨eo.trans (congrArg (·.1.1) e), en.trans (congrArg (·.1.2) e)⟩ keep
        · exact let ⟨_, p, e⟩ := e.2; ⟨p, e.2⟩
      · exact u j r h new aux ⟨o, n, mem_heeded.2 ⟨m, keep⟩⟩
    · exact u
  · rw [Model.answer]
    split_ifs with c
    · exact c.1.elim
    · exact u
  · exact x.elim
theorem start (C : Finset (Seat D.L)) : Leaves (fun d => OnLine D W ⟨d.1, C.toList.map .corrupt⟩) (D.schemeWith (D.step W)).setup := by
  generalize (D.schemeWith (D.step W)).setup = p
  refine Common.Threshold.Witness.leaves_mono p (Common.Hop.leaves_true p) fun d _ i r h new aux ⟨o, n, m⟩ => ?_
  simpa using (mem_heeded.1 m).1
attribute [local irreducible] Model.play Model.answer Leaves in
/-- At the end of each play on the crates' calls, if each committee of the line is fit, the key is protected on the shorter log. -/
theorem no_loss {α : Type} (C) (A : Adversary (D.schemeWith (D.step W)) α) : Leaves (fun r =>
    (∀ p, (M D W).Fit r.2.log ⟨r.2.log.pub.1.pk, Reshare.committee p⟩) →
      (M D W).Protects (r.2.log.heeded none) true ⟨r.2.log.pub.1.pk, Reshare.committee 0⟩) ((M D W).play C A) := by
  have key : Leaves (fun r => OnLine D W r.2.log) ((M D W).play C A) := leaves_play (M := M D W) (C := C) (I := fun g => OnLine D W g.log) (start D W C) (move D W) A
  revert key
  generalize (M D W).play C A = p
  intro key
  refine Common.Threshold.Witness.leaves_mono p key fun r u fit => ⟨.inl rfl, fun h' l => ?_⟩
  rw [fit_heeded]
  suffices ∃ p, h' = ⟨r.2.log.pub.1.pk, Reshare.committee p⟩ by obtain ⟨p, rfl⟩ := this; exact fit p
  induction l with
  | first => exact ⟨0, rfl⟩
  | @next h new _ a ih =>
    obtain ⟨p, rfl⟩ := ih
    obtain ⟨aux, a⟩ := a
    rw [if_pos rfl, enough_heeded] at a
    by_cases e : ∃ i run, (r.2.log.heeded none).Started i run (.reshare ⟨r.2.log.pub.1.pk, Reshare.committee p⟩ new aux)
    · obtain ⟨i, run, s⟩ := e
      obtain ⟨p', rfl⟩ := u _ _ _ _ _ s
      exact ⟨p', rfl⟩
    · exfalso
      refine absurd (fit p) (not_lt.2 (le_trans a (card_le_card fun c hc => ?_)))
      obtain ⟨hc, b | b⟩ := mem_filter.1 hc
      · obtain ⟨i, -, run, s⟩ := b; exact absurd ⟨i, run, s⟩ e
      · exact mem_filter.2 ⟨hc, b⟩
/-- The win on the shorter log is at least the win on the whole log, at both moments. -/
theorem stricter (moment C A) : D.forgeAt moment C A W ≤ Refused.strictAt D moment C A W := by
  refine forged_le 4 (fun w f u => ?_) _ _ _
  cases moment
  · intro y; rw [released_heeded]; exact new_heeded (u y)
  · intro y h l t
    rw [trivial_heeded] at t
    refine u y h (line_of_heeded l) ?_
    have k (c r) (a : D.Finished (D.step W) (w.heeded none) y c r) : D.Finished (D.step W) w y c r := by
      obtain ⟨a, run, m, m', s, n, l⟩ := a
      exact ⟨a, run, m, m', started_of_heeded s, noted_heeded ▸ n, l.trans List.filter_sublist⟩
    obtain ⟨r, a, b, c, d⟩ := t
    refine ⟨r, a, le_trans b (card_le_card fun x hx => ?_), fun x hx hh => k _ _ (c x hx hh), d⟩
    exact mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.imp_left (k _ _)⟩
attribute [local irreducible] Model.play Model.answer Leaves Model.adv Deployment.forgeAt strictAt in
theorem remains : Remains := fun D W C => ⟨fun _ A => no_loss D W C A, fun moment A => stricter D W moment C A⟩
end Refine.GraupelReshare.Refused.Left
