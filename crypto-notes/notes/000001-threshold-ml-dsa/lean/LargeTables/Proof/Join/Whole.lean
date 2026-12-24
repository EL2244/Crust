import LargeTables.Proof.Join.Normal.Tables

/-! # The steps joined: KeyGood and OverRuns -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over Normal
open scoped ENNReal
namespace Whole
variable {p : Profile} {F : Frame p}
theorem odds_same {x y : O F Prop} (e : x.Same y) : Over.odds x = Over.odds y := by rw [Over.odds, Over.odds, e.lazy_eq]
theorem odds_sample {β : Type} (l : PMF β) (f : β → O F Prop) : Over.odds (sample l >>= f) = mean l fun b => Over.odds (f b) := by
  simp only [odds_eq, mean_lawWith_sample_seq]
theorem odds_ne_top (x : O F Prop) : Over.odds x ≠ ⊤ := PMF.apply_ne_top _ _
theorem keyTerm_nonneg (c m : ℕ) : 0 ≤ F.keyTerm c m := by
  have : 0 < MoulinCores.bits 263 := Real.rpow_pos_of_pos two_pos _
  unfold keyTerm; positivity
theorem factor_nonneg (dealer : Bool) : 0 ≤ factor dealer := by
  have : 0 < MoulinCores.bits 14 := Real.rpow_pos_of_pos two_pos _
  unfold factor; split_ifs <;> positivity
/-- A win is a win at a sound end, or the end is not sound. -/
theorem odds_split {β : Type} (x : O F β) (w : β → O F Prop) (S : β → Prop) :
    Over.odds (x >>= w) ≤ Over.odds (x >>= fun r => (· ∧ S r) <$> w r) + Over.odds ((fun r => ¬ S r) <$> x) := by
  simp only [odds_eq, mean_lawWith_seq, mean_lawWith_map, ← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases h : S r.1
  · simp [h]
  · rw [ind_pos h]; exact le_add_left (mean_le_one _ fun _ => ind_le_one _)
end Whole
open Whole

theorem keyGood_of (n : Normal) (mid : StepMid) (short : KeysShort) (bad : StepBad) (good : SoundGood) : KeyGood := by
  intro p F X C C' Q ν α P h h' k m e l S c r
  rw [(n p F X C C' Q ν false).2 α P fun s => ¬ s.Good C C', odds_same ((mid p F X C C' Q ν false α P S).map _), map_bind, odds_sample]
  refine ENNReal.toReal_le_of_le_ofReal (keyTerm_nonneg _ _) (mean_le _ fun key hk => ?_)
  have hs := short p F false S.frame key hk
  refine le_trans ?_ (bad p F X C C' Q ν key α P h h' k m e l S hs c r)
  simp only [odds_eq, mean_lawWith_map]
  exact mean_mono _ fun y hy => ind_mono fun a b => a (good p F X C C' Q ν key α P S hs _ _ _ y hy b)

theorem overRuns_of (n : Normal) (mid : StepMid) (short : KeysShort) (bad : StepBad) (sim : StepSim) (blank : StepBlank) (calls : WireCalls) :
    OverRuns := by
  intro p F X C C' Q dealer ν P h h' k m e l S c r
  refine ⟨?_, calls p F X C C' Q dealer P h h' k m c⟩
  obtain ⟨e₁, e₂⟩ := (n p F X C C' Q ν dealer).1 P
  set ε : ℝ := if dealer then 0 else F.keyTerm (e * (l + 1) + k + m) m with hε
  have ε0 : 0 ≤ ε := by rw [hε]; split_ifs; exacts [le_rfl, keyTerm_nonneg _ _]
  have main : Over.odds (gameL C C' Q X ν dealer P) ≤ .ofReal ε + .ofReal (factor dealer) * Over.odds (gameR C C' Q X ν dealer P) := by
    rw [gameL, odds_same ((mid p F X C C' Q ν dealer _ P S).left _), bind_assoc, odds_sample, add_comm]
    refine le_trans ?_ (add_le_add (blank p F X C C' Q ν dealer P S) le_rfl)
    rw [odds_sample, ← mean_add_const]
    refine mean_mono _ fun key hk => ?_
    have hs := short p F dealer S.frame key hk
    rw [bind_map_left]
    refine (odds_split _ _ fun r : _ × Mid F => Sound key dealer r.2.2.1 r.2.1).trans (add_le_add (sim p F X C C' Q ν dealer key P S hs) ?_)
    cases dealer
    · exact bad p F X C C' Q ν key _ P h h' k m e l S hs c r
    · simp only [odds_eq, mean_lawWith_map]
      exact mean_le _ fun y _ => (ind_neg fun a => a (.inl rfl)).le.trans zero_le
  rw [e₁, e₂]
  have f0 := factor_nonneg dealer
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (odds_ne_top _)⟩) main).trans_eq ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (odds_ne_top _)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ε0, ENNReal.toReal_ofReal f0]

end LargeTables.Run
