import MoulinCores.Proof.Engine.KeyedFirst.Calls
import MoulinCores.Proof.Engine.Specified.SecondBound

/-! # First kind on keys: the steps, put together -/
noncomputable section
namespace MoulinCores.Run.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open Frame.Supply (onKem kemError kemTerms overKem onDeal dealError dealTerms)
open Run.Stack Keyed
open Run.Keyed (starPr)

theorem keysToRuns_of (keys : Keyed.StepKeys) (pool : Keyed.StepPool) (tables : Keyed.StepTables) (last : Keyed.StepRight) : KeysToRuns := by
  intro p F panel C C' K X L N ν Y show' B RB opens Z P k ε T rings cut
  refine (keys p F panel C C' K X L N ν Y show' B RB opens Z P cut).trans (add_le_add ?_ le_rfl)
  rw [← last]
  have e (x : K.Lots Z → Prog (F.setting C C').Both (Both.Ans _) Prop) :
      starPr X (sample (K.lots Z) >>= x) = (mean (K.lots Z) fun w => .ofReal (starPr X (x w))).toReal := by
    simp only [starPr, Env.ofReal_pr, via_bind, via_sample]
    rw [Env.Pr, Env.law_sample_seq, PMF.bind_apply]
    rfl
  rw [e, e]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => ENNReal.ofReal_le_one.2 (Env.pr_le_one _ _))) ?_
  exact mean_mono _ fun w _ => ENNReal.ofReal_le_ofReal ((pool p F panel C C' K X L N ν Y show' B RB opens Z w P).trans
    (tables p F panel C C' K X L N ν Y show' B RB opens Z w P ε T.1.setting.within rings))

theorem onKeys_of (good : ProgramsGood) (runs : OverRuns) (wire : MoulinCores.Wire.First.Joined) (counts : JoinedCounts) (whole : Specified.Whole)
    (keys : KeysToRuns) : OnKeys := by
  intro p F panel C C' K X L N d z h h' u m n b c ε a s T ok rings cut m' m₁ n₁ ends counted
  obtain ⟨pre, sub⟩ := premises K X good T.1 ok
  obtain ⟨kem, deal⟩ := whole _ K.hash K.streams K.setup ok.setup K.serves X.profile X.matching _ z pre sub K.intake K.form
    { hashes := 0, steps := m₁, salts := m₁, tests := m₁, names := b } u m₁ n₁
  have last {B : Type} {RB : B → Type} (opens) (Z : K.setup.Simulator B RB) (P : Opened → Keyed.Caller K B RB (Bytes × Sig))
      (hP : ∀ w, Keyed.Calls (P w) h h' u m n b c) :
      Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (Keyed.game panel L d.draw N opened P)) ≤
        ends (Keyed.forging panel X L N opens Z P) + error panel X L d.draw N opened opens Z P ∧ counted (Keyed.forging panel X L N opens Z P) := by
    have k (w) := (keyedCalls p F panel C C' K X L N B RB opens Z h h' u m n b c).2 _ (P w) (hP w)
    exact ⟨(keys p F panel C C' K X L N d.draw _ opened B RB opens Z P z.k ε T rings cut).trans (add_le_add
      (((runs p F panel C C' X N z.k ε T rings).2 _ _).trans ((wire p F.rings panel C C'.1 N).2 d _ _ _ _ ε a s rings T.1.setting.within C'.2 k)) le_rfl),
      fun i => ((counts p C C'.1 N _ h' m' i).2 F.rings).2 panel _ k⟩
  clear_value ends counted
  refine ⟨fun W D P q q' hP => ?_, fun D P e q hP => ?_⟩
  · obtain ⟨c₁, c₂, c₃, -⟩ := (keyedCalls p F panel C C' K X L N _ _ (Setup.Setting.freshOpens D) (Setup.Setting.freshSimulator D) h h' u m n b c).1 d.draw _
      opened P fun w => (hP w).1
    have x := kem W D _ q q' c₁ c₂ ((c₃ _ q fun w => (hP w).2.1).of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) e <;> exact e))
      ((c₃ _ q' fun w => (hP w).2.2).of_le (by rintro (((_ | _) | _) | _) e <;> exact e))
    have y := last (Setup.Setting.freshOpens D) (Setup.Setting.freshSimulator D) P fun w => (hP w).1
    refine ⟨?_, y.2⟩
    simp only [onKem, kemError, Frame.Supply.cost, kemTerms, overKem] at x ⊢
    linarith [y.1]
  · obtain ⟨c₁, c₂, c₃, -⟩ := (keyedCalls p F panel C C' K X L N _ _ Specified.Dealing.Post.opens (Specified.dealtSimulator D) h h' u m n b c).1 d.draw _
      opened P fun w => (hP w).1
    have x := deal D _ e q c₁ c₂ ((c₃ _ e fun w => (hP w).2.1).of_le (by rintro ((_ | _) | _) e <;> exact e))
      ((c₃ _ q fun w => (hP w).2.2).of_le (by rintro ((_ | _) | _) e <;> exact e))
    have y := last Specified.Dealing.Post.opens (Specified.dealtSimulator D) P fun w => (hP w).1
    refine ⟨?_, y.2⟩
    simp only [onDeal, dealError, Frame.Supply.cost, dealTerms] at x ⊢
    linarith [y.1]

end MoulinCores.Run.First
