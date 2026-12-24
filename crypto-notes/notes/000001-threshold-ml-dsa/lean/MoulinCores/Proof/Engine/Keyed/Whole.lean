import MoulinCores.Proof.Engine.Keyed.Calls
import MoulinCores.Proof.Engine.Chains

/-! # Second kind on keys: the steps, put together -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open Run.Frame Frame.Supply Swap Stack Keyed

theorem keysToRuns_of (keys : Keyed.StepKeys) (tables : Keyed.StepTables) (right : Keyed.StepRight) : KeysToRuns := by
  intro p F C C' K X L N ν B RB opens Z P h h' u m n b c r ε δ ok sub rings good hP
  refine (keys p F C C' K X L N ν B RB opens Z P r δ good fun w => (hP w).releases).trans (add_le_add ?_ le_rfl)
  rw [← right]
  have e (x : K.Lots Z → Prog (F.setting C C').Both (Both.Ans _) Prop) :
      starPr X (sample (K.lots Z) >>= x) = (mean (K.lots Z) fun w => .ofReal (starPr X (x w))).toReal := by
    simp only [starPr, Env.ofReal_pr, via_bind, via_sample]
    rw [Env.Pr, Env.law_sample_seq, PMF.bind_apply]
    rfl
  rw [e, e]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => ENNReal.ofReal_le_one.2 (Env.pr_le_one _ _))) ?_
  exact mean_mono _ fun w _ => ENNReal.ofReal_le_ofReal (tables p F C C' K X L N ν B RB opens Z w P ε ok sub rings)

theorem onKeys_of (good : ProgramsGood) (wire : Wire.Joined) (counts : JoinedCounts) (whole : Specified.Whole) (keys : KeysToRuns) : OnKeys := by
  intro p F C C' K X L N d z h h' u m n b c r ε δ a s J ok rings later m' m₁ n₁ ends counted
  obtain ⟨pre, sub⟩ := premises K X good J ok
  obtain ⟨kem, deal⟩ := whole _ K.hash K.streams K.setup ok.setup K.serves X.profile X.matching _ z pre sub K.intake K.form
    { hashes := 0, steps := m₁, salts := m₁, tests := m₁, names := b } u m₁ n₁
  have last {B : Type} {RB : B → Type} (opens) (Z : K.setup.Simulator B RB) (P : Opened → Keyed.Player K B RB (Bytes × Sig))
      (hP : ∀ w, Keyed.Calls (P w) h h' u m n b c r) :
      Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (Keyed.game L d.draw N P)) ≤
        ends (forging X L N opens Z P) + error X L d.draw N opens Z P r δ ∧ counted (forging X L N opens Z P) := by
    have k (w) := (keyedCalls p F C C' K X L N B RB opens Z h h' u m n b c r).2 _ (P w) (hP w)
    refine ⟨(keys p F C C' K X L N d.draw B RB opens Z P h h' u m n b c r ε δ J.profile J.setting.within rings later hP).trans (add_le_add ?_ le_rfl),
      fun i => ((counts p C C'.1 N _ h' m' i).2 F.rings).1 _ k⟩
    rw [pr_same _ (shown_same N _ _)]
    exact (overShown good J N _ _).trans ((wire p F.rings C C'.1 N).2 d _ _ _ _ ε a s rings J.setting.within C'.2 k)
  clear_value ends counted
  refine ⟨fun W D P q q' hP => ?_, fun D P e q hP => ?_⟩
  · obtain ⟨c₁, c₂, c₃, -⟩ := (keyedCalls p F C C' K X L N _ _ (Setup.Setting.freshOpens D) (Setup.Setting.freshSimulator D) h h' u m n b c r).1 d.draw P
      fun w => (hP w).1
    have x := kem W D _ q q' c₁ c₂ ((c₃ _ q fun w => (hP w).2.1).of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) e <;> exact e))
      ((c₃ _ q' fun w => (hP w).2.2).of_le (by rintro (((_ | _) | _) | _) e <;> exact e))
    have y := last (Setup.Setting.freshOpens D) (Setup.Setting.freshSimulator D) P fun w => (hP w).1
    refine ⟨?_, y.2⟩
    simp only [onKem, kemError, Frame.Supply.cost, kemTerms, overKem] at x ⊢
    linarith [y.1]
  · obtain ⟨c₁, c₂, c₃, -⟩ := (keyedCalls p F C C' K X L N _ _ Specified.Dealing.Post.opens (Specified.dealtSimulator D) h h' u m n b c r).1 d.draw P
      fun w => (hP w).1
    have x := deal D _ e q c₁ c₂ ((c₃ _ e fun w => (hP w).2.1).of_le (by rintro ((_ | _) | _) e <;> exact e))
      ((c₃ _ q fun w => (hP w).2.2).of_le (by rintro ((_ | _) | _) e <;> exact e))
    have y := last Specified.Dealing.Post.opens (Specified.dealtSimulator D) P fun w => (hP w).1
    refine ⟨?_, y.2⟩
    simp only [onDeal, dealError, Frame.Supply.cost, dealTerms] at x ⊢
    linarith [y.1]

end MoulinCores.Run
