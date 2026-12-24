import MoulinCores.Proof.Engine.Specified.SecondCalls
import MoulinCores.Proof.Engine.Chains

/-! # Second kind on the specified engine: the counts and the bound -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open Run.Frame Frame.Supply Enters Swap
open Stack

theorem idealIsRuns : IdealIsRuns := fun p F C C' K X N ν B RB opens Z P => by
  rw [pr_same _ (shown_same N _ _), ← ideal_runs, goal_eq, goal_eq]
  exact Prog.Same.pr (.right _ fun w => ((shown_same N _ _).serve _ _).map _) _

theorem specifiedCalls : SpecifiedCalls := fun p F C C' K X N B RB h h' u m n b => by
  refine ⟨fun ν P hP => ?_, fun opens Z α P hP => ?_⟩
  · have := counted K (G := playShown ν N (K.ports B RB) P) (u := u) (m := m) (n := n) (b := b)
      (fun | .hashes => 0 | .raw => u | .brings => n | .sends _ => 0 | _ => m) ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (few_shown K N hP)
    · exact ⟨this.1, this.2, fun o q hq => calls_joint K (o := (Class.sends o).mark) (fun _ _ _ => rfl) (calls_shown K N (.sends o) fun w =>
        (hq w).of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) e <;> exact e))⟩
    intro c hc
    refine calls_shown K N c fun w => ?_
    cases c
    case sends => exact absurd rfl (hc _)
    case hashes => exact (Prog.Calls.none _ 0).of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) e <;> exact e)
    case raw => exact (hP w).raw.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) e <;> exact e)
    case brings => exact (hP w).starts.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) e <;> exact e)
    all_goals exact (hP w).moves.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) e <;> first | exact e | rfl | cases e)
  · have k (u v w) : Costs (onWire u v w) (translate N X (K.through X opens Z P)) (u * h + v * h' + (4 * u + F.perMove * w) * m) :=
      costs_translate N X u v w (costs_through K X opens Z u v w
        (((((Costs.of_calls hP.hash).times u).add ((Costs.of_calls hP.late).times v)).add ((Costs.of_calls hP.moves).times _)).mono
          (by rintro (z | z | _ | _ | _ | _ | _ | _ | z) <;> simp [onPosts]) le_rfl))
    refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by omega)), costs_iff.1 ((k 0 1 0).mono ?_ (by omega)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
    all_goals rintro (z | z | _) <;> simp [onWire]

theorem onSpecified_of (good : ProgramsGood) (wire : Wire.Joined) (counts : JoinedCounts) (whole : Specified.Whole) : OnSpecified := by
  intro p F C C' K X N d z h h' u m n b ε a s J ok rings m' ends counted
  obtain ⟨pre, sub⟩ := premises K X good J ok
  obtain ⟨kem, deal⟩ := whole _ K.hash K.streams K.setup ok.setup K.serves X.profile X.matching _ z pre sub K.intake K.form
    { hashes := 0, steps := m, salts := m, tests := m, names := b } u m n
  have last {B : Type} {RB : B → Type} (opens) (Z : K.setup.Simulator B RB) (P : Opened → K.Player B RB (Bytes × Sig)) (hP : ∀ w, Calls (P w) h h' u m n b) :
      Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (playShown d.draw N (K.ports B RB) P)) ≤
        ends (K.adversary X N opens Z P) ∧ counted (K.adversary X N opens Z P) := by
    have c (w) := (specifiedCalls p F C C' K X N B RB h h' u m n b).2 opens Z _ (P w) (hP w)
    rw [idealIsRuns, pr_same _ (shown_same N _ _)]
    exact ⟨(overShown good J N _ _).trans ((wire p F.rings C C'.1 N).2 d _ _ _ _ ε a s rings J.setting.within C'.2 c),
      fun k => ((counts p C C'.1 N _ h' m' k).2 F.rings).1 _ c⟩
  clear_value ends counted
  refine ⟨fun W D P q q' hP => ?_, fun D P e q hP => ?_⟩
  · obtain ⟨c₁, c₂, c₃⟩ := (specifiedCalls p F C C' K X N _ _ h h' u m n b).1 d.draw P fun w => (hP w).1
    have x := kem W D _ q q' c₁ c₂ ((c₃ _ q fun w => (hP w).2.1).of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) e <;> exact e))
      ((c₃ _ q' fun w => (hP w).2.2).of_le (by rintro (((_ | _) | _) | _) e <;> exact e))
    have y := last (Setup.Setting.freshOpens D) (Setup.Setting.freshSimulator D) P fun w => (hP w).1
    refine ⟨?_, y.2⟩
    simp only [onKem, kemError, Frame.Supply.cost, kemTerms, overKem] at x ⊢
    linarith [y.1]
  · obtain ⟨c₁, c₂, c₃⟩ := (specifiedCalls p F C C' K X N _ _ h h' u m n b).1 d.draw P fun w => (hP w).1
    have x := deal D _ e q c₁ c₂ ((c₃ _ e fun w => (hP w).2.1).of_le (by rintro ((_ | _) | _) e <;> exact e))
      ((c₃ _ q fun w => (hP w).2.2).of_le (by rintro ((_ | _) | _) e <;> exact e))
    have y := last Specified.Dealing.Post.opens (Specified.dealtSimulator D) P fun w => (hP w).1
    refine ⟨?_, y.2⟩
    simp only [onDeal, dealError, Frame.Supply.cost, dealTerms] at x ⊢
    linarith [y.1]

end MoulinCores.Run
