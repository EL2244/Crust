import Selection.Proof.Ratio.ToyFits
import Selection.Proof.Ratio.Fresh
/-! Two kinds of sessions. -/
namespace Selection.Ratio
open Faest HiddenToy Toy
open Faest.Prog hiding pure bind

theorem kindsToy : KindsToy := by
  refine fun n => ⟨fun labels kind => ?_, ?_⟩
  · cases kind
    · refine ⟨fun E pk w ch hE hk => ⟨fun g => ?_, (keyed_fit labels E pk w ch hE hk).ideal, fun _ _ _ _ => rfl,
        fun _ _ _ _ _ _ e => e, fun v k h => le_of_eq' ?_⟩, fun _ _ _ _ => List.nil_sublist _⟩
      · cases ch <;> simp [Scheme.realTriple, Transcripts.vary, kindVariant, kindPre, triple, Scheme.phi, expect_bind]
        all_goals rfl
      · exact (Rat.mul_one _).trans (mass_pair (HiddenToy.blocks n _) (fun _ => bits n) v k).symm
    · exact ⟨keyed_fit labels, fun _ _ _ _ => List.Sublist.refl _⟩
  · intro adv hn
    refine ⟨Eq.trans ?_ (keyedTight n hn).1, ?_, ?_⟩ <;>
      simp only [adv, HiddenToy.adv, Scheme.advAsk, Scheme.advZk, probOthers_eq, Scheme.askGame, Scheme.zkGame, askApart,
        test, Scheme.realTriple, kindPre, simOf]
    · simp [Scheme.askOracles, Scheme.realTriple, simOf, vec, expect_bind, triple]
    · simp [Scheme.askOracles, Scheme.realTriple, simOf, Rat.sub_self, vec, expect_bind, triple, icm_const]
    · simp [Scheme.askOracles, Rat.sub_self, icm_const]

theorem servedInOrder : ServedInOrder := by
  intro S f test D
  refine ⟨fun triple qp => ?_, fun pk sessions => ?_⟩
  · match qp with
    | 0 | 1 | _ + 2 =>
      simp [D, probOthers_eq, Scheme.askGame, Scheme.askOracles, expect_bind, ind_true, ind_false]
  · match sessions with
    | [] | [_] | _ :: _ :: _ => rfl

end Selection.Ratio
