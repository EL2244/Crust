import Refine.Freshet.Witness.Blame.Clears
import Refine.Freshet.Proof.Prepare.All
/-! # The same on the crate's calls -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Aeneas Aeneas.Std Aeneas.Std.WP freshet freshet.prepare

theorem onCode : OnCode := by
  intro X O grp g U hL
  have hs := U.group.setting.ok
  obtain ⟨-, took, judged⟩ := complaints O g hs hL
  have Ck := Prepare.checks O g grp U.at
  have J := Prepare.judges O g grp U.at
  refine ⟨fun x i front pc hx => ?_, fun c l hc => ⟨fun b hb => ?_, fun hl => ?_⟩, fun j hj hb => ⟨fun k hk => ?_, fun es l D w m hD => ?_,
    fun es seed m => ?_⟩⟩
  · refine spec_mono ((Prepare.dealings O g grp U (arr 64#usize 0) (arr 32#usize 0) front).2.2.2.2.2.1 x i pc fun _ => hx) ?_
    rintro ⟨v | e, x'⟩ h <;> exact (congrArg (Took O g _ _ _ _) h.1).mp (took _ _ _ _)
  · exact spec_mono ((Ck.2 c hc).1 hb l b b).2.2 fun z h => h.1 ▸ (judged _ hc).1 ..
  · exact spec_mono ((Ck.2 c hc).2.1 l hl).2.2 fun z h => h.1 ▸ (judged _ hc).2 _ hl
  · exact spec_mono ((J.2 j hj).2.1 k hb hk) fun e h => h.1 ▸ (spares O g hs hL _ hj.1).1 _ (by simpa [judgingOf, countedOf] using hk)
  · refine spec_mono (((J.2 j hj).2.2.1 es).2.2 l D w hb m hD) fun ⟨j', fs⟩ h =>
      (congrArg (Settled O g _ _ _ _ _) h.1).mpr (((spares O g hs hL _ hj.1).2 _ ?_).1 ..)
    rw [List.map_map, judgingOf, countedOf, ← m.1, nats, List.map_map]; rfl
  · refine spec_mono ((J.2 j hj).2.2.2 es seed hb m) ?_
    rintro _ h p rfl
    exact planned h.1

end Refine.Freshet.Prepare.Blame
