import Glaze.Game.Statement.PinnedRime
import Glaze.Game.Witness.PinnedKeys
/-! # Glaze under Rime's key generation: the game is pinned -/
noncomputable section
namespace Glaze.Game.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Pins Classical RimeKeys
open Finset hiding image

theorem rime : Rime := fun Γ tests runs n Qr => by
  refine ⟨fun _ _ => rfl, fun g x m s all => bind_congr fun ok => congrArg pure (propext (and_congr_right fun _ => ?_)), fun w i run => ⟨fun t h => ?_, fun x h => ?_⟩, fun f l => ?_⟩
  · refine ⟨fun w i run S s => w.2 i run _ s rfl rfl rfl, fun w => ⟨all, ?_⟩⟩
    rintro i run ⟨⟨_, _, _, _⟩, S, _, _⟩ s rfl c rfl
    simp only [RimeKeys.plainRequest, holding, Holding.mk.injEq, Committee.mk.injEq] at c
    obtain ⟨rfl, rfl, rfl, rfl⟩ := c
    exact w i run S s
  · cases t
    case keygen =>
      refine lt_of_eq_of_lt (congrArg (List.countP · _) (funext fun e => ?_)) (h rfl)
      rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> first | rfl | exact decide_eq_decide.2 .rfl
    all_goals trivial
  · cases x
    case session x y =>
      refine (serves₃ (RimeKeys.under x w) i run).2 y ((h _ rfl).mono fun f => sum_filter_le ?_)
      rintro (⟨_, _, _ | x, o, _⟩ | _) a e <;> try cases x <;> cases o
      all_goals first | cases e | skip
      dsimp only at e
      split_ifs at e with c
      cases e
      simp [c]
    all_goals trivial
  · exact counts (fun x _ => Pins.replies (fun | .inl z => (OnEngine.glaze Γ).ν z | .inr z => z.law) x) fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact ⟨rfl, rfl⟩

end Glaze.Game.Pinned
