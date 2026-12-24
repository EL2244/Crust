import Common.Threshold.Refused.Proof.Spoilt
import Graupel.Heeded.Witness.Won
import Graupel.Turns.Request.Refused.Proof
import Graupel.Turns.Request.Refused.Witness.Spec
/-! # Proof of the loss in the game on request -/
noncomputable section
namespace Graupel.OnRequest.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
theorem lost : Lost := fun E F T N C i msg moment most hi inside => by
  refine spoilt (M := model F T N) hi (fun p => .reshare ⟨p.pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅)))
    (fun p f => f.origin = ⟨p.pk, committee T N⟩) (fun pub x m => ?_) (fun pub f g o u => ?_)
    (A := atOnce F T N fun y => Control.breaker F T N y.1.pk msg) (fun y => ?_) _
  · cases m
    have e : (rule F T N).log ⟨pub, C.toList.map .corrupt⟩ = ⟨pub, C.toList.map .corrupt⟩ :=
      congrArg (Log.mk pub) (by rw [List.filterMap_map]; exact congrFun List.filterMap_eq_map _)
    rw [e]
    refine ⟨?_, le_of_eq_of_le (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun _ ⟨j, r, q, I, ⟨o, n, m⟩, _⟩ => ?_)) (by simp)⟩
    · simp [blocks, Log.add, List.map_map, Function.comp_def]
    · rcases List.mem_cons.1 m with m | m
      · cases m
      · obtain ⟨_, -, b⟩ := List.mem_map.1 m; cases b
  · have v : Told C [i] (.reshare ⟨pub.pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅))) pub ((rule F T N).log g.log) :=
      ⟨u.1, fun j m => let ⟨_, n, a⟩ := u.2.1 j m; ⟨_, n, List.mem_filterMap.2 ⟨_, a, rfl⟩⟩,
        fun j m => List.mem_filterMap.2 ⟨_, u.2.2 j m, rfl⟩⟩
    exact Heeded.never_forged (g := ⟨(rule F T N).log g.log, fun i => (g.state i).1, g.shared⟩) (o ▸ v.lost (fun _ _ t => t) id
      (D := insert i C) (most.symm.trans (card_insert_of_notMem hi).symm).le fun c m =>
        ⟨mem_filter.2 ⟨mem_univ _, inside c m⟩, c, rfl, (mem_insert.1 m).imp_left List.mem_singleton.2⟩)
  · show Leaves _ ((Control.breaker F T N y.1.pk msg).serve ((askAll F T N).atOnce (α := Forgery types)).host _ >>= _)
    exact Leaves.bind (leaves_serve (Heeded.origin y.1.pk) _ _) fun _ a => a
end Graupel.OnRequest.Refused
