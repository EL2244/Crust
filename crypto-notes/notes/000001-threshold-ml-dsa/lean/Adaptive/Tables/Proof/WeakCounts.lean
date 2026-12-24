import Adaptive.Tables.Proof.WeakFinds
/-! # The reductions' counts -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K}
theorem wcounts : WCounts := by
  intro K G α RG _ _ M E A a q d h hA _ pt e cl w h0 h1
  refine ⟨⟨hA.1, fun i z _ => ?_⟩, fun N hN i z _ => ?_⟩
  · dsimp only; split_ifs
    · trivial
    swap; · trivial
    · exact Weak.caps_wreport _ h0 h1 (hA.2 _) (fun f s u =>
        plain_served (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) u s) _
  · dsimp only; split_ifs
    · trivial
    swap; · trivial
    · refine Weak.calls_wreport _ (fun a _ => .ret a) _ _ _ _ _ _ (Law.calls_map.2 (serve_calls (fun c s => ?_) (hN _) _))
      cases c with
      | hash p x => simp only [host]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      | «open» b c =>
        simp only [host]
        cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c with
        | none => refine Law.calls_map.2 ?_; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
        | some e => trivial
      | other y => exact ⟨le_rfl, fun _ => trivial⟩
      | _ => trivial
end Adaptive.Tables
