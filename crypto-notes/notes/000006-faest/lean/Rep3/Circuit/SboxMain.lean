import Rep3.Spec.SboxStatement
import Rep3.Circuit.SboxCircuit
import Rep3.Circuit.Point
/-! The theorem of `Rep3/Spec/SboxStatement.lean`. -/
namespace Faest.Rep3.Sbox

theorem holds_onInputs {c depth n opened input coins st drawn ended} (hc : ∀ k, Layer.Affine (c k)) (plan : List Stretch)
    (p : Point (program c depth n opened) 8 input coins st drawn ended) {Γ : Frame} (last : Γ.last = (plan.map Stretch.rounds).sum)
    (e : Extends p.R p.s (Γ.At 0) Γ.s) : Holds Γ (onInputs c plan n) fun y => Aff (Γ.At (plan.map Stretch.rounds).sum) y ∧
      y Γ.s = evalLayers c (fun p => if p.2 < n then ⟨(input p.1).extractLsb' (8 * p.2) 8⟩ else 0) (plan.map Stretch.depth).sum := by
  have h (x : Place) (lt : x.2 < n) := e.keep (p.inputAt x.1 x.2 (Nat.mul_le_mul_left 8 lt))
  refine (Holds.sboxCircuit hc (by omega) (.pi fun x => .ite (fun lt => (h x lt).1) fun _ => .const 0)).imp fun y k => ⟨k.1.mono, ?_⟩
  exact k.2.trans (congrArg (evalLayers c · _) (funext fun x => ite_congr rfl (fun lt => (h x lt).2) fun _ => rfl))

theorem circuitsValid : CircuitsValid := fun c hc plan n => by
  refine ⟨fun sched hs opened => Point.start 8 fun input coins p => ?_, ?_⟩
  · refine p.compute (plan.map Stretch.rounds).sum hs (Nat.le_refl _) fun Γ last e =>
      (holds_onInputs hc plan p last e).imp fun y h q e' => ?_
    obtain ⟨a, v⟩ := e'.keep h
    refine q.reveal (.flatMapOver fun x _ => (a.app x).val.toBits) (by simp only [List.length_flatMap, toBits_length])
      fun _ _ r _ => r.done fun eq => ?_
    rw [eq, v, List.append_nil]; rfl
  · obtain ⟨p⟩ := Point.nonempty (program c 0 n []) 8 (fun _ => 0) 0 (js := []) .nil nofun
    exact (p.netlist _ (Nat.le_refl _) fun Γ last e => (holds_onInputs hc plan p last e).imp fun _ _ => trivial).1

end Faest.Rep3.Sbox
