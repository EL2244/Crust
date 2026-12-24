import Gyre.Async.Quantum.Proof.Attackers.ApartLive
import Gyre.Async.Quantum.Proof.Attackers.TwoLive
import Gyre.Async.Quantum.Statement.StandsApart
import Quantum.Proof.BuiltSame
import Quantum.Proof.CloserTop
noncomputable section
namespace Quantum
open Classical Common
theorem standsApart : StandsApart := by
  intro I Q G α β R RG A B o j q d h a η c K mark k n P F caps s
  have capsB : B.Caps o j q d h := by
    obtain ⟨_, _, rfl, keep⟩ := s.like
    exact keep _ _ _ _ _ caps
  have carried (w : Wrap K I α β) (hw : w.Ok o mark k) (same : ∀ c', Same (F c') (w.run fun i => ofCoins (c' i))) :
      Carried w A B o mark (j * k) k q d η F c := by
    refine ⟨hw, same, fun σ g t => (same c σ g t).trans ((builds _ _ _ _ _ _ _ _ w B _ o mark j k q d h hw capsB s.plays).1 σ g t),
      Nearby.same_left (same c) (closer _ _ _ _ _ _ _ _ w A _ o mark j k q d h η hw caps s.near), fun D hD => ?_⟩
    have capsD : D.Caps o j q d h := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl <;> assumption
    exact (builds _ _ _ _ _ _ _ _ w D _ o mark j k q d h hw capsD fun _ => .refl _).2.1
  refine ⟨fun r ⟨w, hw, all⟩ => ⟨w, carried w hw fun c' => (all c').1, fun c' => (all c').2, fun pc =>
    ⟨buildsTwo _ _ _ _ _ _ _ _ w B _ o mark j k q d h n hw capsB s.plays ((all c).2 pc).1,
      buildsApart _ _ _ _ _ _ _ _ w B _ o mark j k q d h r hw capsB s.plays ((all c).2 pc).2⟩⟩,
    fun ⟨w, hw, all⟩ => ⟨w, carried w hw fun c' => (all c').1, fun c' => (all c').2, fun pc =>
      (builds _ _ _ _ _ _ _ _ w B _ o mark j k q d h hw capsB s.plays).2.2.2 n ((all c).2 pc)⟩⟩
end Quantum
