import MoulinHelped.Adaptive.Proof.LinkDefs
/-! # The draws of a first commit, as nested means -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem mean_late (F : Coins G → ℝ≥0∞) : avg (lateLaw G) F = avg (unif (Table G)) fun π => avg (unif (Fin 3 → Fin 2968 → Twin)) fun u =>
    avg (each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) fun R => F ⟨0, 0, 0, π, u, R, 0⟩ := by
  unfold lateLaw coinLaw
  simp only [Up.mean_map, Up.mean_bind', Up.mean_pure', Up.mean_const]
theorem mean_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (Φ : A → B → ℝ≥0∞) :
    avg (unif A) (fun a => avg (unif B) fun b => Φ a b) = avg (unif (A × B)) fun x => Φ x.1 x.2 :=
  (Up.mean_unif_prod fun x : A × B => Φ x.1 x.2).symm
variable [Bad]
theorem added_with (w : World G) (p) : World.added { w with committed := p } = w.added := rfl
/-- The first commit of the simulator that draws late, at the ideal signer. -/
theorem mean_firstLate (g : Oracles) (w : World G) (a : PrepRun G) (κ : PrepResult G) (n : Notes G) (l : List Box.KeyState)
    (F : (Unit × Notes G) × List Box.KeyState → ℝ≥0∞) : avg (onBox G g (Sim.firstLate w a κ n) l) F =
    avg (unif (Table G)) fun π => avg (unif (Fin 3 → Fin 2968 → Twin)) fun u =>
      avg (each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) fun R =>
        avg (onBox G g (Sim.opening w a κ n.coins.length ⟨0, 0, 0, π, u, R, 0⟩) l) fun r =>
          F (((), { n with coins := n.coins ++ [⟨0, 0, 0, π, u, R, 0⟩], moved := n.moved ++ [r.1] }), r.2) := by
  unfold Sim.firstLate
  simp only [onBox_bind, onBox_sample, onBox_pure, Up.mean_bind, Up.mean_map, Up.mean_pure, mean_late]
end MoulinHelped.Adaptive.Link
