import MoulinHelped.Proof.Game.Field.Small
import MoulinHelped.Proof.Game.Run.Gauss
open Moulin.Sampler
noncomputable section
namespace MoulinHelped
open Finset Shared.Games

def drawGaWith (tab : ℕ → ℕ) (s : ℕ → Stream) (d : ℕ × ℕ) (i : ℕ) : ℤ := let w := weights d.1 d.2
  (w.zipIdx.map fun x => (x.1 : ℤ) * gaussWith tab (s (i % 4)) (i / 4 * w.length + x.2)).sum

theorem drawGa_with (tab : ℕ → ℕ) (h : ∀ k ∈ Icc 1 155, c 13.2 155 16 k = tab k) (s : ℕ → Stream)
    (d : ℕ × ℕ) (i : ℕ) : drawGa s d i = drawGaWith tab s d i := by
  unfold drawGa drawGaWith
  simp only [gaussAt_with tab h]
end MoulinHelped
end
