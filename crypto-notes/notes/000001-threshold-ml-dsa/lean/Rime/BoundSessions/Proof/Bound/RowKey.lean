import Rime.BoundSessions.Proof.Bound.RowLead
import Rime.BoundSessions.Proof.KeyGeneration.ShellEufCount
import Rime.Proof.Bound.RowKey
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit made_pair made_prf made_signer steps_mark)
export Common.Hop (Shaped Shaped.comp')
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
theorem rowsKey (tl : Tools) (ls : Hop.Lasts) (kem : KemShape) (prf : PrfShape) {G : Setting} {T : Signer G} {C' ld w}
    (h : Keygen.Fit T C' ld w) (r : ℕ) : RowsKey T w C' ld r := by
  refine ⟨fun i => ?_, fun c j i => ?_, fun c i => ?_⟩
  · obtain ⟨a, b, d⟩ := Shell.eufShape G T C' ld w h
    exact ((Shaped.comp' tl ls le_rfl (fits := fun _ => True) ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩
      (made_signer G.W.identity i 1)).mono (by simp) fun _ _ => trivial).solver' tl ls (fun A => by rw [tl.composes])
      rfl False.elim False.elim
  · have b := (kem G T c C' ld w r (fun _ => true) h).2
    refine ((Shaped.comp' tl ls le_rfl (fits := fun _ => True) ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b,
      fun _ _ => trivial, False.elim⟩ (made_pair G.W.kem _ j i 1)).mono (by simp) fun _ _ => trivial).solver' tl ls (fun A => ?_)
      rfl False.elim False.elim
    rw [tl.composes, tl.composes]
  · obtain ⟨Inv, f, b⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    refine ((Shaped.comp' tl ls le_rfl (fits := (·.Fits ld)) ⟨_, _, (prf G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b,
      f, False.elim⟩ (made_prf G.W.prf i 1)).mono (w' := 2 * (work G w * (work G w + 2)) + 1) (by simp only [max_self]; omega)
      fun _ d => d.1).solver' tl ls (fun A => ?_)
      rfl False.elim False.elim
    rw [tl.composes, tl.composes]
end Rime.BoundSessions.Bound
