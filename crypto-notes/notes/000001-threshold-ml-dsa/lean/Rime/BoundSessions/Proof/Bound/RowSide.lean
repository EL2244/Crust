import Rime.BoundSessions.Proof.Bound.RowKey
import Rime.BoundSessions.Proof.Bound.Statement
import Rime.Proof.Bound.RowSide
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit even flat_deal flat_laws flat_name flat_none flat_use key_steps made_pair made_prf made_signer pair_steps sends_on signer_steps steps_mark)
export Common.Hop (Flat)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
variable (tl : Tools)
include tl in
theorem asksKey (kem : KemShape) (prf : PrfShape) {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) :
    AsksKey T w C' ld r := by
  refine ⟨fun i A N s y => ?_, fun c j i A N s y => ?_, fun c i A N s y => ?_⟩
  · obtain ⟨a, -, d⟩ := Shell.eufShape G T C' ld w h
    obtain ⟨_, b⟩ := (made_signer G.W.identity i 1).reads
    exact Law.calls_mono (sends_on tl b (signer_steps _ i) (sends_on tl a d s) y) (by beta_reduce; omega)
  · obtain ⟨_, b⟩ := (made_pair G.W.kem (G.n ^ 2) j i 1).reads
    have := sends_on tl (kem G T c C' ld w r (fun _ => false) h).1 (steps_mark _ (kem G T c C' ld w r (fun _ => true) h).2) s
    rw [tl.composes] at this
    exact Law.calls_mono (sends_on tl b (pair_steps _ _ j i) this y) (by beta_reduce; omega)
  · obtain ⟨_, b⟩ := (made_prf G.W.prf i 1).reads
    obtain ⟨Inv, -, d⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    have := sends_on tl (prf G T c C' ld w r (fun _ => false) h).1 (steps_mark _ d) s
    rw [tl.composes] at this
    exact Law.calls_mono (sends_on tl b (key_steps _ i) this y) (by beta_reduce; omega)

variable {G : Setting} {T : Signer G}
theorem flat_pt : Flat (Point.law (G := G)) := fun u => by
  cases u <;> first | exact flat_name _ | exact flat_deal _ | exact even fun _ => rfl
theorem flat_cell : Flat (Cell.law (G := G)) := fun u => by
  cases u
  case seed i x => cases x <;> exact even fun _ => rfl
  all_goals first | exact flat_name _ | exact flat_deal _ | exact flat_use _ | exact even fun _ => rfl
theorem flatKey (h : Flat T.law) (C' : PieceSet G) (ld : Party G) (r : ℕ) : FlatKey T C' ld r :=
  have o : Flat (laws (Ora.law (T := T)) (Cell.law (G := G))) := flat_laws
    (fun | .h x => flat_pt x | .a _ => (even fun _ => rfl) | .s x => h x | .f _ => even fun _ => rfl) flat_cell
  ⟨flat_laws (flat_none _) o, o, fun _ => ⟨o, o⟩,
    fun | .s x => h x | .f _ => (even fun _ => rfl) | .own _ u => flat_use u | .pair _ _ u => flat_use u,
    fun _ c => flat_use c.2, fun _ => flat_none _, fun _ _ => flat_none _, fun _ _ => ⟨fun _ => even fun _ => rfl, flat_none _⟩⟩
end Rime.BoundSessions.Bound
