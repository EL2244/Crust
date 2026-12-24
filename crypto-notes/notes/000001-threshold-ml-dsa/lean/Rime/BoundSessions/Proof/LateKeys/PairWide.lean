import Rime.BoundSessions.Proof.Bound.RowSide
import Rime.BoundSessions.Proof.ExpandA.Row
import Rime.Proof.LateKeys.Rows
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit calls work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit made_pairLate mark steps_mark)
export Common.Hop (Shaped Shaped.comp' Solver)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (of read)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Wide
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Bound Rime.Tool.Hyb
variable {G : Setting} {T : Signer G}
def RowKemLate (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let M := toMat T; let U := upper C' ld T r; let n := work G w * (work G w + 2)
  ∀ c j i, Solver (M.comp ((U.comp (toKem T c C' ld)).comp (toPairLate G.W.kem (G.n ^ 2) j i))) mark (fun _ => false)
    (fun A => (toPairLate G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run (M.run A)))) (fun _ => ((), (), ()))
    (fun _ => True) 2 (4 * n + 3) False
theorem rowKemLate (tl : Tools) (ls : Hop.Lasts) (kem : KemShape) {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) :
    RowKemLate T w C' ld r := fun c j i => by
  have b := (kem G T c C' ld w r (fun _ => true) h).2
  refine ((Shaped.comp' tl ls (j := 2) one_le_two (leads_mat T 2) (Shaped.comp' tl ls one_le_two (fits := fun _ => True)
    ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩
    (made_pairLate G.W.kem _ j i 2))).mono (w' := 4 * (work G w * (work G w + 2)) + 3) (by simp only [max_self]; omega)
    fun _ _ => trivial).solver' tl ls (fun A => ?_) rfl False.elim False.elim
  rw [tl.composes, tl.composes, tl.composes]
end Rime.BoundSessions.Wide
