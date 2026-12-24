import Rime.Mldsa87.Masked.Proof.Bound.Fit
import Rime.Mldsa87.Masked.Proof.Box.OneJoinBase
import Rime.Mldsa87.Proof.ForgeTable
import Rime.Mldsa87.Proof.HashBytes.OneBase
import Rime.Mldsa87.Proof.HashBytes.WideRow
import Rime.Mldsa87.Proof.KeyGeneration.Top
import Rime.Mldsa87.Statement.LateKeys
import Rime.Mldsa87.Statement.Reductions
import Rime.Proof.LateKeys.Rows
open Common.Hop
namespace Rime.Mldsa87.Wide
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Tool.Hyb
open Rime.Bound (steps_mark made_pairLate)
theorem rowKemLate {G : Setting} {T : Signer G} (C : Whole.Coding T) (whole : Bool) (tl : Tools) (ls : Lasts) (kem : KemShape)
    {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : RowKemLate C whole w C' ld r := fun c j i => by
  have b := (kem G T c C' ld w r (fun _ => true) h).2
  refine behind C whole tl ls ((Shaped.comp' tl ls (j := 2) one_le_two (leads_mat T 2) (Shaped.comp' tl ls one_le_two (fits := fun _ => True)
    ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩
    (made_pairLate G.W.kem _ j i 2))).mono (w' := 4 * (work G w * (work G w + 2)) + 3) (by simp only [max_self]; omega)
    fun _ _ => trivial) (fun A => ?_) rfl
  rw [tl.composes, tl.composes, tl.composes]
end Rime.Mldsa87.Wide
namespace Rime.Mldsa87.MaskedForm
open Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Bound
theorem kem_late {ρ : Row} {W : World ρ.n} (weak C' ld r j i) (B : Inner ρ W) :
    cca W.kem (kemDistinguisher weak C' ld r j i B) = cca W.kem (kemDistinguisherLate weak C' ld r j i B) :=
  (Tool.Hyb.cca_late _ _ _ _ _).symm
theorem lateRows : LateRows := fun _ h _ _ _ _ f _ w whole _ r =>
  Wide.rowKemLate (Joined.code w) whole tools lasts Keygen.claims.2.2.2.2.1 (fitMasked h f) r
end Rime.Mldsa87.MaskedForm
