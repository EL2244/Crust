import Rime.Mldsa87.Masked.Proof.Bound.Fit
import Rime.Mldsa87.Masked.Proof.Bound.RowKey
import Rime.Mldsa87.Masked.Statement
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
variable (tl : Tools) (ls : Hop.Lasts)
include tl ls
theorem msis {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : Msis T w C' ld r := by
  have k := two_le_width G
  refine ((Made.comp tl ls (by omega) (leads_dealt tl h r True) (made_msis ls T C' k (fun g a x y l => (h.work g a x y l).1) True)).mono
    (le_of_eq rfl) fun _ d => d.1).solver tl ls (fun A => by simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]) ?_ (fun _ => k) fun _ _ => rfl
  simp only [max_self]; omega
theorem rowsMasked {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Share.work ρ)) (x : Choice) (r : ℕ) : RowsMasked C' ld x r := by
  have k := two_le_width (Masked.setting ρ W); have k' : 1 ≤ width (Masked.setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  refine ⟨fun weak => ?_, ?_, msis tl ls h r⟩
  · refine ((Made.comp tl ls k' (leads_dealt tl h r True) (.comp tl ls k' (leads_sums C' k True) (.comp tl ls k'
      (leads_many C' k True) (made_key ls (Core.Many.frame ρ W x.tries) (.claim weak) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver tl ls (fun A => ?_) ?_ (fun _ => k) fun _ y => y.elim
    · simp [atop, e, Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Made.comp tl ls k' (leads_dealt tl h r True) (.comp tl ls k' (leads_sums C' k True) (.comp tl ls k'
      (leads_many C' k True) (made_sis ls (Core.Many.frame ρ W x.tries) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver tl ls (fun A => ?_) ?_ (fun _ => k) fun _ _ => rfl
    · simp [atop, e, Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
theorem rows_of (kem : KemShape) (prf : PrfShape) : Rows := fun ρ h _ _ _ x f _ r =>
  ⟨rowsKey tl ls kem prf (fitMasked h f) r, rowsMasked tl ls (row_sizes ρ h).2.2 (fitMasked h f) x r⟩
end Rime.Mldsa87.MaskedForm.Bound
