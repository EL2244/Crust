import Rime.Proof.Bound.Fit
import Rime.Proof.Bound.RowKey
import Rime.Proof.Bound.Statement
open Common.Hop Rime.Constants
noncomputable section
namespace Rime.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable (tl : Tools) (ls : Lasts)
include tl ls
theorem msis {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : Msis T w C' ld r := by
  have k := two_le_width G
  refine ((Shaped.comp' tl ls (by omega) (leads_dealt tl h r True) (made_msis ls T C' k (fun g a x y l => (h.work g a x y l).1) True)).mono
    (le_of_eq rfl) fun _ d => d.1).solver' tl ls (fun A => by simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]) ?_ (fun _ => k) fun _ _ => rfl
  simp only [max_self]; omega
theorem rowsOpen {ℓ : Line} {W : World ℓ.n} {C' : PieceSet (Open.setting ℓ W)} {ld} (hK : 1 ≤ ℓ.K)
    (h : Keygen.Fit (Open.signer ℓ W) C' ld (Sess.work ℓ)) (x : Choice) (r : ℕ) : RowsOpen C' ld x r := by
  have k := two_le_width (Open.setting ℓ W); have k' : 1 ≤ width (Open.setting ℓ W) := by omega
  have e : max 1 ℓ.K = ℓ.K := max_eq_right hK
  refine ⟨fun weak => ?_, ?_, msis tl ls h r, fun weak => ?_, fun j => ?_⟩
  · refine ((Shaped.comp' tl ls k' (leads_dealt tl h r True) (.comp' tl ls k' (leads_tries C' k True) (.comp' tl ls k'
      (leads_single ℓ W mark k True) (made_key ls (Core.Single.frame ℓ W (leastM ℓ) x.tries) (.claim weak) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ y => y.elim
    · simp [atop, e, Core.Single.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Shaped.comp' tl ls k' (leads_dealt tl h r True) (.comp' tl ls k' (leads_tries C' k True) (.comp' tl ls k'
      (leads_single ℓ W mark k True) (made_sis ls (Core.Single.frame ℓ W (leastM ℓ) x.tries) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ _ => rfl
    · simp [atop, e, Core.Single.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Shaped.comp' tl ls k' (leads_dealt tl h r False) (.comp' tl ls k' (leads_tries C' k False) (made_streams ℓ W weak _))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1⟩).solver' tl ls (fun A => ?_) ?_ False.elim False.elim
    · simp [atop]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
    · omega
  · refine ((Shaped.comp' tl ls k' (leads_dealt tl h r False) (.comp' tl ls k' (leads_forge C' _) (made_signer W.identity j _))).mono
      (le_of_eq ?_) fun _ d => d.1).solver' tl ls (fun A => ?_) ?_ False.elim False.elim
    · simp [atop]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
    · omega
theorem rowsMasked {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Share.work ρ)) (x : Choice) (r : ℕ) : RowsMasked C' ld x r := by
  have k := two_le_width (Masked.setting ρ W); have k' : 1 ≤ width (Masked.setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  refine ⟨fun weak => ?_, ?_, msis tl ls h r⟩
  · refine ((Shaped.comp' tl ls k' (leads_dealt tl h r True) (.comp' tl ls k' (leads_sums C' k True) (.comp' tl ls k'
      (leads_many C' k True) (made_key ls (Core.Many.frame ρ W x.tries) (.claim weak) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ y => y.elim
    · simp [atop, e, Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Shaped.comp' tl ls k' (leads_dealt tl h r True) (.comp' tl ls k' (leads_sums C' k True) (.comp' tl ls k'
      (leads_many C' k True) (made_sis ls (Core.Many.frame ρ W x.tries) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ _ => rfl
    · simp [atop, e, Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
theorem rows_of (kem : KemShape) (prf : PrfShape) : Rows :=
  ⟨fun ℓ h _ _ _ x f _ r => ⟨rowsKey tl ls kem prf (fitOpen h f) r, rowsOpen tl ls (line_sizes ℓ h).2.2.2 (fitOpen h f) x r⟩,
    fun ρ h _ _ _ x f _ r => ⟨rowsKey tl ls kem prf (fitMasked h f) r, rowsMasked tl ls (row_sizes ρ h).2.2 (fitMasked h f) x r⟩⟩
end Rime.Bound
