import Rime.Estimates.Repair.Proof.Bound.Fit
import Rime.Estimates.Repair.Proof.Bound.RowKey
import Rime.Estimates.Repair.Proof.Bound.RowLead
import Rime.Estimates.Repair.Proof.Statement
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
variable (tl : Tools) (ls : Hop.Lasts) {p : Route} (hp : p.Holds)
include tl ls hp
theorem msis {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : Msis p T w C' ld r := by
  have k := hp.two G
  refine ((Made.comp tl ls (by omega) (leads_dealt hp h r) (made_msis ls T C' k fun g a x y l => (h.work g a x y l).1)).mono
    (le_of_eq rfl) fun _ d => d.1).solver tl (fun A => by simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]) ?_ fun _ => k
  simp only [max_self]; omega
theorem rowsFlags (sh : Shapes) {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Rest.Share.work ρ)) (x : Choice) (r : ℕ) : RowsFlags p C' ld x r := by
  have k := hp.two (Masked.setting ρ W); have k' : 1 ≤ p.width (Masked.setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  refine ⟨fun weak => ?_, ?_, msis tl ls hp h r⟩
  · refine ((Made.comp tl ls k' (leads_dealt hp h r) (.comp tl ls k' (leads_shown sh C' k) (.comp tl ls k' (leads_sums C' k)
      (.comp tl ls k' (leads_many sh C' k) (made_grid ls sh (Rest.Core.Many.frame ρ W x.tries) (.claim weak) k))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.1, d.2.2.2.2⟩).solver tl (fun A => ?_) ?_ fun _ => k
    · simp [atop, e, Rest.Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Made.comp tl ls k' (leads_dealt hp h r) (.comp tl ls k' (leads_shown sh C' k) (.comp tl ls k' (leads_sums C' k)
      (.comp tl ls k' (leads_many sh C' k) (made_sis ls sh (Rest.Core.Many.frame ρ W x.tries) k))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.1, d.2.2.2.2⟩).solver tl (fun A => ?_) ?_ fun _ => k
    · simp [atop, e, Rest.Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
theorem rows_of (sh : Shapes) (euf : Shell.EufShape) (last : Moves.LastShape) (kem : KemShape) (prf : PrfShape) : Rows p :=
  fun ρ h _ _ _ x f _ r => ⟨rowsKey tl ls euf last kem prf (fitFlags h f) r, rowsFlags tl ls hp sh (row_sizes ρ h).2.2 (fitFlags h f) x r⟩
end Rime.Estimates.Repair.Bound
