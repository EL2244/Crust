import Rime.BoundSessions.Proof.Bound.Row
import Rime.BoundSessions.Proof.Bound.RowSide
import Rime.BoundSessions.Proof.ExpandA.Row
import Rime.BoundSessions.Proof.HashBytes.Row
import Rime.BoundSessions.Proof.Sessions.Fit
import Rime.BoundSessions.Proof.Sessions.Row
import Rime.BoundSessions.Statement.Inner
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice Fit atop even flat_none flat_use leads_many made_key made_sis row_sizes two_le_width)
export Common.Hop (Shaped Shaped.comp')
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (atop of)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
open Rime.BoundSessions.Bound
variable {ρ : Row} {W : World ρ.n}
variable (tl : Tools) (ls : Hop.Lasts) (led : Led) {C' : PieceSet (Masked.setting ρ W)} {ld : Fin ρ.n} (hK : 1 ≤ ρ.K)
  (h : Keygen.Fit (Sg ρ W) C' ld (Share.work ρ)) (x : Choice) (r : ℕ)
include tl ls led
section
include hK h
theorem Bound.rowsMasked : RowsMasked C' ld x r := by
  have k := two_le_width (Masked.setting ρ W); have k' : 1 ≤ width (Masked.setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  have X := led ρ W _ True k'
  refine ⟨fun weak => ?_, ?_, msis tl ls h r⟩
  · refine ((Shaped.comp' tl ls k' (leads_dealt tl h r True) (.comp' tl ls k' X (.comp' tl ls k' (leads_sums C' k True) (.comp' tl ls k'
      (leads_many C' k True) (made_key ls (Core.Many.frame ρ W x.tries) (.claim weak) k True))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.1, d.2.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ y => y.elim
    · simp [atop, e, Core.Many.frame]; ring
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Shaped.comp' tl ls k' (leads_dealt tl h r True) (.comp' tl ls k' X (.comp' tl ls k' (leads_sums C' k True) (.comp' tl ls k'
      (leads_many C' k True) (made_sis ls (Core.Many.frame ρ W x.tries) k True))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.1, d.2.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ _ => rfl
    · simp [atop, e, Core.Many.frame]; ring
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
theorem Wide.rowsMasked : RowsMasked C' ld x r := by
  have k := two_le_width (Masked.setting ρ W); have k' : 1 ≤ width (Masked.setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  have X := led ρ W _ True k'
  refine ⟨fun weak => ?_, ?_, Wide.msis tl ls h r⟩
  · refine ((Shaped.comp' tl ls k' (Wide.leads_planted tl h r True) (.comp' tl ls k' X (.comp' tl ls k' (leads_sums C' k True)
      (.comp' tl ls k' (leads_many C' k True) (made_key ls (Core.Many.frame ρ W x.tries) (.claim weak) k True))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.1, d.2.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ y => y.elim
    · simp [Rime.Wide.atop, e, Core.Many.frame]; ring
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Shaped.comp' tl ls k' (Wide.leads_planted tl h r True) (.comp' tl ls k' X (.comp' tl ls k' (leads_sums C' k True)
      (.comp' tl ls k' (leads_many C' k True) (made_sis ls (Core.Many.frame ρ W x.tries) k True))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.1, d.2.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ _ => rfl
    · simp [Rime.Wide.atop, e, Core.Many.frame]; ring
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
end
theorem Bound.rows_of (kem : KemShape) (prf : PrfShape) : Rows := fun ρ h _ _ _ x f _ r =>
  ⟨rowsKey tl ls kem prf (fit h f) r, rowsMasked tl ls led (row_sizes ρ h).2.2 (fit h f) x r⟩
theorem Wide.rows_of (kem : KemShape) (prf : PrfShape) : Wide.Rows := fun ρ h _ _ _ x f _ =>
  ⟨Wide.forger tl ls (fit h f), fun r =>
    ⟨Wide.rowsKey tl ls kem prf (fit h f) r, rowsMasked tl ls led (row_sizes ρ h).2.2 (fit h f) x r⟩⟩
omit led in
theorem Whole.row : Whole.Row := fun _ hl _ _ _ _ f _ => Whole.forger tl ls (fit hl f)
omit ls led in
theorem Bound.sides_of (kem : KemShape) (prf : PrfShape) : Sides := fun ρ h W C' ld _ f _ r =>
  ⟨asksKey tl kem prf (fit h f) r, flatKey (flat_points ρ W) C' ld r, fun z => flat_use z.2.2,
    fun | .s x => flat_points ρ W x | .f _ | .tok _ | .pad .. | .mk .. => even fun _ => rfl, flat_none _⟩
end Rime.BoundSessions
