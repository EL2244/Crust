import Rime.Estimates.Proof.Bound.Names
import Rime.Estimates.Repair.Proof.Bound.Row
import Rime.Estimates.Repair.Proof.Bound.RowSide
import Rime.Estimates.Repair.Proof.Guarded.Join
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound (Leads Made)
omit [Caps] in
theorem leads_lax {G : Setting} {T : Signer G} {L : Type} {e : L} {st} {j : ℕ} {adds : Prop} {ok : Clause} :
    Leads (toLax T L e st) Dealt.Call.isOra Dealt.Call.isOra (fun _ => ()) (fun _ => True) id 0 1 j adds ok := by
  refine ⟨_, fun _ => True, reads_lax, steps_lax _ 0 fun x h => (congrArg Bool.toNat (eq_false_of_ne_true h)).le,
    steps_lax _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, fun _ => ⟨fun H _ code _ => ⟨fun z => z.elim, fun _ z => z.elim,
      fun _ x h => .inl ⟨lax x, back x, (lax_isOra x).trans h, rfl, fun r => by cases x <;> rfl⟩⟩, fun y hy => ?_⟩⟩
  cases y with
  | s x => exact ⟨.s x, rfl, rfl⟩
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
variable {p : Route} (hp : p.Holds) (sh : Shapes)
include hp sh
theorem rowsFlags (tl : Tools) (ls : Lasts) {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Rest.Share.work ρ)) (x : Choice) (r : ℕ) : RowsFlags p C' x ld r := by
  have k := hp.two (Masked.setting ρ W); have k' : 1 ≤ p.width (Masked.setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  have Y : Leads (laxFlags ρ W) _ _ _ _ _ _ _ (p.width (Masked.setting ρ W)) True p.codes := leads_lax
  refine ⟨fun weak => ?_, ?_, msis tl ls hp h r⟩
  · refine ((Made.comp tl ls k' (leads_dealt hp h r) (.comp tl ls k' Y (.comp tl ls k' (leads_shown sh C' k) (.comp tl ls k'
      (leads_sums C' k) (.comp tl ls k' (leads_many sh C' k) (made_grid ls sh (Rest.Core.Many.frame ρ W x.tries) (.claim weak) k)))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.2.1, d.2.2.2.2.2⟩).solver tl (fun A => ?_) ?_ fun _ => k
    · simp [atop, e, Rest.Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Made.comp tl ls k' (leads_dealt hp h r) (.comp tl ls k' Y (.comp tl ls k' (leads_shown sh C' k) (.comp tl ls k'
      (leads_sums C' k) (.comp tl ls k' (leads_many sh C' k) (made_sis ls sh (Rest.Core.Many.frame ρ W x.tries) k)))))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.2.1, d.2.2.2.2.2⟩).solver tl (fun A => ?_) ?_ fun _ => k
    · simp [atop, e, Rest.Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
theorem through (H : Layers) (ls : Lasts) (euf : Shell.EufShape) (last : Moves.LastShape) (kem : KemShape) (prf : PrfShape) :
    Through p :=
  ⟨bound H hp, counted_of H hp, quantum_of H hp, host,
    fun ρ h _ _ _ x f _ r => ⟨rowsKey H.tools ls euf last kem prf (fit_strict h f) r,
      rowsFlags hp sh H.tools ls (row_sizes ρ h).2.2 (fit_strict h f) x r⟩, Bound.names,
    fun ρ h W C' ld x f ok r => ⟨asksKey H.tools euf last kem prf (fit_strict h f) r,
      flatKey (T := Masked.signer ρ W) hp (flat_masked ρ W) C' ld r, flat_none _,
      (sides_of H.tools hp euf last kem prf ρ h W C' ld x f ok r).2.2⟩⟩
end Rime.Estimates.Repair.Strict
