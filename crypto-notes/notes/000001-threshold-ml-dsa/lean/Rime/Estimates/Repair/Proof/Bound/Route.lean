import Rime.Estimates.Proof.Bound.Route
import Rime.Estimates.Proof.Bound.RowBase
import Rime.Estimates.Repair.Proof.OverSpec
import Rime.Estimates.Repair.Proof.Statement.Terms
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Function Shared.Games Common Rime.Estimates.Repair.Keygen
structure Route.Holds (p : Route) : Prop where
  key : Keygen.Bound p.S
  grows : Grows p.S
  two : ∀ G, 2 ≤ p.width G
  shape : ∀ G (T : Signer G) C' ld w r, Keygen.Fit T C' ld w → let L := p.S.toDealt T C' ld r
    Nonempty L.σ ∧ ∃ ans Inv, L.Reads Call.isOra Dealt.Call.isOra (fun s => p.data T C' ld s.2.2) ans (max · (p.width G)) ∧
      (∀ s, Inv s → p.fits ld (p.data T C' ld s.2.2)) ∧ L.Steps Call.isOra (Sum.elim Dealt.Call.isOra fun _ => true) Inv (p.own G w) ∧
      L.Steps Call.isOra (onBelow Dealt.Call.isOra) Inv (w + 1) ∧ L.Steps Call.isOra (onBelow (!Dealt.Call.isOra ·)) Inv 1 ∧
      CodedIf p.codes Call.isOra Dealt.Call.isOra ans (p.width G)
  flat : ∀ G (T : Signer G) C' ld r, Flat T.law → Flat (p.S.toDealt T C' ld r).ν
export Rime.Estimates.Bound (even flat_laws flat_none flat_use)
variable {G : Setting} {T : Signer G}
export Rime.Estimates.Bound (flat_name flat_deal)
theorem flat_pt : Flat (Point.law (G := G)) := fun u => by
  cases u <;> first | exact flat_name _ | exact flat_deal _ | exact even fun _ => rfl | (rename_i x; cases x <;> exact even fun _ => rfl)
theorem flat_spot : Flat (Moves.Spot.law (G := G)) := fun u => by
  cases u
  case mend h gid x => cases x <;> exact even fun _ => rfl
  case fresh k x => cases x <;> exact even fun _ => rfl
  all_goals exact even fun _ => rfl
theorem flat_box : Flat (Still.Keygen.Cell.law (G := G)) := fun u => by
  cases u
  case seed i x => cases x <;> exact even fun _ => rfl
  case hid st x => cases st <;> exact even fun _ => rfl
  all_goals first | exact flat_name _ | exact flat_deal _ | exact flat_use _ | exact even fun _ => rfl
theorem flat_low (h : Flat T.law) : Flat (laws (Ora.law (T := T)) (Still.Keygen.Cell.law (G := G))) := flat_laws
  (fun | .h x => flat_pt x | .a _ => (even fun _ => rfl) | .s x => h x | .f _ => even fun _ => rfl) flat_box
def KeyCoded : Prop := ∀ G (T : Signer G) (ld : Party G), Hop.Coded Call.isOra Dealt.Call.isOra (readsOf (T := T) ld) (width G)
theorem tested_holds (key : Keygen.Claims) (coded : KeyCoded) : Route.Holds tested := by
  refine ⟨key.1, key.2.1, fun _ => le_max_left .., fun G T C' ld w r f => ?_,
    fun _ _ _ _ _ h => flat_laws flat_spot (flat_laws (flat_none _) (flat_low h))⟩
  obtain ⟨a, Inv, b, c, d, e⟩ := key.2.2.1 G T C' ld w r f
  exact ⟨⟨(⟨fun _ => none, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩,
    ⟨fun _ => none, none, [], [], [], none, none, [], fun _ => T.empty, []⟩,
    Still.Keygen.Data.box T ⟨0, 0, 0, none, none, [], none, none⟩, fun _ => (G.W.identity.gen 0).1)⟩, _, Inv, a, b, c, d, e,
    coded_if (coded G T ld)⟩
end Rime.Estimates.Repair.Bound
