import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Proof.Packed.FlowTail
noncomputable section
namespace MoulinMajority.Packed.Frame
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} (t : Task G) (i : Party G) {β : Type} (K : PreCommit G β) (y : Course)

def to17 : PreCommit G β := .send (listSent i t.parties (echo t i) (gate t y i)) fun _ l =>
  (fit G.point t.parties (deg t) fun j => cut (24, 0) (l j)).elim .fail fun p =>
    (fit G.point t.signers t.f fun j => skip (24, 0) (l j)).elim .fail fun w =>
      require (∑ s ∈ range t.slots, y.σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 * quad (curve (deg t) p (slotAt s)) 8) +
        quad (w 0) 0 * quad (w 0) 8 = quad (w 0) 16) >>= fun _ => K
def to16 : PreCommit G β := .send (listSent i t.dealers.toFinset ∅ fun o => narrow (ch t (vals t i o) true 24, 0)) fun _ l =>
  (fit G.point t.dealers.toFinset t.f l).elim .fail fun c =>
    require (∀ e ∈ Icc 1 (plan t).k2, (wide (c 0)).1 ≠ (e : Check.Kp)) >>= fun _ => to17 t i K { y with r₂ := (wide (c 0)).1 }
def to15 : PreCommit G β := .send (sumSent t i 15 (16 * (plan t).fourth.len - 16) fun o => field4 t y (vals t i o) i) fun r _ =>
  to16 t i K { y with τ₄ := fun e => quad r.sum (8 * e) }
def to14 : PreCommit G β := .send (listSent i t.dealers.toFinset ∅ fun o => narrow (ch t (vals t i o) true 16, 0)) fun _ l =>
  (fit G.point t.dealers.toFinset t.f l).elim .fail fun c => to15 t i K { y with r₁ := (wide (c 0)).1 }
def to13 : PreCommit G β := .send (sumSent t i 13 (16 * (plan t).second.len - 16) fun o => field2 t y (vals t i o) i) fun r _ =>
  to14 t i K { y with τ₂ := fun e => quad r.sum (8 * e) }
def to12 : PreCommit G β := .send (listSent i t.dealers.toFinset ∅ fun o => cat (8, 0) (narrow (ch t (vals t i o) true 0, 0))
    (narrow (ch t (vals t i o) true 8, (wide (skip (0, 2816 * t.candidates + 16) (points t i o true))).2))) fun _ l =>
  (fit G.point t.dealers.toFinset t.f l).elim .fail fun c =>
    require (quad (c 0) 8 ≠ 0) >>= fun _ => to13 t i K { y with r₀ := wide (c 0), σ := quad (c 0) 8 }

theorem check_to : (check t i y.l y.l' >>= fun _ => K) = to12 t i K y := by
  simp only [check, openCoin, listing, foldRound, PartySteps.st_map_eq, PartySteps.st_bind_assoc, st_flight_bind, st_pure_bind, st_fitted_bind,
    fly_bind, elim_bind]
  rfl

theorem bind_done_unit : ∀ x : PreCommit G Unit, (x >>= fun _ => (.done () : PreCommit G Unit)) = x
  | .done () => rfl
  | .fail => rfl
  | .send m k => by
    show PartySteps.send m (fun r l => (k r l).bind fun _ => .done ()) = _
    congr 1; funext r l; exact bind_done_unit (k r l)
  | .ask x _ => nomatch x

theorem check_eq_to (l : List SlotRelation) (l' : List OpenedRelation) :
    check t i l l' = to12 t i (.done ()) ⟨l, l', 0, 0, 0, 0, 0, 0⟩ := by
  rw [← check_to t i (.done ()) ⟨l, l', 0, 0, 0, 0, 0, 0⟩]
  exact (bind_done_unit _).symm
end MoulinMajority.Packed.Frame
