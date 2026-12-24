import MoulinHelped.Proof.Packed.FlowTail
import MoulinHelped.Witness.PackedControls.GameFitPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinHelped.Packed.Frame (locking fly_bind elim_bind ite_bind keptOf keptOf_eq)
variable {G : Setup} (t : Task G) (i : Party G)

variable (K : PreCommit G (PrepResult G)) (y : Course)
def from17G : PreCommit G (PrepResult G) := .send (listSent i t.parties (echo t i) (gateG t y i)) fun _ l =>
  (fit G.point t.parties (deg t) fun j => cut (24, 0) (l j)).elim .fail fun p =>
    (fit G.point t.holders t.f fun j => skip (24, 0) (l j)).elim .fail fun w =>
      require (∑ s ∈ range t.slots, y.σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 * quad (curve (deg t) p (slotAt s)) 8) +
        quad (w 0) 0 * quad (w 0) 8 = quad (w 0) 16) >>= fun _ => K
def from16G : PreCommit G (PrepResult G) := .send (listSent i t.dealers.toFinset ∅ fun o => narrow (ch t (vals t i o) true 24, 0)) fun _ l =>
  (fit G.point t.dealers.toFinset t.f l).elim .fail fun c =>
    require (∀ e ∈ Icc 1 (plan t).k2, (wide (c 0)).1 ≠ (e : Check.Kp)) >>= fun _ => from17G t i K { y with r₂ := (wide (c 0)).1 }
def from15G : PreCommit G (PrepResult G) := .send (sumSent t i 15 (16 * (plan t).fourth.len - 16) fun o => field4 t y (vals t i o) i) fun r _ =>
  from16G t i K { y with τ₄ := fun e => quad r.sum (8 * e) }
def from14G : PreCommit G (PrepResult G) := .send (listSent i t.dealers.toFinset ∅ fun o => narrow (ch t (vals t i o) true 16, 0)) fun _ l =>
  (fit G.point t.dealers.toFinset t.f l).elim .fail fun c => from15G t i K { y with r₁ := (wide (c 0)).1 }
def from13G : PreCommit G (PrepResult G) := .send (sumSent t i 13 (16 * (plan t).second.len - 16) fun o => field2 t y (vals t i o) i) fun r _ =>
  from14G t i K { y with τ₂ := fun e => quad r.sum (8 * e) }
def from12G : PreCommit G (PrepResult G) := .send (listSent i t.dealers.toFinset ∅ fun o => cat (8, 0) (narrow (ch t (vals t i o) true 0, 0))
    (narrow (ch t (vals t i o) true 8, (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (points t i o true))).2))) fun _ l =>
  (fit G.point t.dealers.toFinset t.f l).elim .fail fun c =>
    require (quad (c 0) 8 ≠ 0) >>= fun _ => from13G t i K { y with r₀ := wide (c 0), σ := quad (c 0) 8 }
theorem checkG_eq : (checkG t i false y.l y.l' >>= fun _ => K) = from12G t i K y := by
  simp only [checkG, openCoin, listing, foldRound, PartySteps.st_map_eq, PartySteps.st_bind_assoc, st_flight_bind, st_pure_bind, st_fitted_bind,
    fly_bind, elim_bind]
  rfl

def closingG (r : Broadcast G) (x : (ℕ → Option Coins) × List SlotRelation × Vals) : PreCommit G (PrepResult G) :=
  checkG t i false x.2.1 ((crossRelations t r).zipIdx.map fun y => (y.1, (x.2.2 y.2).1)) >>= fun _ => locking t i (keptOf t r x.1 x.2.2)
def from3G : PreCommit G (PrepResult G) := .send
  { echo := echo t i, body := fun o => { covered := covered t i {} 3 (showsAt t {} 3) o, toCoordinator := t.plan.roundingMessage t i o } } fun r _ =>
  require (#r.audited = t.audits ∧ r.audited ⊆ range t.candidates) >>= fun _ =>
    openings t i r (program t) 4 (checkedAt t (fun _ => r) 3) 0 >>= closingG t i r
theorem engineG_eq : engineG t i false true =
    .send { body := fun o => { deal := fun b => entry t i o b, toCoordinator := toldCovers t i o } } fun _ _ => from3G t i := rfl
variable (γ : ℕ → Broadcast G)
def tailG (m : ℕ) : PreCommit G (PrepResult G) := let K := locking t i (ended t γ); let y := course t γ
  if m = 0 then .send {} fun _ _ => engineG t i false true else if m = 1 then engineG t i false true else if m = 2 then from3G t i
  else if m < 11 then openings t i (γ 3) (prog t (m - 3)) (m + 1) ((List.range' 3 (m - 2)).flatMap (checkedAt t γ))
    (if 7 ≤ m then (γ 7).sum else 0) >>= closingG t i (γ 3)
  else if m = 11 then from12G t i K y else if m = 12 then from13G t i K y else if m = 13 then from14G t i K y
  else if m = 14 then from15G t i K y else if m = 15 then from16G t i K y else if m = 16 then from17G t i K y
  else if m = 17 then K else if i ∈ t.holders then .done (ended t γ) else .fail
theorem tailG_show {m : ℕ} (h : 3 ≤ m) (h' : m < 11) : tailG t i γ m = (openings t i (γ 3) (prog t (m - 3)) (m + 1)
    ((List.range' 3 (m - 2)).flatMap (checkedAt t γ)) (if 7 ≤ m then (γ 7).sum else 0) >>= closingG t i (γ 3)) :=
  (if_neg (by omega)).trans <| (if_neg (by omega)).trans <| (if_neg (by omega)).trans (if_pos h')
theorem tailG_high {m : ℕ} (h : 18 ≤ m) : tailG t i γ m = if i ∈ t.holders then .done (ended t γ) else .fail := by
  unfold tailG
  iterate 11 refine (if_neg (by omega)).trans ?_
  rfl
def StepsG (m : ℕ) : Prop := ∃ k, tailG t i γ m = .send (sentAtG t γ i (m + 1)) k ∧
  k (γ (m + 1)) (γ (m + 1)).list = if Test t γ (m + 1) then tailG t i γ (m + 1) else .fail
end MoulinHelped.Packed.Ablation.Game.Fit
