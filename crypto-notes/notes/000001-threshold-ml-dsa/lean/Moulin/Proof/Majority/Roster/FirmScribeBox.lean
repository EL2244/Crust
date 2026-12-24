import Moulin.Proof.Majority.Roster.FirmScribeReal
open Moulin.Proof.FirmUp MoulinUnaided.Whole.CheckKeys
noncomputable section
namespace Moulin.Proof.Taken.Firm.Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open MoulinUnaided.Join hiding serve_call
open Moulin.Engine (M Top draws)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.SeedLayer (pulled)
open Moulin.Proof.FirmUp (Book Plea verdict noting)
open MoulinUnaided.Whole.CheckLayer (Low Reading up)
open Moulin.Proof.Real.Firm (adds)
open Moulin.Proof.Real.Firm.Scribe hiding Tied View
open Common (Nothing)
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {α ι Y : Type} (pads : Bool) (last : α → State G → Book → X Bool)
variable (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y)

theorem map_swap {A σ τ : Type} (y : Y) (π : τ → σ) {p : X (A × σ)} {q : X (A × τ)} (e : p = (fun r => (r.1, π r.2)) <$> q) :
    (fun r => (r.1, y, r.2)) <$> p = (fun r : A × Y × τ => (r.1, r.2.1, π r.2.2)) <$> (fun r => (r.1, y, r.2)) <$> q := by
  rw [e, Functor.map_map, Functor.map_map]
theorem pulled_init {β} (last' : β → State G → X Bool) : (pulled (bound pads last') ring k).init =
    (fun y : _ × Y × Post G × Book => (y.1, y.2.1, y.2.2.1)) <$> (pulled (booked pads last) ring k).init :=
  bind_onto (draws k) fun _ => rfl
theorem pulled_answer {β} (last' : β → State G → X Bool) (x) (z : Y × Post G × Book) :
    (pulled (bound pads last') ring k).answer x (z.1, z.2.1) =
      (fun r : _ × Y × Post G × Book => (r.1, r.2.1, r.2.2.1)) <$> (pulled (booked pads last) ring k).answer x z :=
  map_swap z.1 Prod.fst (answer_fst pads last last' (x.1, x.2.map (ring z.1 · |>.1)) z.2)
theorem pulled_look (z) : (pulled (booked pads last) ring k).answer looks z = pure (see z.2, z) := rfl
theorem pulled_fits (x z) (h : Fits (z.1.2, z.2)) : Sure (fun r => Fits (r.2.1.2, r.2.2))
    (Real.Firm.Scribe.both (lk := looks) (pulled (booked pads last) ring k).answer (fun z => see z.2) noted x z) :=
  .map (.map (booked_fits pads last (x.1, x.2.map (ring z.1.1 · |>.1)) (z.1.2, z.2) h))
theorem pulled_starts : Sure (fun y => Fits (y.2.2, Notes.empty)) (pulled (booked pads last) ring k).init :=
  .any fun _ => init_fits pads last
theorem boxed_eq (b B) : (pulled (booked pads (FirmUp.verdict b)) ring k).ideal.chance B =
    (pulled (bound pads (judged b)) ring k).ideal.chance (scribed looks noted .empty B) :=
  chance_eq (Q := Ask G × Option ι) (R := fun x => MoulinUnaided.Whole.CheckLayer.Reply x.1) (σ := Y × Post G) (τ := Y × Post G × Book) (lk := looks)
    (see := fun z => see z.2) (note := noted) (f := (pulled (booked pads (FirmUp.verdict b)) ring k).init)
    (f' := (pulled (bound pads (judged b)) ring k).init) (h := (pulled (booked pads (FirmUp.verdict b)) ring k).answer)
    (h' := (pulled (bound pads (judged b)) ring k).answer) (π := fun z => (z.1, z.2.1)) (list := (·.2.2))
    (get := (·.2.2.2.2.w.1)) (J := fun z => Fits (z.1.2, z.2)) (pulled_init pads (FirmUp.verdict b) ring k (judged b))
    (pulled_answer pads (FirmUp.verdict b) ring k (judged b)) (pulled_look pads (FirmUp.verdict b) ring k) (pulled_fits pads (FirmUp.verdict b) ring k)
    (pulled_starts pads (FirmUp.verdict b) ring k) (fun _ j => j.book) b B
end Moulin.Proof.Taken.Firm.Scribe
