import Common.Hops.Proof.LawVia
import Moulin.Proof.Majority.Roster.FlatTwoHost
import MoulinUnaided.Proof.Whole.Flat.Plan
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Point)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys)
open MoulinUnaided.Whole.CrsLayer (Book Tell Cell2 pledges)
open MoulinUnaided.Whole.Parts (rules)
open Common.Hop (raise)
open _root_.Common (Nothing)
variable {G : Box.Setup} {α β : Type} (g : Table G)

def Table.inner : (z : (Point (eng G) ⊕ Option Piece) ⊕ Ora) → Common.Two (Cell2 (eng G)) Ora.Ans z
  | .inl z => g (.inr z) | .inr z => g (.inl z)
theorem fixed_inner (p : Prog ((Point (eng G) ⊕ Option Piece) ⊕ Ora) (Common.Two (Cell2 (eng G)) Ora.Ans) β) :
    fixed g (raise (p.serve ((oracles (eng G) Unit).inner Ora.Ans) ())) =
      (fixed g.inner p).map (·, ()) := by
  induction p with
  | ret a => exact Eq.symm ((PMF.pure_map _ _).trans rfl)
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => rcases z with z | z <;> exact ih _
variable (l : Places) (nb : ℕ) (last : α → State G → X Bool)
def full (strict : Bool) (z : St G) : (flat l nb last strict).σ := ((z.1, z.2.1, z.2.2, none, fun _ => none, false), ())
def fullAt (x : Fin 128) (z : St G) : (line nb last x).σ := ((z.1, z.2.1, z.2.2, none, fun _ => none, false), ())
theorem fixed_beside (p : X β) : fixed g.inner ((ProtocolLayer.bound true last).beside (R := Cell2 (eng G)) p) = fixed g.ora p :=
  fixed_via (fun _ => rfl) p
theorem around_eq : (ProtocolLayer.bound true last).around = (bare G).around := funext fun x => by cases x <;> rfl
theorem host_flat (strict : Bool) (y : Ask G) (z : St G) : fixed g (raise ((flat l nb last strict).host y (full l nb last strict z))) =
    (step l g nb strict y z).map fun r => (r.1, full l nb last strict r.2) := by
  refine (congrArg (fixed g) (raise_map ..)).trans ((fixed_map ..).trans ?_)
  refine (congrArg (PMF.map _) ((fixed_inner g _).trans (congrArg (PMF.map _) ((fixed_map ..).trans
    (congrArg (PMF.map _) ((fixed_serve ..).trans (lawWith_embed (h' := cell g nb)
      (fun w : Under G => (w.1, w.2, none, fun _ => none, false)) (fun q w => ?_) _ z.2))))))).trans ?_
  · rcases q with y | ⟨j, t, _ | _⟩ | p | _ | _ | s | (b | _) | m
    iterate 3
      refine (fixed_map ..).trans ?_
      refine (congrArg (PMF.map _) (fixed_beside g last _)).trans (Eq.symm ((PMF.map_comp ..).trans ?_))
      rw [around_eq]; rfl
    all_goals exact Eq.symm ((PMF.pure_map _ _).trans rfl)
  · erw [step, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
def stepAt (x : Fin 128) (y : Ask G) (z : St G) : PMF (Reply y × St G) :=
  (lawWith (cell g nb) (CrsLayer.layer (X := Unit) (Lines.but x) DigestLayer.sidOf (fun no => (recOf no).run) nb
    pledges y z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
theorem host_line (x : Fin 128) (y : Ask G) (z : St G) : fixed g (raise ((line nb last x).host y (fullAt nb last x z))) =
    (stepAt g nb x y z).map fun r => (r.1, fullAt nb last x r.2) := by
  refine (congrArg (fixed g) (raise_map ..)).trans ((fixed_map ..).trans ?_)
  refine (congrArg (PMF.map _) ((fixed_inner g _).trans (congrArg (PMF.map _) ((fixed_map ..).trans
    (congrArg (PMF.map _) ((fixed_serve ..).trans (lawWith_embed (h' := cell g nb)
      (fun w : Under G => (w.1, w.2, none, fun _ => none, false)) (fun q w => ?_) _ z.2))))))).trans ?_
  · rcases q with y | ⟨j, t, _ | _⟩ | p | _ | _ | s | (b | _) | m
    iterate 3
      refine (fixed_map ..).trans ?_
      refine (congrArg (PMF.map _) (fixed_beside g last _)).trans (Eq.symm ((PMF.map_comp ..).trans ?_))
      rw [around_eq]; rfl
    all_goals exact Eq.symm ((PMF.pure_map _ _).trans rfl)
  · erw [stepAt, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem last_flat (strict : Bool) (a : α) (z : St G) :
    fixed g (raise ((flat l nb last strict).last a (full l nb last strict z))) true = win g last a z := by
  refine (congrArg (fun p => fixed g p true) (raise_bind ..)).trans ?_
  rw [fixed_bind]
  erw [fixed_inner, fixed_map, fixed_beside]
  erw [PMF.map_comp, PMF.bind_map]
  exact congrArg (· true) ((congrArg (PMF.bind _) (funext fun b => congrArg PMF.pure (Bool.and_true b))).trans (PMF.bind_pure _))
theorem last_line (x : Fin 128) (a : α) (z : St G) :
    fixed g (raise ((line nb last x).last a (fullAt nb last x z))) true = win g last a z := by
  refine (congrArg (fun p => fixed g p true) (raise_bind ..)).trans ?_
  rw [fixed_bind]
  erw [fixed_inner, fixed_map, fixed_beside]
  erw [PMF.map_comp, PMF.bind_map]
  exact congrArg (· true) ((congrArg (PMF.bind _) (funext fun b => congrArg PMF.pure (Bool.and_true b))).trans (PMF.bind_pure _))
end MoulinUnaided.Whole.Marking.Spot
