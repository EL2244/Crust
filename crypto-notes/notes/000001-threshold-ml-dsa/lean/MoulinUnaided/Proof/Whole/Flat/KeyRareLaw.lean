import MoulinUnaided.Proof.Shared.RareLaw
import MoulinUnaided.Proof.Whole.Flat.KeyMissPlan
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg Tab)
open Common.Hop (val)
open _root_.Common (Layer)
open Shared.Gauss.Tool.Hyb (avg_comm avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample val_aside)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.Relaxed (keeping)
open Moulin.Engine.Maj.Com (val_call val_below val_table val_left val_under avg_under)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.KeyStore.Chain (join join_none tab_left tab_right pure_both)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf)
variable {G : Setup} {F : Face G} {α κ : Type} {D : Finset (Fin 256)} (name : Digest G → Piece) (K : Taking F α) (ρ : Rules G)
  (k : Supply D G) (π : Trapdoor (naming D G).N)
attribute [local irreducible] crs trapdoors Engine.Shared.answer CrsLayer.layer

variable (gate : ℕ → ℕ) (A : F.I → Prog (Act (upper F)) Reply α) (E : Told G α)
def telling : Layer F.I (Reply (F := upper F)) α ((Store D G × F.I) × Crs (naming D G).N) (Move.Reply (F := coordinator (Named F D)))
    (α × Book G (Slot G)) :=
  let L := plain (F := F) (α := α) D name gate ρ.nb
  ⟨L.σ, L.Z, L.V, L.ν, L.first, L.host, fun a t => pure (a, t.2.1)⟩
theorem telling_eq (i w T) : val (run K ρ k π) (fun u t => if E u.1 u.2 (strs k) t.1 then 1 else 0)
      ((telling name ρ gate).run A ((k.1, i), k.2)) (.empty, (w, none), T) =
    val (plainH name K ρ k π) (fun r z => if E r.1 r.2 (strs k) z.1.1.1 then 1 else 0)
      ((A i).serve (CrsLayer.layer (X := Store D G) D name gate ρ.nb pledges) .empty) (first K k w T, fun _ => none) := by
  let L := plain (F := F) (α := α) D name gate ρ.nb
  refine (val_aside ..).trans ((val_bind _ _ ((A i).serve L.host _) _ _).trans ?_)
  have stack (B : Prog (Act (upper F)) Reply α) (u S t) : val (belowH K ρ k π) (fun r t => val (belowH K ρ k π)
      (fun (u : α × Book G (Slot G)) t => if E u.1 u.2 (strs k) t.1.1 then 1 else 0) (pure (r.1, r.2.2.1)) t) (B.serve L.host (k, u, S)) t =
      val (Maj.Com.under (belowH K ρ k π) (plainT name k)) (fun r z => if E r.1 r.2 (strs k) z.2.1.1 then 1 else 0)
        (B.serve (CrsLayer.layer (X := Store D G) D name gate ρ.nb pledges) u) (S, t) := by
    induction B generalizing u S t with
    | ret a => exact (Shared.Gauss.Tool.Hyb.val_ret ..).trans ((val_pure ..).trans (Eq.symm (Shared.Gauss.Tool.Hyb.val_ret ..)))
    | draw p f ih => exact (Shared.Gauss.Tool.Hyb.val_draw ..).trans ((congrArg _ (funext fun b => ih b u S t)).trans (Shared.Gauss.Tool.Hyb.val_draw ..).symm)
    | ask x f ih =>
      refine (val_bind' ..).trans (Eq.trans ?_ (val_bind' _ _ (CrsLayer.layer (X := Store D G) D name gate ρ.nb pledges x u) _ (S, t)).symm)
      rw [show L.host x (k, u, S) = _ from plain_host x (k, u, S), ← val_under]
      exact (val_map ..).trans (congrArg (val (belowH K ρ k π) · _ t) (funext fun r => funext fun t => ih _ _ _ t))
  refine (stack ..).trans ?_
  have e := (serve_like (name := name) (gate := gate) (nb := ρ.nb) (μ := pledges) (A i) .empty).embed (gather K)
    (plain_step name K ρ k π) (fun r z => if E r.1 r.2 (strs k) z.2.1.1 then (1 : ℝ≥0∞) else 0) (first K k w T, fun _ => none)
  simp only [gather, first, join_none] at e
  exact e
theorem told_eq (s : κ → M (Store D G)) : ({ bottom D name gate K ρ (fun _ _ _ => False) s with
      last := fun a t => pure (decide (E a t.1.2.1 ((naming D G).str t.2.1.1.1) t.2.1.2)) } : Layer _ _ α κ Nothing Bool) =
    (telling name ρ gate).comp ((testing ρ fun u : α × Book G (Slot G) => E u.1 u.2).comp ((keeping (Named F D) Bool).comp (floorOn K s))) := by
  have e1 := comp_relast (keeping (Named F D) α) (boxedOn D K s) (fun (b : Bool) _ => pure b) fun b _ => pure b
  have e2 := comp_relast (Engine.Shared.simulator (F := coordinator (Named F D)) (α := α) (naming D G) ρ) ((keeping (Named F D) α).comp (boxedOn D K s))
    (fun (u : α × Book G (Slot G)) t => pure (decide (E u.1 u.2 ((naming D G).str t.1.1) t.2))) fun b _ => pure b
  have e3 := comp_relast (plain (F := F) (α := α) D name gate ρ.nb) ((Engine.Shared.simulator (F := coordinator (Named F D)) (α := α) (naming D G) ρ).comp
    ((keeping (Named F D) α).comp (boxedOn D K s))) (fun (a : α) t => pure (a, t.2.1))
    fun u t => pure (decide (E u.1 u.2 ((naming D G).str t.1.1.1) t.1.2))
  refine Eq.symm (Eq.trans ?_ e3)
  refine congrArg (telling name ρ gate).comp (Eq.trans ?_ e2)
  exact congrArg (testing ρ fun u : α × Book G (Slot G) => E u.1 u.2).comp e1
theorem lawsTold : LawsTold := fun G F α D name gate K ρ A E => by
  rw [Game.chance, told_eq, tools.composes, tools.composes, tools.composes, floor_eq, deals, avg_bind']
  refine congrArg _ (funext fun s => ?_)
  refine (congrArg (start K) (funext fun j => funext fun w => funext fun T =>
    (keeping_eq K _ _ _ w T).trans (testing_eq K ρ (fun u : α × Book G (Slot G) => E u.1 u.2) _ s j _))).trans ?_
  rw [avg_bind']
  refine (avg_comm (lazyT K.ν K.init fun _ => none) ..).trans (congrArg _ (funext fun y => ?_))
  rw [Shared.Gauss.Tool.Hyb.avg_map]
  refine (avg_comm (lazyT K.ν K.init fun _ => none) ..).trans (congrArg _ (funext fun π => ?_))
  exact congrArg _ (funext fun z => telling_eq name K ρ (s, Crs.withTrapdoor y π) π gate A E _ _ _)
end MoulinUnaided.Whole.CrsLayer.Fourth
