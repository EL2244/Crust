import Moulin.Proof.Engine.EndLaw
import Moulin.Proof.Majority.Roster.LoneChainLaw
import MoulinUnaided.Proof.Shared.RarePlan
import MoulinUnaided.Proof.Shared.RunBase
open _root_.Common Common.Hop Shared.Gauss Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab lazyT lazyT_map)
open Common.Hop (val)
open _root_.Common (odds Layer Nothing)
open Shared.Gauss.Tool.Hyb (tab nil avg_map avg_bind' val_ret val_pure val_draw val_ask val_bind val_bind' val_map val_sample val_aside)
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open MoulinUnaided.Whole.Relaxed (keeping)
open Moulin.Engine.Maj.Com (val_below val_table under val_under avg_under)
open MoulinUnaided.Whole.SeedLayer (Taking start avg_start)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.KeyStore.Chain (val_embed pure_both)
variable {G : Setup} {F : Face G} {α β κ Z : Type} {V : Z → Type} {D : Finset (Fin 256)}

theorem val_raise (ν : (z : Z) → PMF (V z)) (q : Prog (Empty ⊕ Z) (Two Nothing V) β) (g : β → Unit × Tab V → ℝ≥0∞) (T : Tab V) :
    val (Maj.Com.beside nil ν) g q ((), T) = avg (lazyT ν (raise q) T) fun r => g r.1 ((), r.2) := by
  induction q generalizing T with
  | ret a => exact (Tool.Hyb.val_ret ..).trans (avg_pure ((a, T) : β × Tab V) fun r => g r.1 ((), r.2)).symm
  | draw p k ih => exact (Tool.Hyb.val_draw ..).trans ((congrArg _ (funext fun b => ih b T)).trans (avg_bind' ..).symm)
  | ask y k ih =>
    rcases y with e | z
    · exact e.elim
    rw [Tool.Hyb.val_ask, Maj.Com.beside, Tool.Hyb.both, Tool.Hyb.avg_map, show raise (.ask (.inr z) k) = .ask z fun v => raise (k v) from rfl]
    cases e : T z with
    | some v => simp [lazyT_ask_some _ e, tab, e, avg_pure, ih]
    | none => simp [lazyT_ask_none _ e, tab, e, avg_bind', Tool.Hyb.avg_map, ih]
theorem val_lower (ν : (z : Z) → PMF (V z)) (p : Prog Z V β) (g : β → Unit × Tab V → ℝ≥0∞) (T : Tab V) :
    val (Maj.Com.beside nil ν) g (lower p) ((), T) = avg (lazyT ν p T) fun r => g r.1 ((), r.2) := by
  rw [val_raise, raise_lower]
variable (K : Taking F α) (keys : Slot G → ComKeys G)
def lowH (y : (Named F D).Q) (z : K.σ × Tab K.V) : PMF ((Named F D).R y × K.σ × Tab K.V) :=
  (lazyT K.ν (K.answer (y.1, y.2.map keys) z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
def hubH (y : (coordinator (Named F D)).Q) (z : (K.σ × Option Coin) × Tab K.V) : PMF ((coordinator (Named F D)).R y × (K.σ × Option Coin) × Tab K.V) :=
  (lazyT K.ν ((closed D K keys).answer y z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
def floorOn (k : κ → M (Store D G)) : Layer (Store D G × F.I) (Named F D).R Bool κ Nothing Bool :=
  let L := boxedOn D K k
  ⟨L.σ, L.Z, L.V, L.ν, L.first, L.host, fun b _ => pure b⟩
theorem floor_eq (k : κ → M (Store D G)) (B : Store D G × F.I → Prog (Named F D).Q (Named F D).R Bool) (i : κ) :
    ENNReal.ofReal (odds ((floorOn K k).run B i)) = avg (distM 0 (k i)) fun s => start K fun j w T =>
      val (lowH K fun n => (s.ring n).1) (fun b _ => indB b) (B (s, j)) (w, T) := by
  rw [Tool.Hyb.odds_val, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (Tool.Hyb.val_le_one _ _ (fun _ _ => Tool.Hyb.ind_le _) _ _))]
  refine (val_aside ..).trans ((val_bind ..).trans ((val_lower ..).trans ((avg_start K (k i)
    (fun s j w => pure ((s, j), s, w)) _).trans ?_)))
  refine congrArg _ (funext fun s => congrArg _ (funext fun j => funext fun w => funext fun T => ?_))
  refine (avg_pure _ _).trans ((val_bind ..).trans ?_)
  simp only [floorOn, val_pure]
  refine (val_under (Maj.Com.beside nil K.ν) (boxedOn D K k).host (fun b _ => indB b) (B (s, j)) (s, w) ((), T)).trans ?_
  refine val_embed (fun z : K.σ × Tab K.V => ((s, z.1), (), z.2)) (fun x t g => (avg_under ..).trans ((val_lower ..).trans ?_)) _ _ (w, T)
  rw [lowH, Tool.Hyb.avg_map]
  exact (congrArg (avg · _) (lazyT_map ..)).trans (Tool.Hyb.avg_map ..)
theorem keeping_eq (B : Store D G × F.I → Prog (coordinator (Named F D)).Q (coordinator (Named F D)).R Bool) (i w T) :
    val (lowH K keys) (fun b _ => indB b) ((keeping (Named F D) Bool).run B i) (w, T) =
      val (hubH K keys) (fun b _ => indB b) (B i) ((w, none), T) := by
  refine (val_aside ..).trans ((val_bind _ _ ((B i).serve (keeping (Named F D) Bool).host none) _ _).trans ?_)
  simp only [keeping, val_pure]
  refine (val_under (Maj.Com.beside (lowH K keys) (keeping (Named F D) Bool).ν) (keeping (Named F D) Bool).host (fun b _ => indB b) (B i) none
    ((w, T), fun _ => none)).trans ?_
  refine val_embed (fun z : (K.σ × Option Coin) × Tab K.V => (z.1.2, (z.1.1, z.2), fun _ => none))
    (fun x t g => (avg_under ..).trans ?_) _ _ ((w, none), T)
  rw [hubH, Tool.Hyb.avg_map]
  rcases x with x | _ | c
  · refine (val_map ..).trans ((val_below ..).trans ?_)
    rw [lowH, Tool.Hyb.avg_map]
    exact Eq.symm ((congrArg (avg · _) (lazyT_map ..)).trans (Tool.Hyb.avg_map ..))
  · exact pure_both rfl
  · exact pure_both rfl
theorem val_boxing (p : Mid (coordinator (Named F D)) β) (ν : (z : Empty) → PMF (Nothing z)) (g z T) :
    val (Maj.Com.beside (hubH K keys) ν) g (inIdeal p) (z, T) =
      avg (lawU 0 (Toss.up (closed D K keys)) p z) fun r => g r.1 (r.2, T) := by
  induction p generalizing z with
  | ret b => exact pure_both rfl
  | coin n k ih => exact (Tool.Hyb.val_draw ..).trans ((congrArg _ (funext fun i => ih i z)).trans (avg_bind' ..).symm)
  | ask x k ih =>
    have e : lawU 0 (Toss.up (closed D K keys)) (.ask x k) z = (distM 0 (around (Toss.up (closed D K keys)) x z)).bind
      fun r => lawU 0 (Toss.up (closed D K keys)) (k r.1) r.2 := lawM_bind _ _ _
    rw [e, avg_bind']
    refine (val_bind' ..).trans ?_
    cases x with
    | base y => exact (val_below ..).trans (congrArg₂ avg (Bridge.lawM_ofLaw 0 _).symm (funext fun r => ih _ _))
    | draw exact l =>
      refine (val_sample ..).trans (Eq.trans (congrArg _ (funext fun r => ih _ _)) (Eq.symm ?_))
      exact (congrArg (avg · _) ((lawM_map _ _ _).trans (congrArg _ (Bridge.lawM_draw exact l)))).trans (Tool.Hyb.avg_map ..)
    | enter v n =>
      refine (val_pure ..).trans ((ih _ _).trans (Eq.symm ?_))
      exact (congrArg (avg · _) ((Bridge.lawM_ofLaw 0 _).trans (PMF.pure_map _ _))).trans (avg_pure ..)
theorem lawU_string {E : Face G} {N : Setup} (U : Upper E) (u : U.σ) :
    lawU 0 U (crs : Mid E (Crs N)) u = (distM 0 crs).map (·, u) :=
  (End.lawM_serve _ (fun _ _ => rfl) _ _).trans ((End.Has.string u).trans (by rw [End.lawM_string]))
attribute [local irreducible] crs trapdoors in
theorem avg_first {E : Face G} (ν : Naming G) (U : Upper E) (u : U.σ) (f : Crs ν.N → Trapdoor ν.N → β) (g : β × U.σ → ℝ≥0∞) :
    avg (lawU 0 U (crs >>= fun s => trapdoors ν >>= fun π => pure (f s π)) u) g =
      avg (distM 0 crs) fun y => avg (plantLaw ν.N) fun π => g (f y π, u) := by
  rw [lawU_bind, lawU_string, avg_bind', Tool.Hyb.avg_map]
  refine congrArg _ (funext fun y => ?_)
  rw [lawU_bind, lawU_planting, avg_bind', Tool.Hyb.avg_map]
  exact congrArg _ (funext fun π => avg_pure ..)
variable (ρ : Rules G) (E : β → (Moulin.Engine.Task G → Crs G) → Moulin.Engine.World G → Prop)
def testing : Layer ((Store D G × F.I) × Crs (naming D G).N) (Move.Reply (F := coordinator (Named F D))) β (Store D G × F.I)
    (coordinator (Named F D)).R Bool :=
  let L := Engine.Shared.simulator (F := coordinator (Named F D)) (α := β) (naming D G) ρ
  ⟨L.σ, L.Z, L.V, L.ν, L.first, L.host, fun a t => pure (decide (E a ((naming D G).str t.1.1) t.2))⟩
theorem ind_decide (P : Prop) : indB (decide P) = if P then 1 else 0 := by by_cases h : P <;> simp [h, indB]
attribute [local irreducible] crs trapdoors Engine.Shared.answer in
theorem testing_eq (B) (s : Store D G) (j : F.I) (z) :
    val (hubH K fun n => (s.ring n).1) (fun b _ => indB b) ((testing ρ E).run B (s, j)) z =
      avg (distM 0 crs) fun y => avg (plantLaw (naming D G).N) fun π => val (run K ρ (s, Crs.withTrapdoor y π) π)
        (fun a t => if E a (strs (s, Crs.withTrapdoor y π)) t.1 then 1 else 0) (B ((s, j), Crs.withTrapdoor y π)) (.empty, z) := by
  refine (val_aside ..).trans ((val_bind ..).trans ((val_boxing ..).trans ((avg_first ..).trans ?_)))
  refine congrArg _ (funext fun y => congrArg _ (funext fun π => (val_bind ..).trans ?_))
  simp only [testing, val_pure, ind_decide]
  let L := Engine.Shared.simulator (F := coordinator (Named F D)) (α := β) (naming D G) ρ
  refine (val_under (Maj.Com.beside (hubH K fun n => (s.ring n).1) L.ν) L.host
    (fun a t => if E a ((naming D G).str t.1.1.1) t.1.2 then 1 else 0) _ _ _).trans ?_
  refine val_embed (fun t : Ground K => (((Crs.withTrapdoor y π, π), t.1), t.2, fun _ => none))
    (fun x t g => (avg_under ..).trans ((val_boxing ..).trans ?_)) _ _ (.empty, z)
  rw [lawU_map, Tool.Hyb.avg_map, run, Tool.Hyb.avg_map]
  rfl
end MoulinUnaided.Whole.CrsLayer.Fourth
