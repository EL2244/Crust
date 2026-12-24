import Graupel.Proof.Release.MirrorLast
import Graupel.Proof.Release.Outer
import Graupel.Proof.Top.MirTop
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up
/-! # Graupel: the simulation for the count at a true release -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Sign (Yields)
open Graupel.LastMessage (Does onLeft)
open Graupel.Release (Closing Entry closings entries freed)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type}
open Graupel.Proof.Two.Up (start)
namespace Ground
variable {G : Ground F T N C} {c : Config (scheme F T N)} {l : Seen E} {k : List Entry} {H : Holding F T N}
  {cl : Closings E T N C} {w : Under E T N C}

/-! ## The run of the adversary -/
theorem left_ask (x Φ) : avg (G.leftFree.host x ((c, l), k)) Φ =
    avg (G.leftGame.host x (c, l)) fun r => Φ (r.1, r.2, entries F T N c x r.1 ++ k) := by
  refine Eq.trans ?_ (congrArg (avg · _) (Up.host_on ..)).symm
  exact (congrArg (avg · Φ) ((Up.host_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem TrueShares.move (h : G.TrueShares c) (x) : ∀ r ∈ (G.leftGame.host x (c, l)).support, G.TrueShares r.2.1 := fun r m => by
  have same := Out.leaves_fixed G.cells (Release.Up.hosting_keeps F T N _ _ x c l) r
    ((congrArg (r ∈ PMF.support ·) (Up.host_on ..)).mp m)
  exact h.imp fun a e j => (same j).1 ▸ e j
theorem free_move (d : G.Sound) (fits : (setup E T N C).Fits) (h : G.Freeing c l k H cl w) (x : Move (scheme F T N))
    (Φ : x.Reply × (Config (scheme F T N) × Seen E) × List Entry → ℝ≥0∞) (Φ')
    (dead : ∀ r c' l' k', ¬ Apart F l' → Φ (r, (c', l'), k') = 0)
    (next : ∀ r c' l' k' H' cl' w', G.Freeing c' l' k' H' cl' w' → Φ (r, (c', l'), k') ≤ Φ' (r, H', G.low.beside (G.low.up w') cl')) :
    avg (G.leftFree.host x ((c, l), k)) Φ ≤ avg (G.rightFree.host x (H, G.low.beside (G.low.up w) cl)) Φ' := by
  refine (left_ask ..).trans_le ?_
  by_cases apart : Apart F l
  swap; · exact (move_dead apart x _ fun r c' l' u => dead r c' l' _ u).trans_le zero_le
  refine le_trans (b := avg (G.leftGame.host x (c, l)) fun r => if G.Began r.2.1 r.2.2 ∧ G.TrueShares r.2.1 then
      Φ (r.1, r.2, entries F T N c x r.1 ++ k) else 0)
    (avg_le_avg fun r m => (if_pos ⟨h.began.move x r m, h.shares.move x r m⟩).ge) ((move_le d h.rel x _ (fun r => ⨅ cl', ⨅ _ :
      H.log.events ⊆ r.2.1.log.events ∧ ∀ d ∈ cl', d ∈ cl ∨ Closes H r.2.1 w.mem x r.1 d,
      Φ' (r.1, r.2.1, G.low.beside r.2.2 cl')) (fun r c' l' u => (congrArg (ite _ · 0) (dead r c' l' _ u)).trans (ite_self 0))
      fun r c' l' H' w' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun cl' ⟨sub, new⟩ => next _ _ _ _ _ _ _ ⟨h', b.1, b.2, fun e m => h'.log ▸ ?_⟩
    exact (new e m).elim (fun m => (h.entered e m).mono (h.rel.log ▸ sub) (List.subset_append_right ..)) (h.added fits apart sub)
  · refine le_of_le_of_eq ?_ (avg_under G.low.freeing (toWide F T N C) G.side x H _ Φ').symm
    exact (avg_under G.low.beneath (toWide F T N C) G.side x H _ _).trans_le
      (thinning_ge x H (fun (r : x.Reply × Holding F T N) t => Φ' (r.1, r.2, t)) _ cl)
theorem free_dead (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    ∀ c l k, ¬ Apart F l → Hop.val G.leftFree.host G.leftFree.fin p ((c, l), k) = 0 := by
  induction p with
  | ret a => exact fun c l k u => (val_ret ..).trans ((free_fin a).trans (by simp [show ¬ G.WinsFree c l k a from fun v => u v.2.1]))
  | draw q f ih => exact fun c l k u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l k u)).trans (avg_const ..))
  | ask x f ih => exact fun c l k u => (val_ask ..).trans ((left_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' _ v))
theorem free_run (d : G.Dealt) (fits : (setup E T N C).Fits) (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    ∀ c l k H cl w, G.Freeing c l k H cl w → Hop.val G.leftFree.host G.leftFree.fin p ((c, l), k) ≤
      Hop.val G.rightFree.host G.rightFree.fin p (H, G.low.beside (G.low.up w) cl) := by
  induction p with
  | ret a => exact fun c l k H cl w h => (val_ret ..).trans_le ((free_last d h a).trans_eq (val_ret ..).symm)
  | draw q f ih =>
    exact fun c l k H cl w h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b c l k H cl w h).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    exact fun c l k H cl w h => (val_ask ..).trans_le ((free_move d.sound fits h x _ _
      (fun r c' l' k' v => free_dead (f r) c' l' k' v) fun r c' l' k' H' cl' w' h' => ih r c' l' k' H' cl' w' h').trans_eq
        (val_ask ..).symm)

/-! ## The first step -/
variable (G)
theorem left_start (X) : avg G.leftFree.first X = avg G.leftGame.first fun y => X (y.1, y.2, []) := by
  refine (congrArg (avg · X) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (Eq.symm ?_))
  refine (congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans ?_
  exact Hyb.avg_map ..
theorem right_start (Y) : (avg G.rightGame.first fun y => Y (y.1, y.2.1, G.low.beside y.2.2 [])) ≤ avg G.rightFree.first Y := by
  refine (first_under ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ => ?_) ((first_under ..).trans (Low.freeing_first _)).symm)
  refine le_trans (avg_le_avg fun _ _ => le_iInf₂ fun _ e => ?_) (freeing_open (Q := fun _ l => l = []) (P := fun _ => True)
    (p := (toWide F T N C).first y.1) ?_ (fun (r : Given E × Holding F T N) t => Y (r.1, r.2, t)) y.2 [] fun _ _ => rfl)
  · cases e; exact le_rfl
  exact (makes_relay _).then fun _ => (makes_relay _).then fun _ => (makes_relay _).then fun _ _ => ⟨trivial, fun _ _ => trivial⟩
theorem free_start (κ a K) : let G' := G.again κ a K
    G'.Freeing ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (shares T κ a) K, ()⟩ [] []
      ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table
        ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K, fun _ => ⟨0, 0⟩⟩ [] (floor E T N C) := by
  refine ⟨G.rel_first κ a K, ⟨nofun, nofun, fun _ _ _ _ _ _ _ _ _ _ _ m => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => ?_⟩, ⟨a, fun _ => ⟨rfl, rfl⟩⟩, nofun⟩
  all_goals obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
/-- At each family of tables, the ideal game gives no more than the game below, unless the rows are long. -/
theorem free_worth (fits : (setup E T N C).Fits) (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    G.leftFree.worth A ≤ G.rightFree.worth A + avg (fixed G.low.top (start engine)) fun κ =>
      indB (decide (¬ (rosters E T N C).Short κ κ.table)) := by
  refine ((G.left_start _).trans (G.left_first _)).trans_le (le_trans ?_ (add_le_add_left ((G.right_first _).ge.trans
    (G.right_start _)) _))
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => ?_
  by_cases short : (rosters E T N C).Short κ.below κ.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans
      (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun K _ => ?_)
  have d : (G.again κ a K).Dealt := ⟨fun j a b => Option.isSome_iff_exists.2 ⟨_, if_pos ⟨rfl, rfl, a, b⟩⟩, held_e.2,
    (G.again_T κ a K).symm ▸ short⟩
  have e : (fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none) = fun i => if i ∈ C then
      some (dealt (E := E) F T N κ.table ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K i) else none := by
    funext i
    split_ifs with u
    · exact congrArg (fun x : RQ => some (dealt F T N κ.table (fun _ => x) K i)) (if_pos u).symm
    · rfl
  have k := free_run d fits (A (κ.table, fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none))
    _ _ _ _ _ _ (G.free_start κ a K)
  have t := G.keyGen_table m
  refine le_of_eq_of_le (congrArg (fun g => Hop.val ((Release.ideal F T N C true).fix g).host
    ((Release.ideal F T N C true).fix g).fin _ _) (G.again_cells κ a K).symm) (k.trans_eq ?_)
  rw [e]
  refine (congrArg (fun g => let M := (Low.freeingOn (rosters E T N C) (links F T N C) 0 G.stream g).under (toWide F T N C) G.side
    Hop.val M.host M.fin _ (_, ((_, _), _), (_, _), _)) (G.again_low κ a K)).trans ?_
  exact congrArg (fun t : Table => let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    Hop.val G.rightFree.host G.rightFree.fin (A (t, fun i => if i ∈ C then some (dealt F T N t z.1 K i) else none))
      (⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩, ((κ.below.table, (floor E T N C).mem), []),
        ((κ.below, (held E T N C, z.2), []), fun _ => .new, fun _ => none), [])) t.symm
end Ground

/-! ## One family of tables for both games -/
open Graupel.Proof.Two.Whole.Routed Graupel.Proof.Hops.Tool.Hyb Graupel.Proof.Games in
/-- The store gives the adversary no more than the real commitments. -/
theorem streamed_free {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Two.Up.Held.Rosters S) (N C H B) :
    (streams' S false).chance ((Release.store R N C H).run B) ≤ (Commit.real (seals C E)).chance ((Release.shares R N C H).run B) := by
  have := left_countable (C := C) (S := S)
  refine (chance_flat ..).trans_le (le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_flat ..).ge)
  refine kept_le (V := Left.Ans S) _ Up.Draws.dist Routed.place same
    (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _) _ _ fun g => ?_
  let L := Release.shares R N C H
  have e : play ((Release.store R N C H).first ()) (Release.store R N C H).host (Release.store R N C H).last B =
      (play (L.first ()) L.host L.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 :=
    play_nest (L.first ()) L.host L.last serving' _ (fun r => pure r.1) B
  rw [e]
  have k := served_le g (play (L.first ()) L.host L.last B) indB (fun _ => .new) (fun _ => none) []
  refine (fixed_run g _ (fun b m => second (pure (b && decide (Rename.Matched m)))) ..).trans_le
    (le_trans ?_ (k.trans (Eq.ge ((congrArg (val _ _ · _) (Hop.via_bind ..)).trans ((val_bind ..).trans ?_)))))
  · refine (val_bind ..).trans_le (avg_le_avg fun r _ => (val_pure ..).trans_le ?_)
    show PMF.pure (r.1.1 && _) true ≤ indB r.1.1
    cases r.1.1
    exacts [by simp, PMF.coe_le_one ..]
  · exact congrArg (val _ · _ _) (funext fun r => funext fun _ => Hop.val_ret ..)
variable (F T N C)
/-- All layers over the store and its table of streams. -/
def storedFree : Game (Given E) (Moves F T N) (Forgery types) :=
  (toWide F T N C).comp ((Release.control (rosters E T N C) (links F T N C) caps).comp
    ((Release.store (rosters E T N C) (links F T N C) caps 0).comp (streams' (setup E T N C) true)))
theorem free_ge (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) : (storedFree F T N C).chance A ≤
    (Release.wide (rosters E T N C) (links F T N C) caps 0).chance ((toWide F T N C).run A) := by
  rw [storedFree, chance_comp, chance_comp, chance_comp, Release.wide, chance_comp, composes]
  exact (Moment.renames.1 ..).symm.trans_le (streamed_free ..)
def leftPartFree : Up.Part (Release.ideal F T N C true) (stored F T N C).ν :=
  ⟨place F T N C, reading F T N C, place_inj F T N C, place_law F T N C⟩
def rightPartFree : Up.Part (storedFree F T N C) (stored F T N C).ν := ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
variable {F T N C} (g : (z : Joint F T N C) → (stored F T N C).V z)
theorem free_left (κ) : (leftPartFree F T N C).pull g = (ground g κ).cells := funext fun z => by
  show reading F T N C z (g (place F T N C z)) = _
  exact congrFun (left_fix g κ) z
theorem free_fix (κ) : (storedFree F T N C).fix ((rightPartFree F T N C).pull g) = (ground g κ).rightFree := by
  refine (fix_comp (toWide F T N C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F T N C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Release.control (rosters E T N C) (links F T N C) caps) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Release.store (rosters E T N C) (links F T N C) caps 0))
        (funext fun z => ?_))) (funext fun e => e.elim))))
  cases z <;> rfl
end Graupel.Mirror
namespace Graupel.Release
open Graupel.Mirror Common
theorem mirrors : Mirrors := fun E F T N C A tn most few => by
  have := countable_joint F T N C
  refine (Up.compare (leftPartFree F T N C) (rightPartFree F T N C) A A (longRows F T N C) fun g => ?_).trans
    (add_le_add (free_ge F T N C A) (ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F T N C)))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  rw [free_fix g κ, long_fix g κ]
  exact (congrArg (fun h => ((ideal F T N C true).fix h).worth A) (free_left g κ)).trans_le
    ((ground g κ).free_worth (Two.Actual.fits _ _ _ E.host T N C tn most few) A)
end Graupel.Release
