import Graupel.Turns.Whole.Proof.MirSignAll
import Graupel.Turns.Whole.Proof.Opening.Mirror
import Graupel.Turns.Whole.Proof.Pass.MirrorLast
import Graupel.Turns.Whole.Proof.Pass.Real
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel with tokens: the simulation for the count at a pass -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.LastMessage (Does onLeft)
open Graupel.Mirror (Makes yields_then yields_loop fixed_inl)
open Graupel.Turns.Whole.Pass (Closing Entry closings entries freed)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α : Type}
open Graupel.Proof.Two.Up (start)
namespace Ground
variable {G : Ground F Z C} {c : Config (scheme F Z)} {l : Seen E} {k : List Entry} {H : Holding F Z}
  {cl : Closings E Z C} {w : Under E Z C}

/-! ## The run of the adversary -/
theorem left_ask (x Φ) : avg (G.leftFree.host x ((c, l), k)) Φ =
    avg (G.leftGame.host x (c, l)) fun r => Φ (r.1, r.2, entries F Z c x r.1 ++ k) := by
  refine Eq.trans ?_ (congrArg (avg · _) (Up.host_on ..)).symm
  exact (congrArg (avg · Φ) ((Up.host_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem TrueShares.move (h : G.TrueShares c) (x) : ∀ r ∈ (G.leftGame.host x (c, l)).support, G.TrueShares r.2.1 := fun r m => by
  have own {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} {p : Prog Q R β} (u : Leaves P p)
      (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) : Leaves (P ·.1) (p.serve h s) := by
    induction p generalizing s with
    | ret a => exact u
    | draw q k ih => exact fun b => ih b (u b) s
    | ask x k ih => exact leaves_bind (leaves_true (h x s)) fun y _ => ih y.1 (u _) y.2
  have same := mem_fixed (Pass.hosting_secrets F Z _ _ (fun r x s _ u => own (step_secrets Z s r x) _ u) x c l) G.cells r
    ((congrArg (r ∈ PMF.support ·) (Up.host_on ..)).mp m)
  exact h.imp fun a e j => same j ▸ e j
theorem free_move (keeps : ∀ s r x, G.Keeps s r x) (d : G.Sound) (fits : (setup E Z C).Fits) (h : G.Freeing c l k H cl w)
    (x : Move (scheme F Z)) (Φ : x.Reply × (Config (scheme F Z) × Seen E) × List Entry → ℝ≥0∞) (Φ')
    (dead : ∀ r c' l' k', ¬ Apart F l' → Φ (r, (c', l'), k') = 0)
    (next : ∀ r c' l' k' H' cl' w', G.Freeing c' l' k' H' cl' w' → Φ (r, (c', l'), k') ≤ Φ' (r, H', G.low.beside (G.low.up w') cl')) :
    avg (G.leftFree.host x ((c, l), k)) Φ ≤ avg (G.rightFree.host x (H, G.low.beside (G.low.up w) cl)) Φ' := by
  refine (left_ask ..).trans_le ?_
  by_cases apart : Apart F l
  swap; · exact (move_dead apart x _ fun r c' l' u => dead r c' l' _ u).trans_le zero_le
  refine le_trans (b := avg (G.leftGame.host x (c, l)) fun r => if Began (shakeAt G.cells) r.2.1 r.2.2 ∧ G.TrueShares r.2.1 then
      Φ (r.1, r.2, entries F Z c x r.1 ++ k) else 0)
    (avg_le_avg fun r m => (if_pos ⟨h.began.move G.cells x r m, h.shares.move x r m⟩).ge) ((move_le keeps d h.rel x _
      (fun r => ⨅ cl', ⨅ _ : H.log.events ⊆ r.2.1.log.events ∧ ∀ d ∈ cl', d ∈ cl ∨ Closes H r.2.1 w.mem x r.1 d,
      Φ' (r.1, r.2.1, G.low.beside r.2.2 cl')) (fun r c' l' u => (congrArg (ite _ · 0) (dead r c' l' _ u)).trans (ite_self 0))
      fun r c' l' H' w' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun cl' ⟨sub, new⟩ => next _ _ _ _ _ _ _ ⟨h', b.1, b.2, fun e m => h'.log ▸ ?_⟩
    exact (new e m).elim (fun m => (h.entered e m).mono (h.rel.log ▸ sub) (List.subset_append_right ..)) (h.added fits apart sub)
  · refine le_of_le_of_eq ?_ (avg_under G.low.freeing (toWide F Z C) G.side x H _ Φ').symm
    exact (avg_under G.low.beneath (toWide F Z C) G.side x H _ _).trans_le
      (thinning_ge x H (fun (r : x.Reply × Holding F Z) t => Φ' (r.1, r.2, t)) _ cl)
theorem free_dead (p : Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    ∀ c l k, ¬ Apart F l → Hop.val G.leftFree.host G.leftFree.fin p ((c, l), k) = 0 := by
  induction p with
  | ret a => exact fun c l k u => (val_ret ..).trans ((free_fin a).trans (by simp [show ¬ G.WinsFree c l k a from fun v => u v.2.1]))
  | draw q f ih => exact fun c l k u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l k u)).trans (avg_const ..))
  | ask x f ih => exact fun c l k u => (val_ask ..).trans ((left_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' _ v))
theorem free_run (keeps : ∀ s r x, G.Keeps s r x) (d : G.Dealt) (fits : (setup E Z C).Fits)
    (p : Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    ∀ c l k H cl w, G.Freeing c l k H cl w → Hop.val G.leftFree.host G.leftFree.fin p ((c, l), k) ≤
      Hop.val G.rightFree.host G.rightFree.fin p (H, G.low.beside (G.low.up w) cl) := by
  induction p with
  | ret a => exact fun c l k H cl w h => (val_ret ..).trans_le ((free_last d h a).trans_eq (val_ret ..).symm)
  | draw q f ih =>
    exact fun c l k H cl w h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b c l k H cl w h).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    exact fun c l k H cl w h => (val_ask ..).trans_le ((free_move keeps d.sound fits h x _ _
      (fun r c' l' k' v => free_dead (f r) c' l' k' v) fun r c' l' k' H' cl' w' h' => ih r c' l' k' H' cl' w' h').trans_eq
        (val_ask ..).symm)

/-! ## The first step -/
variable (G)
theorem left_start (X) : avg G.leftFree.first X = avg G.leftGame.first fun y => X (y.1, y.2, []) := by
  refine (congrArg (avg · X) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (Eq.symm ?_))
  refine (congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans ?_
  exact Hyb.avg_map ..
theorem right_start (Y) : (avg G.rightEarly.first fun y => Y (y.1, y.2.1, G.low.beside y.2.2 [])) ≤ avg G.rightFree.first Y := by
  refine (first_under ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ => ?_) ((first_under ..).trans (Low.freeing_first _)).symm)
  refine le_trans (avg_le_avg fun _ _ => le_iInf₂ fun _ e => ?_) (freeing_open (Q := fun _ l => l = []) (P := fun _ => True)
    (p := (toWide F Z C).first y.1) ?_ (fun (r : Given E × Holding F Z) t => Y (r.1, r.2, t)) y.2 [] fun _ _ => rfl)
  · cases e; exact le_rfl
  have one (z) := makes_relay (E := E) (Z := Z) (C := C) (c := fun y => Open (.inr y)) (fun _ => trivial) z
  exact (one _).then fun _ => (one _).then fun _ => (one _).then fun _ _ _ => ⟨trivial, fun _ _ => trivial⟩
theorem free_start (κ a K b) {s1 : Party → Vec 5 Fq} (part : ∀ i, Z.exact → s1 i = away C i • modq κ.s.1 + zeros Z b i) :
    (G.again κ a K b).Freeing ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F Z κ.table (shares Z κ a) s1 K, ()⟩ [] []
      ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F Z κ.table ((rosters E Z C).targets.shared ((setup E Z C).whole κ.below) a).1
        (zeros Z b) K, fun _ => ⟨0, 0⟩⟩ [] (floor E Z C) :=
  ⟨G.rel_first κ a K b part, (G.late_start κ a K b part).began, ⟨a, fun _ => ⟨rfl, rfl⟩⟩, nofun⟩
/-- At each family of tables, the ideal game gives no more than the game below, unless the rows are long. -/
theorem free_worth (keeps : ∀ (G : Ground F Z C) s r x, G.Keeps s r x) (fits : (setup E Z C).Fits) (few : #C ≤ Z.f)
    (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    G.leftFree.worth A ≤ G.rightFree.worth A + avg (fixed G.low.top (start engine)) fun κ =>
      indB (decide (¬ (rosters E Z C).Short κ κ.table)) := by
  refine ((G.left_start _).trans (G.left_first _)).trans_le (le_trans ?_ (add_le_add_left ((G.right_first _).ge.trans
    (G.right_start _)) _))
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => ?_
  by_cases short : (rosters E Z C).Short κ.below κ.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => (avg_le_avg fun b _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans
      (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le
  obtain ⟨d, part⟩ := parts_shift few κ
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun K _ => (avg_shift d _).trans_le (avg_le_avg fun b _ => ?_))
  have k := free_run (keeps _) (G.again_dealt short a K b) fits (A (κ.table, fun i => if i ∈ C then
    some (dealt F Z κ.table (shares Z κ a) (parts Z κ (b + d)) K i) else none)) _ _ _ _ _ _
    (G.free_start κ a K b fun i => (part b i).1)
  have t := G.keyGen_table m
  refine le_of_eq_of_le (congrArg (fun g => Hop.val ((Pass.ideal F Z C true).fix g).host
    ((Pass.ideal F Z C true).fix g).fin _ _) (G.again_cells κ a K b).symm) (k.trans_eq ?_)
  rw [given_eq κ a K b fun i => (part b i).2]
  refine (congrArg (fun g => let M := (Low.freeingOn (rosters E Z C) (links F Z C) 0 G.stream g).under (toWide F Z C) G.side
    Hop.val M.host M.fin _ (_, ((_, _), _), (_, _), _)) (G.again_low κ a K b)).trans ?_
  exact congrArg (fun t : Table => let z := (rosters E Z C).targets.shared ((setup E Z C).whole κ.below) a
    Hop.val G.rightFree.host G.rightFree.fin (A (t, fun i => if i ∈ C then some (dealt F Z t z.1 (zeros Z b) K i) else none))
      (⟨⟨t, C.toList.map .corrupt⟩, dealt F Z t z.1 (zeros Z b) K, fun _ => ⟨0, 0⟩⟩, ((κ.below.table, (floor E Z C).mem), []),
        ((κ.below, (held E Z C, z.2), []), fun _ => .new, fun _ => none), [])) t.symm
end Ground

/-! ## One family of tables for both games -/
open Graupel.Proof.Two.Whole.Wide.Tokens.Routed Graupel.Proof.Hops.Tool.Hyb Graupel.Proof.Games in
/-- The store gives the adversary no more than the real commitments. -/
theorem streamed_free {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Two.Up.Held.Rosters S) (N C H B) :
    (streams' S false).chance ((Pass.store R N C H).run B) ≤ (Commit.real (seals C E)).chance ((Pass.shares R N C H).run B) := by
  have := left_countable (C := C) (S := S)
  refine (chance_flat ..).trans_le (le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_flat ..).ge)
  refine kept_le (V := Left.Ans S) _ Up.Tokens.Draws.dist Wide.Tokens.Routed.place same
    (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _) _ _ fun g => ?_
  let L := Pass.shares R N C H
  have e : Hop.play ((Pass.store R N C H).first ()) (Pass.store R N C H).host (Pass.store R N C H).last B =
      (Hop.play (L.first ()) L.host L.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 :=
    play_nest (L.first ()) L.host L.last serving' _ (fun r => pure r.1) B
  rw [e]
  have k := served_le g (Hop.play (L.first ()) L.host L.last B) indB (fun _ => .new) (fun _ => none) []
  refine (fixed_run g _ (fun b m => second (pure (b && decide (Rename.Matched m)))) ..).trans_le
    (le_trans ?_ (k.trans (Eq.ge ((congrArg (val _ _ · _) (Hop.via_bind ..)).trans ((val_bind ..).trans ?_)))))
  · refine (val_bind ..).trans_le (avg_le_avg fun r _ => (val_pure ..).trans_le ?_)
    show PMF.pure (r.1.1 && _) true ≤ indB r.1.1
    cases r.1.1
    exacts [by simp, PMF.coe_le_one ..]
  · exact congrArg (val _ · _ _) (funext fun r => funext fun _ => Hop.val_ret ..)
variable (F Z C)
/-- All layers over the store and its table of streams. -/
def storedFree : Game (Given E) (Moves F Z) (Forgery types) :=
  (toWide F Z C).comp ((Pass.control (rosters E Z C) (links F Z C) caps).comp
    ((Pass.store (rosters E Z C) (links F Z C) caps 0).comp (streams' (setup E Z C) true)))
theorem free_ge (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) : (storedFree F Z C).chance A ≤
    (Pass.wide (rosters E Z C) (links F Z C) caps 0).chance ((toWide F Z C).run A) := by
  rw [storedFree, chance_comp, chance_comp, chance_comp, Pass.wide, chance_comp, composes]
  exact (Hop.Moment.renames.1 ..).symm.trans_le (streamed_free ..)
def leftPartFree : Up.Part (Pass.ideal F Z C true) (stored F Z C).ν :=
  ⟨place F Z C, reading F Z C, place_inj F Z C, place_law F Z C⟩
def rightPartFree : Up.Part (storedFree F Z C) (stored F Z C).ν :=
  ⟨fun | .inl z => .inl z | .inr z => .inr (.inr z), fun | .inl _ => id | .inr _ => id,
    by rintro (a | a) (b | b) h <;> cases h <;> rfl, fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _⟩
variable {F Z C} (g : (z : Joint F Z C) → (stored F Z C).V z)
theorem free_left (κ) : (leftPartFree F Z C).pull g = (ground g κ).cells := funext fun z : Cell => by
  show reading F Z C z (g (place F Z C z)) = _
  exact congrFun (left_fix g κ) z
theorem free_fix (κ) : (storedFree F Z C).fix ((rightPartFree F Z C).pull g) = (ground g κ).rightFree := by
  refine (fix_comp (toWide F Z C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F Z C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Pass.control (rosters E Z C) (links F Z C) caps) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Pass.store (rosters E Z C) (links F Z C) caps 0))
        (funext fun z => ?_))) (funext fun e => e.elim))))
  cases z <;> rfl
omit g in
theorem _root_.Graupel.Turns.Whole.Pass.mirrors_holds : Pass.Mirrors := fun E F Z C A fit few => by
  have := countable_joint F Z C
  refine (Up.compare (leftPartFree F Z C) (rightPartFree F Z C) A A (longRows F Z C) fun g => ?_).trans
    (add_le_add (free_ge F Z C A) (ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F Z C)))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  rw [free_fix g κ, long_fix g κ]
  exact (congrArg (fun h => ((Pass.ideal F Z C true).fix h).worth A) (free_left g κ)).trans_le ((ground g κ).free_worth
    (fun G => G.keeps) (Two.Actual.fits _ _ _ E.host (Z.f + 1) Z.N C (fit.2.1.trans fit.2.2.1) fit.2.2.2 (Nat.lt_succ_of_le few)) few A)
end Graupel.Turns.Whole.Mirror
