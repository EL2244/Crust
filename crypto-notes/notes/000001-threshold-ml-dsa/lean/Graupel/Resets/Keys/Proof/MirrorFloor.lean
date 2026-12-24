import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Resets.Keys.Proof.MirrorLate
/-! # Graupel under copies, after influenced keys: the game on single attempts at fixed tables -/
noncomputable section
namespace Graupel.Resets.After.Mirror
open Classical Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Adaptive.After (rest lawWith_widen)
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law)
open Graupel.Falls.Mirror (go go_map lawWith_go fixed_route)
open Graupel.Proof.Up (Fix beside)
open Graupel.Resets.Mirror (Data Scene Joint Joint.Ans Joint.law data gating avg_blind fixed_gating)
open Graupel.Resets.Wide (Dealt Memory Handed)
open Graupel.Tamper (above)
open scoped ENNReal
variable {I Q α σ : Type} {R : Q → Type} {E : Evaluator}
attribute [local irreducible] Short Tamper.Change.passes

/-! ## Code over the games on the gate -/
/-- Code that calls the gate and the tables. -/
abbrev Gated := Prog (Shifted.Call ⊕ Table') (Two Shifted.Call.Reply Table'.Ans)
section
variable (f : Gated (I × σ)) (h : (x : Q) → σ → Gated (R x × σ)) (l : α → σ → Gated Bool) (B : I → Prog Q R α)
/-- Its run over the game with no test, on the one family of tables. -/
def joint : Prog Joint Joint.Ans Bool :=
  play ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve (under Table'.Ans gating) .start) (Law.nest h (under Table'.Ans gating))
    (fun o s => (l o s.1).serve (under Table'.Ans gating) s.2 >>= fun r => pure r.1) B
/-- The record of the gate changes no reply. -/
theorem le_joint (G : (z : Joint) → z.Ans) : (Fix.on (data G).low f h l).worth B ≤ fixed G (joint f h l B) true := by
  rw [joint, play, fixed_bind, bind_true, fixed_map, avg_map]
  refine avg_blind (fixed_gating G) _ _ fun y t => ?_
  refine le_of_le_of_eq ?_ (fixed_run G (Law.nest h (under Table'.Ans gating))
    (fun o s => (l o s.1).serve (under Table'.Ans gating) s.2 >>= fun r => pure r.1) (B y.1) (y.2, t)).symm
  refine val_le_rel (fun s t => s = t.1) ?_ ?_ _ _ _ rfl
  · rintro o _ ⟨s, t⟩ rfl
    refine le_of_le_of_eq ?_ ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..)).symm
    refine (avg_true _).symm.trans_le (avg_blind (fixed_gating G) _ _ fun b _ => le_of_eq ?_)
    rw [fixed_pure, ← avg_true, avg_pure]
  · rintro x _ ⟨s, t⟩ φ φ' rfl u
    unfold Law.nest
    rw [fixed_map, avg_map]
    exact avg_blind (fixed_gating G) _ _ fun r _ => u _ _ _ rfl
end

/-! ## The layer on the gate -/
variable (S : Source) (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count) (D : Data)
/-- The states of the layer before and after the change. -/
abbrev Low (E : Evaluator) := Bool × Dealt × Memory E × Unit ⊕ Bool × Digest × Dealt × Memory E × Unit
def lowFirst : Gated (Handed × Low E) := (gated S F T N C k.late).first ()
def lowHost (x) (s : Low E) : Gated (Asked S E x × Low E) := (gated S F T N C k.late).host x s
def lowLast (o : Wide.Output) (s : Low E) : Gated Bool := (gated S F T N C k.late).last o s
theorem loose_eq (B : Asker S E) : Shifted.loose.chance ((gated S F T N C k.late).run B) =
    (lazy Joint.law (joint (lowFirst S F T N C k) (lowHost S F T N C k) (lowLast S F T N C k) B) (fun _ => none) true).toReal := by
  have e : Shifted.loose = Game.on Shifted.Cell.law (pure ((), .start)) gating fun b _ => pure b := by
    unfold Shifted.loose Shifted.tabled Hop.box
    congr 1
    funext b s; simp
  rw [e]
  exact (comp_on ..).trans (chance_on ..)
/-- The layer at fixed tables, and its states before and after the change. -/
abbrev floor : Fix Handed (Asked S E) Wide.Output := .on D.low (lowFirst S F T N C k) (lowHost S F T N C k) (lowLast S F T N C k)
def before (b : Bool) (κ : Dealt) : Low E := .inl (b, κ, .start, ())
def after (b : Bool) (h : Digest) (κ : Dealt) (m : Memory E) : Low E := .inr (b, h, κ, m, ())
theorem floor_first : (floor S F T N C k D).first =
    (Resets.Mirror.dealer T D).map fun κ => ((blank (κ.handed C).1, (κ.handed C).2), before false κ) :=
  (fixed_map ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ (Resets.Mirror.right_first F T N C D k.late)))).trans
    ((PMF.map_comp ..).trans (PMF.map_comp ..)))
theorem floor_oracle (b κ z) : (floor S F T N C k D).host (.inl (.inl (.ora z))) (before b κ) = .pure (D.oracle z, before b κ) := by
  cases z <;> rfl
theorem floor_choice (κ c) : (floor S F T N C k D).host (.inr c) (before false κ) =
    (S.draw c (above κ.keys)).bind fun y => .pure (some y.1, before true { κ with keys := put κ.keys y }) := rfl
theorem floor_change (κ d) : (floor S F T N C k D).host (.inl (.inr d)) (before true κ) =
    .pure ((), after (d.passes κ.keys) (handle F T N d (d.table (.above κ.keys.table))) (moved C d κ) .start) := rfl
theorem floor_after (b h κ x m) : (floor S F T N C k D).host (.inl (.inl x)) (after b h κ m) =
    (PMF.pure ((scene F C h T N k D κ).ask x m)).map fun r => (r.1, after b h κ r.2) := by
  refine (fixed_map ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans (congrArg _
    (fixed_eval _ ((Wide.quiet_plain ..).serve _ x _))))))).trans ?_)
  exact (congrArg _ ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..))).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..)))
theorem floor_end (h κ f m) : (floor S F T N C k D).fin (if weight f.2.h ≤ 55 then some f else none) (after true h κ m) =
    indB ((scene F C h T N k D κ).rightEnd f m) := by
  unfold Scene.rightEnd
  generalize (if weight f.2.h ≤ 55 then some f else none : Wide.Output) = o
  refine (congrArg (· true) (fixed_eval D.low (Resets.Mirror.noDraw_gatedLast (named F h) T N C k.late o (κ, m, ())))).trans ?_
  rw [← avg_true, avg_pure]

/-! ## The layer front after the change -/
theorem front_late (e : (z : Empty) → Common.Nothing z) (h κ) {b : Bool} (pass : Short (above κ.keys) → b) (p l m) :
    let G := scene F C h T N k D κ
    val (fun x s => .pure (G.right x s)) (fun f s => if Short (above κ.keys) then indB (G.rightEnd f s.2) else 0) p (l, m) ≤
      rest (σ := (Digest × Table) × List (Thin E)) (beside e (floor S F T N C k D).host) (floor S F T N C k D).fin
        (fun x g => ((fun r => (r.1, g.1, r.2)) <$> fronting (named F g.1.1) T N C g.1.2 x g.2).via Adaptive.After.widen)
        (fun f _ => pure (if weight f.2.h ≤ 55 then some f else none)) p ((h, G.P.T), l) (after b h κ m) := by
  intro G
  refine val_le_rel (fun s t => t = (((h, G.P.T), s.1), after b h κ s.2)) ?_ ?_ p _ _ rfl
  · rintro f s _ rfl
    split_ifs with c
    · rw [pass c]; exact ((val_ret ..).trans (floor_end S F T N C k D h κ f s.2)).ge
    · exact zero_le
  · rintro x s _ φ φ' rfl u
    have b : beside e (fun x m => PMF.pure (G.ask x m)) = fun y m => .pure (G.below y m) := by
      funext y m; rcases y with x | z; exacts [rfl, z.elim]
    have v := lawWith_go G.below (noDraw_map (fun r => (r.1, (h, G.P.T), r.2)) (Resets.Mirror.noDraw_fronting G.F T N C G.P.T x s.1)) s.2
    rw [go_map, ← b] at v
    refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (PMF.map _ p) φ') ((lawWith_widen _ (floor_after S F T N C k D _ h κ) e _ s.2).trans
      ((congrArg _ v).trans (PMF.pure_map ..)))).trans ((avg_map ..).trans (avg_pure ..))).symm
    exact (avg_pure ..).trans_le (u _ _ _ rfl)
end Graupel.Resets.After.Mirror
