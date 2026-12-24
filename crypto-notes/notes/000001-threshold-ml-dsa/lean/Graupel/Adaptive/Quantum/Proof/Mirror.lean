import Graupel.Adaptive.Quantum.Proof.MirrorTop
/-! # From the real game to single attempts: from fixed tables to the games -/
noncomputable section
namespace Graupel.Falls.Mirror.Steady
open Classical Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Ground Dealt names)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool)

/-- The first step and the host of the layer on hidden keys. -/
def lowFirst : Prog (Keyed.Call Key names ⊕ Ground) Low (Wide.Public engine × Dealt × Floor E) := (Wide.Steady.keyed F T N rel).first ()
def lowHost (x : Wide.Call E) (s : Dealt × Floor E) : Prog (Keyed.Call Key names ⊕ Ground) Low (x.Reply × Dealt × Floor E) :=
  (Wide.Steady.keyed F T N rel).host x s
/-- The run of the game on single attempts, on one family of tables. -/
def rightRun (B : Wide.Caller E) : Prog Joint Joint.Ans Bool :=
  play ((fun r => (r.1.1, r.1.2, r.2)) <$> (lowFirst F T N rel).serve (under Ground.Ans keys) ())
    (Law.nest (lowHost F T N rel) (under Ground.Ans keys))
    (fun a s => (lowLast F T N rel a (s.1.1, s.1.2.1, s.1.2.2.1)).serve (under Ground.Ans keys) s.2 >>= fun r => pure r.1) B
theorem early_eq (B : Wide.Caller E) : (Wide.Steady.early F T N rel).chance B =
    (lazy Joint.law (rightRun F T N rel B) (fun _ => none) true).toReal := by
  refine (chance_comp ..).trans ?_
  rw [early_keys]
  exact (comp_on ..).trans (chance_on ..)
variable (D : Data) (κ : Dealt)
theorem fixed_reply (x : Wide.Call E) (s : Floor E) : fixed D.low (lowHost F T N rel x (κ, s)) =
    .pure ((reply F T N rel D κ (.inl x) s).1, κ, (reply F T N rel D κ (.inl x) s).2) := by
  refine (fixed_eval D.low (p := lowHost F T N rel x (κ, s)) (noDraw_keyed ..)).trans ?_
  refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl))
  exact (congrArg (fun r : x.Reply × Dealt × Floor E => r.2.1) (eval_map D.low _ _)).trans rfl
theorem right_le (G : (z : Joint) → z.Ans) (p : Prog (Wide.Call E) Wide.Call.Reply Wide.Output) (s : Floor E) :
    val (fun x s => PMF.pure (reply F T N rel (data G) κ (.inl x) s))
      (fun o s => fixed (data G).low (lowLast F T N rel o (κ, s.1, s.2.1)) true) p s ≤
    val (fun x s => fixed G (Law.nest (lowHost F T N rel) (under Ground.Ans keys) x s)) (fun a s => fixed G
      ((lowLast F T N rel a (s.1.1, s.1.2.1, s.1.2.2.1)).serve (under Ground.Ans keys) s.2 >>= fun r => pure r.1) true) p ((κ, s), ()) := by
  refine val_le_rel (fun s t => t = ((κ, s), ())) (fun o s t e => le_of_eq ?_) (fun x s t f f' e h => ?_) p s _ rfl
  · subst e
    rw [fixed_bind, fixed_right, PMF.bind_map]
    simp only [comp_def, fixed_pure, PMF.bind_pure]
  · subst e
    unfold Law.nest
    rw [fixed_map, fixed_right, fixed_reply, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
    exact h _ _ _ rfl
theorem front_eq (A : Adaptive.Adversary F T N) (fit : Fits D κ.1) (fin : Wide.Output → Floor E → ℝ≥0∞) :
    val (fun x s => PMF.pure (reply F T N rel D κ (.inl x) s)) fin ((front F T N).run A κ.1.table.toPublic) (.start, .start, 0) =
      val (right F T N rel D κ) (fun f s => fin (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) s.2)
        (A (table κ, fun _ => none)) (thinStart F T N D κ, .start, .start, 0) := by
  refine (val_aside _ (fun y s => .pure (reply F T N rel D κ y s)) ..).trans ((val_seq ..).trans ?_)
  have one (z : Query) (v : z.Ans) (s : Floor E) (h : reply F T N rel D κ (.inl (.ora z)) s = (v, s))
      (k : z.Ans → Lower E (Given E × Holding F T N)) (fin) :
      val (fun y s => PMF.pure (reply F T N rel D κ y s)) fin (wide (.ora z) >>= k) s =
        val (fun y s => PMF.pure (reply F T N rel D κ y s)) fin (k v) s := (val_ask ..).trans (by rw [avg_pure, h]; rfl)
  refine (one (.inl (.expandA _)) κ.1.table.A _ (Prod.ext fit.1.symm rfl) _ _).trans
    ((one (.inl (.halvesSk _)) κ.1.table.a _ (Prod.ext fit.2.1.symm rfl) _ _).trans
    ((one (.inl (.halvesOk _)) κ.1.table.a' _ (Prod.ext fit.2.2.symm rfl) _ _).trans ((val_ret ..).trans ?_)))
  refine (val_seq ..).trans ((val_served ..).trans ?_)
  exact congrArg (val _ · _ _) (funext fun f => funext fun s => val_ret ..)
theorem ending_eq : ending F T N rel D κ = fun f s =>
    fixed D.low (lowLast F T N rel (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) (κ, s.2.1, s.2.2.1)) true := by
  funext f s; unfold ending; rw [rightEnd_eq]
end Graupel.Falls.Mirror.Steady

namespace Graupel.Falls.Steady
open Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls.Mirror
set_option maxRecDepth 8000 in
theorem mirrors : Mirrors := fun E F T N rel A h1 h2 h3 => by
  rw [checked_chance, Mirror.Steady.early_eq, ← lazy_named]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [bind_true, bind_true]
  refine avg_le_avg fun K _ => ?_
  rw [← lazy_left K]
  refine lazy_le_at _ _ _ _ fun G hG => ?_
  obtain rfl : (data G).K = K := funext fun h => hG (.inr (.name h)) _ rfl
  rw [fixed_left, left_eq, Mirror.Steady.rightRun, play, fixed_bind, bind_true, fixed_map, fixed_right, avg_map, avg_map]
  have first : fixed (data G).low (Mirror.Steady.lowFirst F T N rel) =
      ((fixed (fun z => (data G).ground (.top z)) (Two.Up.start engine)).bind fun k => (unif (Fin (T - 1) → RQ)).map fun a =>
        (k.table.toPublic, ((k, shares T (ringElement k.x') a) : Wide.Dealt), (Wide.Memory.start : Wide.Memory E), Gate.Record.start)).map
        fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2, 0) :=
    (fixed_map ..).trans (congrArg _ ((fixed_bind ..).trans (congrArg₂ PMF.bind (fixed_route (fun _ => rfl) _) rfl)))
  rw [first, avg_map, avg_seq]
  refine avg_le_avg fun k hk => ?_
  refine le_of_le_of_eq (avg_le_avg fun a _ => ?_) (avg_map ..).symm
  refine (Mirror.Steady.run_le (G := ⟨F, T, N, rel, data G, k, shares T (ringElement k.x') a⟩) ⟨h1, h2, h3, a, rfl⟩
    (A (table (k, shares T (ringElement k.x') a), fun _ => none))).trans ?_
  rw [Mirror.Steady.ending_eq]
  refine le_of_eq_of_le (Mirror.Steady.front_eq F T N rel (data G) (k, shares T (ringElement k.x') a) A (start_fits _ k hk)
    fun o s => fixed (data G).low (lowLast F T N rel o ((k, shares T (ringElement k.x') a), s.1, s.2.1)) true).symm ?_
  exact (Mirror.Steady.right_le ..).trans (le_of_eq (fixed_run ..).symm)
end Graupel.Falls.Steady
