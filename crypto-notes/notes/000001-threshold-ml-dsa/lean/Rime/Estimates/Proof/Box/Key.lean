import Common.Hops.Proof.LawVal
import Common.OracleGames.Proof.ReprogramWhole
import Rime.Estimates.Proof.Box.End
import Rime.Estimates.Proof.Box.OneJoinBase
import Rime.Estimates.Proof.Box.Whole
open Common Common.Hop Common.Reprogram Rime.Constants
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {β : Type}
def init (rho : Key) (A : Mat) (star : Vec 6 Fq → Vec 6 Fq) : State := ⟨rho, A, none, star, none, false, [], fun _ => none⟩
theorem fixed_sample {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (q : PMF α) (f : α → Prog Z V β) :
    fixed g (sample q >>= f) = q.bind fun a => fixed g (f a) := rfl
attribute [local irreducible] Piece.hinted Piece.blind Piece.toHints Grid.secret Grid.widths stockKey
variable (F : Frame)
def verdictLaw (m : Mode) (w : Win) (A : Mat) (t : Vec 6 Fq) (p : Key → Prog (Call F.t) Call.Reply (Bytes × Bytes)) : PMF Bool :=
  (unif Key).bind fun rho => lazy (fun _ => unif Out) (run F m (ending w) (p rho) (init rho A fun _ => t)) fun _ => none
theorem box_law (T : Tools) {κ I : Type} (q : PMF κ) (i : Key → Mat → κ → I) (t : Mat → κ → Vec 6 Fq) (m w)
    (B : I → Prog (Call F.t) Call.Reply (Bytes × Bytes)) : (Game.on (fun _ : Bytes => unif Out)
      (sample (unif (Key × Mat × Table)) >>= fun x => sample q >>= fun k =>
        pure (i x.1 x.2.1 k, (init x.1 x.2.1 fun _ => t x.2.1 k).on (some x.2.2))) (answer F m) (ending w)).chance B =
    (((unif Mat).bind fun A => q.bind fun k => verdictLaw F m w A (t A k) fun rho => B (i rho A k)) true).toReal := by
  rw [chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  refine Eq.trans (b := (unif (Key × Mat × Table)).bind fun x => q.bind fun k => lazy (fun _ => unif Out)
    (run F m (ending w) (B (i x.1 x.2.1 k)) ((init x.1 x.2.1 fun _ => t x.2.1 k).on (some x.2.2))) fun _ => none) rfl ?_
  rw [Reprogram.unif_prod]
  refine Eq.trans (congrArg _ (funext fun rho => Reprogram.unif_prod _)) ((PMF.bind_comm ..).trans ?_)
  refine congrArg _ (funext fun A => ?_)
  dsimp only
  refine Eq.trans (congrArg _ (funext fun rho => PMF.bind_comm ..)) ((PMF.bind_comm ..).trans ?_)
  refine congrArg _ (funext fun k => congrArg _ (funext fun rho => Eq.trans ?_ (whole T _).symm))
  exact congrArg _ (funext fun g => congrArg (lazy _ · _)
    (run_on (some g) F m _ (fun o s g => ending_on g w o s) (B (i rho A k)) (init rho A fun _ => t A k)))
theorem ideal_eq (T : Tools) (φ : Figures) (m w) (B : Caller F.t) : (ideal F φ false m w).chance B =
    (((unif Mat).bind fun A => (unif (Vec 6 Fq)).bind fun t => verdictLaw F m w A t fun rho => B (rho, A)) true).toReal :=
  box_law F T _ (fun rho A _ => (rho, A)) (fun _ t => t) m w B
theorem hinted_eq (T : Tools) (φ : Figures) (m w) (B : Reader F.t) : (hinted F φ false m w).chance B =
    (((unif Mat).bind fun A => (Piece.hinted F.dist F.hints).bind fun x =>
      verdictLaw F m w A (Common.image A x.2) fun rho => B ((rho, A), x.1)) true).toReal :=
  box_law F T (Piece.hinted F.dist F.hints) (fun rho A x => ((rho, A), x.1)) (fun A x => Common.image A x.2) m w B
theorem toGrid_law (w) (B : Reader F.t) (i : Grid.Instance) : fixed (fun _ => ()) ((toGrid F w).run B i) =
    (Piece.toHints F.dist F.hints i).bind fun x => verdictLaw F (.loop .kept) w i.1 x.2 fun rho => B ((rho, i.1), x.1) := by
  rw [Layer.run, fixed_aside]
  refine (lazy_draw ..).trans (congrArg _ (funext fun x => (lazy_draw ..).trans (congrArg _ (funext fun rho => congrArg (lazy _ · _) ?_))))
  change raise ((B ((rho, i.1), x.1)).serve (toGrid F w).host (init rho i.1 fun _ => x.2) >>= fun r => (toGrid F w).last r.1 r.2) = _
  refine (raise_bind ..).trans (congrArg₂ _ ((raise_serve ..).trans ?_) (funext fun r => raise_lower _))
  exact congrArg (Prog.serve · _ _) (funext fun x => funext fun s => raise_lower _)
theorem verdictLaw_blind (m w A t) (B : Reader F.t) : (verdictLaw F m w A t fun rho => blind F B (rho, A)) =
    (Piece.blind F.dist F.hints).bind fun y => verdictLaw F m w A t fun rho => B ((rho, A), y) :=
  PMF.bind_comm (unif Key) (Piece.blind F.dist F.hints) fun rho y =>
    lazy (fun _ => unif Out) (run F m (ending w) (B ((rho, A), y)) (init rho A fun _ => t)) fun _ => none
theorem gm_congr (d l) {D D' : Grid.Instance → Closed Bool} (h : ∀ x, fixed (fun _ => ()) (D x) = fixed (fun _ => ()) (D' x)) :
    Piece.problem d l D = Piece.problem d l D' := by
  cases d <;> simp only [Piece.problem, Grid.gm, mlweAt, odds, fixed_sample, h]
theorem keys (T : Tools) : Keys := fun F φ B fit w => by
  have one (p : PMF Bool) : fixed (fun _ => ()) (sample p : Closed Bool) = p := PMF.bind_pure p
  have h := fit.2.2.2.2 fun x => sample (verdictLaw F (.loop .kept) w x.1 x.2.2 fun rho => B ((rho, x.1), x.2.1))
  rw [gm_congr _ _ (D' := (toGrid F w).run B) fun x => by rw [toGrid_law, fixed_sample]; simp only [one]] at h
  simp only [odds, fixed_sample, one] at h
  rw [hinted_eq F T, ideal_eq F T]
  simp only [verdictLaw_blind]
  refine h.trans (le_of_eq (congrArg (fun p : PMF Bool => φ.Fh * (_ + (p true).toReal)) ?_))
  exact congrArg _ (funext fun A => PMF.bind_comm ..)
abbrev drawing : Layer Shown (Call.Reply (t := F.t)) (Bytes × Bytes) (Key × Mat) (Call.Reply (t := F.t)) (Bytes × Bytes) :=
  Join.bare (fun i => (fun y => ((i, y), ())) <$> sample (Piece.blind F.dist F.hints)) fun x s => (·, s) <$> call (Sum.inl x)
theorem drawing_run (B : Reader F.t) : (drawing F).run B = blind F B := by
  have e (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) (U) : Prod.fst <$> (p.serve (drawing F).host () >>= fun r =>
      (drawing F).last r.1 r.2).serve (keeps (drawing F).ν) U = p := by
    induction p generalizing U with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b U)
    | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r U)
  exact funext fun i => congrArg (Prog.draw _) (funext fun y => e (B (i, y)) _)
theorem blinds (T : Tools) : Blinds := fun F _ B _ v hv => by
  rw [← drawing_run]
  refine Join.bounds (lf := (drawing F).first) (lh := (drawing F).host) T () _ _ (fun x s hx => ⟨_, rfl, fun k => weigh_below hx le_rfl⟩) (fun i _ _ => trivial) (fun x s hx => ?_) B v hv
  exact calls_add (n := 0) (m := 0) (calls_call _ (by simp [hx])) fun _ => trivial
end Rime.Estimates.Rest.Core
