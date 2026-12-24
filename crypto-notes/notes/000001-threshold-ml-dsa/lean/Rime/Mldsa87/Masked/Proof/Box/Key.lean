import Common.Hops.Proof.LawVal
import Common.OracleGames.Proof.ReprogramWhole
import Rime.Mldsa87.Masked.Proof.Box.EndSpec
import Rime.Mldsa87.Masked.Proof.Box.Whole
open Common.Hop Common.Reprogram Rime.Mldsa87.MaskedForm.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {β : Type}
def init (rho : Key) (A : Mat) (star : Vec 8 Fq → Vec 8 Fq) : State := ⟨rho, A, none, star, none, false, [], fun _ => none⟩
theorem fixed_sample {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (q : PMF α) (f : α → Prog Z V β) :
    fixed g (sample q >>= f) = q.bind fun a => fixed g (f a) := rfl
theorem ideal_eq (T : Tools) (F : Frame) (φ : Figures) (real m w) (B : Caller F.t) : (ideal F φ real false m w).chance B =
    (((unif Mat).bind fun A => (if real then F.dist.exact.map (image A) else unif _).bind fun t =>
      (unif Key).bind fun rho => lazy (fun _ => unif Out) (run F m (ending w) (B (rho, A)) (init rho A fun _ => t)) fun _ => none)
      true).toReal := by
  rw [ideal, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  have e : lazy (fun _ : Bytes => unif Out) (play (do
      let (rho, A, g) ← sample (unif (Key × Mat × Table))
      let t ← sample (if real then F.dist.exact.map (image A) else unif _)
      pure ((rho, A), (⟨rho, A, some g, fun _ => t, none, false && decide (¬ (φ.Good A ∧ φ.Even g)), [], fun _ => none⟩ : State)))
      (answer F m) (ending w) B) (fun _ => none) = (unif (Key × Mat × Table)).bind fun x =>
      (if real then F.dist.exact.map (image x.2.1) else unif _).bind fun t => lazy (fun _ => unif Out)
        (run F m (ending w) (B (x.1, x.2.1)) ((init x.1 x.2.1 fun _ => t).on (some x.2.2))) fun _ => none := rfl
  rw [e, unif_prod]
  refine Eq.trans (congrArg _ (funext fun rho => unif_prod _)) ((PMF.bind_comm ..).trans ?_)
  refine congrArg _ (funext fun A => ?_)
  dsimp only
  generalize (if real = true then F.dist.exact.map (image A) else unif _) = q
  refine Eq.trans (congrArg _ (funext fun rho => PMF.bind_comm ..)) ((PMF.bind_comm ..).trans ?_)
  refine congrArg _ (funext fun t => congrArg _ (funext fun rho => Eq.trans ?_ (whole T _).symm))
  exact congrArg _ (funext fun g => congrArg (lazy _ · _)
    (run_on (some g) F m _ (fun o s g => ending_on g w o s) (B (rho, A)) (init rho A fun _ => t)))
theorem toKey_law (F : Frame) (w) (B : Caller F.t) (i : Mat × Vec 8 Fq) : fixed (fun _ => ()) ((toKey F w).run B i) =
    (unif Key).bind fun rho => lazy (fun _ => unif Out) (run F (.loop .kept) (ending w) (B (rho, i.1)) (init rho i.1 fun _ => i.2))
      fun _ => none := by
  rw [Layer.run, fixed_aside]
  refine (lazy_draw ..).trans (congrArg _ (funext fun rho => congrArg (lazy _ · _) ?_))
  change raise ((B (rho, i.1)).serve (toKey F w).host (init rho i.1 fun _ => i.2) >>= fun r => (toKey F w).last r.1 r.2) = _
  refine (raise_bind ..).trans (congrArg₂ _ ((raise_serve ..).trans ?_) (funext fun r => raise_lower _))
  exact congrArg (Prog.serve · _ _) (funext fun x => funext fun s => raise_lower _)
theorem odds_real (p : PMF Mat) (q : PMF Pair) (D : Mat × Vec 8 Fq → Closed Bool) :
    odds (do let A ← sample p; D (A, image A (← sample q))) =
      ((p.bind fun A => (q.map (image A)).bind fun t => fixed (fun _ => ()) (D (A, t))) true).toReal := by
  simp only [odds, fixed_sample, PMF.bind_map, Function.comp_def]
theorem odds_unif (D : Mat × Vec 8 Fq → Closed Bool) : odds (do D (← sample (unif _))) =
    (((unif Mat).bind fun A => (unif (Vec 8 Fq)).bind fun t => fixed (fun _ => ()) (D (A, t))) true).toReal := by
  rw [odds, fixed_sample, unif_prod]
theorem key_real (T : Tools) (F : Frame) (φ : Figures) (w) (B : Caller F.t) : (ideal F φ true false (.loop .kept) w).chance B =
    (((unif Mat).bind fun A => (F.dist.exact.map (image A)).bind fun t =>
      fixed (fun _ => ()) ((toKey F w).run B (A, t))) true).toReal := by
  rw [ideal_eq T]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun A => ?_))
  rw [if_pos rfl]
  exact congrArg _ (funext fun t => (toKey_law F w B (A, t)).symm)
theorem key_unif (T : Tools) (F : Frame) (φ : Figures) (w) (B : Caller F.t) : (ideal F φ false false (.loop .kept) w).chance B =
    (((unif Mat).bind fun A => (unif (Vec 8 Fq)).bind fun t => fixed (fun _ => ()) ((toKey F w).run B (A, t))) true).toReal := by
  rw [ideal_eq T]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun A => ?_))
  rw [if_neg Bool.false_ne_true]
  exact congrArg _ (funext fun t => (toKey_law F w B (A, t)).symm)
theorem mlweAt_eq (χ : PMF Pair) (D : Mat × Vec 8 Fq → Closed Bool) : mlweAt χ D =
    |(((unif Mat).bind fun A => (χ.map (image A)).bind fun t => fixed (fun _ => ()) (D (A, t))) true).toReal -
      (((unif Mat).bind fun A => (unif (Vec 8 Fq)).bind fun t => fixed (fun _ => ()) (D (A, t))) true).toReal| := by
  rw [mlweAt, odds_real, odds_unif]
theorem le_add_abs (x y : ℝ) : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
theorem keys' (T : Tools) (F : Frame) (φ : Figures) (w) (B : Caller F.t) : (ideal F φ true false (.loop .kept) w).chance B ≤
  (ideal F φ false false (.loop .kept) w).chance B + mlweAt F.dist.exact ((toKey F w).run B) := by
  rw [mlweAt_eq, ← key_real T F φ, ← key_unif T F φ]
  exact le_add_abs _ _
theorem keys (T : Tools) : Keys := fun F φ B _ w => keys' T F φ w B
end Rime.Mldsa87.MaskedForm.Core
