import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Common.OracleGames.Proof.ReprogramWhole
import Common.Tools.Prog
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.EndSpec
open Common.Hop Common.Reprogram
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
open scoped ENNReal
namespace Ends
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) {β : Type}

def runs (m : Mode) (w : Win) (p : Prog (Call ρ T) Call.Reply (Dig × Bytes)) (s : State ρ T) : X ρ T Cn Bool :=
  p.serve (answer O m) s >>= fun r => ending O m w r.1 r.2
def star (ρ : Row) (real : Bool) (A : Mat) : PMF (Vec 8 Fq) :=
  if real then ρ.dist.exact.map (image A) else unif _
theorem world_law (real : Bool) (m : Mode) (w : Win) (B : Caller ρ T) : (world T O real false m w).chance B =
    (((unif Mat).bind fun A => (star ρ real A).bind fun t => (unif Key).bind fun rho =>
      lazy (Cell.law (Cn := Cn)) (runs O m w (B (rho, A)) (blank rho A (fun _ => t) false)) fun _ => none) true).toReal := by
  rw [world, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  have e : lazy (Cell.law (Cn := Cn)) (play (do
      let i ← sample (unif (Key × Mat)); let t ← sample (star ρ real i.2)
      pure (i, (blank i.1 i.2 (fun _ => t) (false && decide (¬ Lemmas.OneRound.Lat.Good ρ.V i.2)) : State ρ T)))
      (answer O m) (ending O m w) B) (fun _ => none) = (unif (Key × Mat)).bind fun i =>
      (star ρ real i.2).bind fun t => lazy Cell.law (runs O m w (B i) (blank i.1 i.2 (fun _ => t) false)) fun _ => none := rfl
  refine e.trans ((Reprogram.unif_prod _).trans ?_)
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun A => ?_))
  exact PMF.bind_comm (unif Key) (star ρ real A) _
theorem toKey_law (B : Caller ρ T) (i : Mat × Vec 8 Fq) : fixed (fun _ => ()) ((toKey T O).run B i) =
    (unif Key).bind fun rho => lazy (Cell.law (Cn := Cn)) (runs O .planted .given (B (rho, i.1)) (blank rho i.1 (fun _ => i.2) false))
      fun _ => none := by
  rw [Layer.run, fixed_aside]
  refine (lazy_draw ..).trans (congrArg _ (funext fun rho => congrArg (lazy _ · _) ?_))
  change raise ((B (rho, i.1)).serve (toKey T O).host (blank rho i.1 (fun _ => i.2) false) >>= fun r => (toKey T O).last r.1 r.2) = _
  refine (raise_bind ..).trans (congrArg₂ _ ((raise_serve ..).trans ?_) (funext fun r => raise_lower _))
  exact congrArg (Prog.serve · _ _) (funext fun x => funext fun s => raise_lower _)
theorem fixed_sample {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (q : PMF α) (f : α → Prog Z V β) :
    fixed g (sample q >>= f) = q.bind fun a => fixed g (f a) := rfl
theorem odds_real (D : Mat × Vec 8 Fq → Closed Bool) (χ : PMF Pair) :
    odds (do let A ← sample (unif Mat); D (A, image A (← sample χ))) =
      (((unif Mat).bind fun A => (χ.map (image A)).bind fun t => fixed (fun _ => ()) (D (A, t))) true).toReal := by
  simp only [odds, fixed_sample, PMF.bind_map, Function.comp_def]
theorem odds_unif (D : Mat × Vec 8 Fq → Closed Bool) : odds (do D (← sample (unif _))) =
    (((unif Mat).bind fun A => (unif (Vec 8 Fq)).bind fun t => fixed (fun _ => ()) (D (A, t))) true).toReal := by
  unfold odds
  exact congrArg (fun p : PMF Bool => (p true).toReal) ((fixed_sample _ _ _).trans (Reprogram.unif_prod _))
theorem le_add_abs (x y : ℝ) : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
theorem keys' (B : Caller ρ T) : (world T O true false .planted .given).chance B ≤
    (world T O false false .planted .given).chance B + mlweAt ρ.dist.exact ((toKey T O).run B) := by
  have a : (world T O true false .planted .given).chance B =
      (((unif Mat).bind fun A => (ρ.dist.exact.map (image A)).bind fun t =>
        fixed (fun _ => ()) ((toKey T O).run B (A, t))) true).toReal := by
    rw [world_law]
    exact congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun A =>
      congrArg _ (funext fun t => (toKey_law O B (A, t)).symm)))
  have b : (world T O false false .planted .given).chance B =
      (((unif Mat).bind fun A => (unif (Vec 8 Fq)).bind fun t => fixed (fun _ => ()) ((toKey T O).run B (A, t))) true).toReal := by
    rw [world_law]
    exact congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun A =>
      congrArg _ (funext fun t => (toKey_law O B (A, t)).symm)))
  rw [a, b, mlweAt, odds_real, odds_unif]
  exact le_add_abs _ _
end Ends
theorem keys (_G : Given) : Keys := fun _ _ _ _ _ O B _ _ _ _ => Ends.keys' O B
end Rime.Mldsa87.Ideal
