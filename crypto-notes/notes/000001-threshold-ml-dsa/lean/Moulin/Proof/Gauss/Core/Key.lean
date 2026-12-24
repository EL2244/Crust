import Common.Hops.Game
import Common.OracleGames.Proof.ReprogramWhole
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common
noncomputable section
namespace Shared.Gauss.Core
open Classical Finset Function Common
variable {β : Type}
theorem fixed_sample {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (q : PMF α) (f : α → Prog Z V β) :
    fixed g (sample q >>= f) = q.bind fun a => fixed g (f a) := rfl
theorem odds_real (p : PMF Mat) (q : PMF Pair) (D : Mat × Vec 6 Fq → Closed Bool) :
    odds (do let A ← sample p; D (A, Common.image A (← sample q))) =
      ((p.bind fun A => (q.map (Common.image A)).bind fun t => fixed (fun _ => ()) (D (A, t))) true).toReal := by
  simp only [odds, fixed_sample, PMF.bind_map, Function.comp_def]
theorem odds_unif (D : Mat × Vec 6 Fq → Closed Bool) : odds (do D (← sample (unif _))) =
    (((unif Mat).bind fun A => (unif (Vec 6 Fq)).bind fun t => fixed (fun _ => ()) (D (A, t))) true).toReal := by
  rw [odds, fixed_sample, Reprogram.unif_prod]
theorem le_add_abs (x y : ℝ) : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
end Shared.Gauss.Core
