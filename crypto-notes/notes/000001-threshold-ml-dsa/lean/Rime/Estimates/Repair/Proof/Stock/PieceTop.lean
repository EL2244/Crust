import Common.OracleGames.Proof.ReprogramWhole
import Rime.Estimates.Proof.GridNum
import Rime.Estimates.Proof.GridVec
import Rime.Estimates.Statement.Piece
noncomputable section
namespace Rime.Estimates.Piece
open Common
theorem hinted_stock : hinted .uniform [] = stockKey.map ([], ·) := by
  simp only [hinted, PieceDist.exact, PMF.map]
  refine congrArg _ (funext fun s => ?_)
  refine Eq.trans (congrArg (PMF.bind _) (funext fun z => ?_)) (PMF.bind_const _ (PMF.pure ([], s)))
  rfl
theorem fixed_sample {α β : Type} (q : PMF α) (f : α → Closed β) :
    fixed (fun _ => ()) (sample q >>= f) = q.bind fun a => fixed (fun _ => ()) (f a) := rfl
theorem reduces_stock : Reduces .uniform [] 1 := fun D => by
  have e : ∀ x y : ℝ, x ≤ 1 * (|x - y| + y) := fun x y => by linarith [le_abs_self (x - y)]
  have p {α β : Type} (a : α) (f : α → PMF β) : (pure a : PMF α).bind f = f a := PMF.pure_bind a f
  have a : odds (do let A ← sample (unif Mat); let h ← sample (hinted .uniform []); D (A, h.1, image A h.2)) =
      odds (do let A ← sample (unif Mat); let s ← sample stockKey; D (A, ← sample (pure ([], image A s)))) := by
    simp only [odds, fixed_sample, hinted_stock, PMF.bind_map, Function.comp_def, p]
  have b : odds (do let A ← sample (unif Mat); let y ← sample (blind .uniform []); D (A, y, ← sample (unif _))) =
      odds (do let x ← sample (unif (Mat × Vec 6 Fq)); D (x.1, ← sample (pure ([], x.2)))) := by
    simp only [odds, fixed_sample, blind, p, Reprogram.unif_prod]
  rw [a, b]
  exact e _ _
theorem lemmas : Lemmas
  | .gauss _ _, _, h => ⟨Grid.Sound.factor_nonneg h, (Grid.covers_of h).reduces (Grid.Sound.factor_nonneg h)⟩
  | .uniform, _, h => by cases h; exact ⟨zero_le_one, reduces_stock⟩
end Rime.Estimates.Piece
