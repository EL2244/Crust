import Rime.Estimates.Model.Functions
import Rime.Proof.Box.RenyiEach
import Rime.Proof.Figures.Bridge
import Rime.Proof.Figures.Join
import Rime.Proof.Figures.Samp
open Common Common.Hop Shared
noncomputable section
namespace Rime.Estimates.Figs
open Classical Finset Shared.Games Shared.GamesRime Real Rime.Constants
open scoped ENNReal
theorem moment_eq {β : Type} (a : ℝ) (p q : PMF β) : Constants.moment a p q = Hop.moment a p q 1 := by
  simp only [Constants.moment, Hop.moment, Pi.one_apply, mul_one]
theorem dist_moment : ∀ {d : PieceDist}, FitsDist d → Constants.moment 16384 d.given d.exact ≤ .ofReal (exp (16383 * vector))
  | .gauss .., hp => by
    have := samp_moment hp.1 hp.2.1 hp.2.2
    simp only [Nat.cast_ofNat] at this; exact this
  | .uniform, _ => stock_moment.trans (ENNReal.one_le_ofReal.2 (one_le_exp (mul_nonneg (by norm_num) vector_nonneg)))
theorem star_of {d : PieceDist} {n : ℕ} (u : Fin n → ℕ × ℕ) (hp : FitsDist d) (hu : ∀ k, Fits ((u k).1, 1) ((u k).2, 1))
    {β : Type} (f : Pair → (Fin n → Pair) → β) :
    Constants.moment 16384 (d.given.bind fun s => (each n fun k => sampLaw ((u k).1, 1) ((u k).2, 1)).map (f s))
      (d.exact.bind fun s => (Join.prodLaw fun k => gauss₂ √(u k).1 √(u k).2).map (f s)) ≤
      .ofReal (exp (16383 * ((1 + n) * vector))) := by
  have a : (1 : ℝ) < 16384 := by norm_num
  have p := dist_moment hp
  have z : Hop.moment 16384 (each n fun k => sampLaw ((u k).1, 1) ((u k).2, 1)) (each n fun k => gauss₂ √(u k).1 √(u k).2) 1 ≤
      .ofReal (exp (16383 * vector)) ^ n := (Moment.moment_each a n _ _).trans ((prod_le_pow_card _ _ _ fun k _ => by
    have := samp_moment (hu k).1 (hu k).2.1 (hu k).2.2
    rw [moment_eq] at this
    simpa only [Nat.cast_one, div_one] using this).trans (by rw [card_univ, Fintype.card_fin]))
  rw [moment_eq] at p ⊢
  rw [← Join.each_eq_prodLaw]
  refine (Core.moment_bind_le a p fun s =>
    (Moment.moment_map a _ _ (f s) 1).trans z).trans (le_of_eq ?_)
  rw [← pow_succ', ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  congr 2; push_cast; ring
end Rime.Estimates.Figs
