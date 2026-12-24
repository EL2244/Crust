import Common.Hops.Proof.Table
import Rime.Proof.Shake.Plan
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common
theorem rename : Plan.Rename := fun Z α β V ν P f k e m few one keep fix law => by
  have all (f : Prog Z V α) (few : Law.Calls P f 0) (T : (z : Z) → Option (V z)) (h : ∀ z, P z → T z = none) :
      lazy ν (f >>= fun a => (k a).via fun z => m a z <$> call (e a z)) T = lazy ν (f >>= k) T := by
    induction f generalizing T with
    | ret a =>
      change lazy ν ((k a).via fun z => m a z <$> call (e a z)) T = lazy ν (k a) T
      rw [Hop.Moment.via_renamed]
      refine lazy_renamed (one a) (law a) _ _ _ fun z => ?_
      by_cases c : P z
      · rw [h z c, h _ ((keep a z).trans c)]; rfl
      · obtain ⟨u, v⟩ := fix a z c
        have w : ∀ (y : Z) (u : y = z) (n : V y → V z), (∀ r, n r = u ▸ r) → T z = (T y).map n := by
          rintro y rfl n v; rw [funext v]; simp
        exact w _ u _ v
    | draw p q ih =>
      change (p.bind fun b => lazy ν (q b >>= _) T) = p.bind fun b => lazy ν (q b >>= k) T
      refine PMF.ext fun x => ?_
      simp only [PMF.bind_apply]
      refine tsum_congr fun b => ?_
      by_cases c : b ∈ p.support
      · rw [ih b (few b c) T h]
      · rw [(PMF.apply_eq_zero_iff p b).2 c, zero_mul, zero_mul]
    | ask z q ih =>
      have c : P z = false := by have := few.1; revert this; cases P z <;> simp
      have l (r) : Law.Calls P (q r) 0 := by simpa using few.2 r
      change lazy ν (.ask z fun r => q r >>= _) T = lazy ν (.ask z fun r => q r >>= k) T
      cases u : T z with
      | some v => simp only [lazy, u]; exact ih v (l v) T h
      | none =>
        simp only [lazy, u]
        refine congrArg _ (funext fun v => ih v (l v) _ fun y hy => ?_)
        rw [update_of_ne (by rintro rfl; simp [c] at hy), h y hy]
  exact all f few _ fun _ _ => rfl
end Rime.Shake
