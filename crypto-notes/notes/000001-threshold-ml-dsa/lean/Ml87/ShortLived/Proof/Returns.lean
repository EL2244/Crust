import Ml87.ShortLived.Proof.Copies
-- A copy of `ShortLived.Proof.Returns` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # From hints from a noisy copy back to real hints, under a uniform key -/
noncomputable section
namespace ShortLived.Plan
open Common Common.Ladder Classical Finset Function ShortLived.Hints
open scoped ENNReal

/-- A uniform image hides which share stands behind the hints, so only the hints' distribution matters. -/
theorem win_uniform_le {σ : Type} (h : (x : Bytes) → σ → PMF (Out × σ)) (s : σ) {n : ℕ}
    (run : Vec 8 Fq → (Fin n → Pair) → Prg Prop) (A : Pair → Vec 8 Fq) {p q : PMF (Pair × (Fin n → Pair))} {k : ℝ≥0∞}
    (hpq : ∀ G : (Fin n → Pair) → ℝ≥0∞, mean p (fun y => G y.2) ≤ k * mean q fun y => G y.2) :
    win h (do let b ← sample (unif (Vec 8 Fq)); let y ← sample p; run (b + A y.1) y.2) s ≤
      k * win h (do let t ← sample (unif (Vec 8 Fq)); let y ← sample q; run t y.2) s := by
  let F (t : Vec 8 Fq) (z : Fin n → Pair) : ℝ≥0∞ := win h (run t z) s
  have e1 : win h (do let b ← sample (unif (Vec 8 Fq)); let y ← sample p; run (b + A y.1) y.2) s =
      mean p fun y => mean (unif (Vec 8 Fq)) fun t => F t y.2 := by
    rw [win_sample_bind]
    simp only [win_sample_bind]
    refine (mean_comm (unif (Vec 8 Fq)) p fun b y => F (b + A y.1) y.2).trans (congrArg _ (funext fun y => ?_))
    exact mean_unif_equiv (Equiv.addRight (A y.1)) fun t => F t y.2
  have e2 : win h (do let t ← sample (unif (Vec 8 Fq)); let y ← sample q; run t y.2) s =
      mean q fun y => mean (unif (Vec 8 Fq)) fun t => F t y.2 := by
    rw [win_sample_bind]
    simp only [win_sample_bind]
    exact mean_comm (unif (Vec 8 Fq)) q fun t y => F t y.2
  rw [e1, e2]
  exact hpq fun z => mean (unif (Vec 8 Fq)) fun t => F t z

theorem returns : Returns := fun S W eS μ fit 𝒜 => by
  obtain ⟨-, s1, s2, y1, y2, hB⟩ := fit.widths
  rw [← rom_pr]
  have same : Same (do let a ← World.rom.matrix; toKey W 𝒜 a (← sample (unif _)))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S; let b ← sample (unif (Vec 8 Fq))
          let y : Pair × (Fin S.cap → Pair) ← sample (copied W S.B fun k : Fin S.cap => kept S x.2 k)
          onImage 𝒜 a x (b + Common.image a.2 y.1) y.2) :=
    Same.right _ fun a => Same.sample_comm (unif (Vec 8 Fq)) (ahead S) fun b x =>
      sample (copied W S.B fun k : Fin S.cap => kept S x.2 k) >>= fun y => onImage 𝒜 a x (b + Common.image a.2 y.1) y.2
  have same' : Same (fixedGame S W .dummy 𝒜)
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S; let t ← sample (unif (Vec 8 Fq))
          let y ← sample (realHints W fun k : Fin S.cap => kept S x.2 k)
          onImage 𝒜 a x t y.2) :=
    Same.right _ fun a => Same.right _ fun x => Same.right (sample (unif (Vec 8 Fq))) fun t => real_same 𝒜 a x fun _ => t
  refine (same.pr World.rom.env).trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left (same'.pr World.rom.env).ge (Real.exp_pos _).le))
  refine pr_le_mul World.rom.env (Real.exp_pos _).le fun s => win_bind_le_mul _ _ _ fun a s =>
    win_bind_le_mul_of _ (ahead_light S) _ fun x s hx => win_uniform_le _ s (onImage 𝒜 a x) (Common.image a.2) fun G => ?_
  refine (copy_le_real _ (measurable_restAt ?_ ?_) y1 y2 (by exact_mod_cast hB) (fills fit hx).1 (fills fit hx).2 G).trans
    (mul_le_mul_left (band_le S.cap) _)
  exacts [by linarith [fit.posterior.1], by linarith [fit.posterior.2]]

end ShortLived.Plan
