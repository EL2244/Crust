import MoulinHelped.Live.Tail
import MoulinHelped.Live.Attempt
import Moulin.Acceptance.Main
import Moulin.Proof.Rejection.Verdict
import Common.Ladder.Proof.PlantGame
import Common.Ladder.Proof.Convolve
/-! # How often the test accepts, on the values that a batch draws

In the game whose outputs come from their ideal distribution, a block of four attempts has a uniform block of nonces, and
each attempt a uniform coin of the noise and a uniform mask. For each challenge that passes the filter, and each key that
passes the key test, an attempt is accepted with chance at least 0.588. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Common Finset Moulin Classical
open scoped ENNReal

/-- **Acceptance on a block.** -/
def AcceptsOften : Prop := ∀ s, Proof.Passes Proof.Class.c32.row s → ∀ (o : Out), Proof.Filter (sampleInBall o) → ∀ i,
  .ofReal 0.588 ≤ mean (unif BlockDraw) fun z => ind (AcceptedAt s (sampleInBall o) i z)

theorem keyTest_of {s : Pair} (h : Proof.Passes Proof.Class.c32.row s) : KeyTest s := by
  have e (k) : Proof.gram' Proof.Class.c32.row s k = Moulin.paired 1 16 s s k := by
    have : Proof.gram Proof.Class.c32.row s k = (5 : ℤ) ^ 2 * Moulin.paired 1 16 s s k := by
      change Moulin.paired ((5 : ℕ) ^ 2) ((20 : ℕ) ^ 2) s s k = _
      simp only [Moulin.paired]; push_cast; ring
    rw [Proof.gram', this]
    exact Int.mul_ediv_cancel_left _ (by decide)
  unfold Proof.Passes at h
  simp only [e] at h
  exact h
theorem nonce_eq (b : Proof.Block) (i : Fin 4) : Proof.slice (Proof.Block.nonce b) i = Block.nonce b i := by
  have : Proof.Block.nonce b = Block.mixed b := funext fun g => by
    unfold Proof.Block.nonce Block.mixed
    simp only [Rejection.Bridge.mixer_eq]; rfl
  rw [this]; rfl
theorem accepts_eq (v r : Fp) : Proof.Accepts Proof.Class.c32.row v r = Accepts .small v r := rfl
theorem logRatio_eq (x s : Pair) (c : Fin 256 → ℤ) :
    Proof.logRatio Proof.Class.c32.row x s c = linearForm c (Moulin.cross .small x s) (Moulin.gram .small s) := rfl
theorem noise_eq (u : Proof.Coin) : Proof.Coin.gn u = Coin.E u := rfl
theorem chance_nonneg (v : Fp) (y : ℤ) : 0 ≤ acceptChance .small v y := ENNReal.toReal_nonneg
theorem masked_mean (y : ℤ) : mean (unif (Coin × Fp)) (fun u => ind (Accepts .small (y + u.1.E + u.2) u.2)) =
    .ofReal ((∑ v, acceptChance .small v y) / Moulin.P) := by
  have h := congrArg (mean · fun p : Fp × Prop => ind p.2) (Verdict.Bridge.masked .small y)
  simp only [mean_bind', mean_pure'] at h
  rw [mean_unif_prod, h]
  have e (v : Fp) : mean (unif Coin) (fun u => ind (Accepts .small v (v - (y + u.E)))) = .ofReal (acceptChance .small v y) := by
    rw [mean_ind, acceptChance, ENNReal.ofReal_toReal]
    rw [← mean_ind]; exact mean_ind_ne_top _ _
  simp only [e]
  rw [Ladder.mean_unif_ofReal fun v => chance_nonneg v y, expect_eq_sum_div_card, card_univ, ZMod.card]

theorem acceptsOften : AcceptsOften := fun s hs o ho i => by
  let c : Challenge := ⟨sampleInBall o, ⟨o, rfl⟩, ho⟩
  let y (b : Block) : ℤ := linearForm c.1 (Moulin.cross .small (Block.nonce b i) s) (Moulin.gram .small s)
  have one (b : Proof.Block) : mean (unif (Fin 4 → Proof.Coin × Fp)) (fun u => ind (AcceptedAt s (sampleInBall o) i (b, u))) =
      .ofReal ((∑ v, acceptChance .small v (y b)) / Moulin.P) := by
    rw [← Ladder.each_unif, ← masked_mean]
    refine Eq.trans (mean_congr _ fun u _ => ?_)
      (Gauss.mean_each_coord (fun _ => unif (Proof.Coin × Fp)) i fun u => ind (Accepts .small (y b + Coin.E u.1 + u.2) u.2))
    unfold AcceptedAt
    rw [nonce_eq, accepts_eq, logRatio_eq, noise_eq]
  rw [mean_unif_prod]
  simp only [one]
  rw [Ladder.mean_unif_ofReal fun b => div_nonneg (sum_nonneg fun v _ => chance_nonneg v _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((acceptance_real s (keyTest_of hs) c i).1.trans_eq ?_)
  simp only [Acceptance.chance, OneBlock.mean, OneBlock.passes, Verdict.test, expect_eq_sum_div_card, card_univ, univ_unique, sum_singleton]
  rw [← sum_div, ← sum_div, sum_comm, div_right_comm]
end MoulinHelped.Live
