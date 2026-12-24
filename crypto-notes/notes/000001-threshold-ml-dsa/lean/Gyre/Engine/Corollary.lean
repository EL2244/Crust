import Gyre.Engine.Proof.StrongTop
import Common.LowBits.Main
/-! # The strong form of the engine, against the standard's game with `t₁` alone in the public key -/
noncomputable section
namespace Gyre.Engine.Strong
open Common Classical 
open Finset hiding image
open scoped BigOperators

/-- The term `LowBits.atypical` is the share of keys whose signer gives up, or signs with a zero challenge, on more than half of
the messages that are `pre` and 64 more bytes, or whose matrix has `L 2^27 fine A > 1`. Its size is a premise. -/
def FromHighBits : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L n : ℕ) (pre : Bytes) (S : LowBits.Solver),
  p.Ok → Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  let low : ℝ := LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, (W.suf65 false L (LowBits.reduce W pre S n (Online.toStock W L (Online.Released.toOnline W (toReleased H E g N 𝒜)))) +
      ∑ τ ∈ range N, (W.mlwe65 (Online.toMlwe W true L (Online.Released.toOnline W (toReleased H E g N 𝒜)) τ) +
        W.mlwe65 (Online.Released.toSearch W (toReleased H E g N 𝒜) τ))) +
    NG * low + NG * (N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000) +
    (qG + p.N * a) * luck p
theorem fromHighBits : FromHighBits := fun p H E 𝒜 NG N qG a L n pre S ok hb hL => by
  have h := unforgeable p H E 𝒜 NG N qG a L ok hb hL
  have hB := fun g => (LowBits.Main.forTypicalKeys H E Stock.key L pre S n (let W := World.plain H E; Online.toStock W L (Online.Released.toOnline W (toReleased H E g N 𝒜)))
    fun s hs => Stock.key_short hs).2
  dsimp only at h hB ⊢
  refine h.trans (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ => add_le_add_left (hB g) _).trans_eq ?_) _) _)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
end Gyre.Engine.Strong
