import Gyre.Reshare.Main
import Gyre.Online.Corollary
/-! # The engine with resharing, against the standard's game with `t₁` alone in the public key -/
noncomputable section
namespace Gyre.Reshare
open Common Classical
open Gyre.Engine (Setup gyre)
open Finset hiding image
open scoped BigOperators

/-- The term `LowBits.atypical` is the share of keys whose signer gives up, or signs with a zero challenge, on more than half of
the messages that are `pre` and 64 more bytes, or whose matrix has `L 2^27 fine A > 1`. Its size is a premise. -/
def FromHighBits : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L n : ℕ) (pre : Bytes) (S : LowBits.Solver),
  Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  let low : ℝ := LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, (W.euf65 false L (LowBits.reduce W pre S n (Online.toStock W L (toOnline H E g N 𝒜))) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N 𝒜) τ)) +
    NG * low + NG * (N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299) + (qG + p.T * a) * luck p
theorem fromHighBits : FromHighBits := fun p H E 𝒜 NG N qG a L n pre S hb hL => by
  have h := Main.unforgeable p H E 𝒜 NG N qG a L hb hL
  have hB := fun g => (LowBits.Main.forTypicalKeys H E Stock.key L pre S n (let W := World.plain H E; Online.toStock W L (toOnline H E g N 𝒜))
    fun s hs => Stock.key_short hs).1
  dsimp only at h hB ⊢
  refine h.trans (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ => add_le_add_left (hB g) _).trans_eq ?_) _) _)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

/-- For a uniform ExpandA the statistical loss is at most `N / 2 ^ 394 + N / 2 ^ 299` in the mean. The adversary may depend on ExpandA. -/
def UniformExpand : Prop := ∀ (p : Setup) H (𝒜 : (Rho → Mat) → Adversary p) (NG N qG a L : ℕ), (∀ E, Bounded (𝒜 E) qG a) → 6 ≤ L →
  (𝔼 E, (World.plain H E).Pr (game gyre H E NG N (𝒜 E))) ≤ ∑ g ∈ range NG, (𝔼 E, ((World.plain H E).euf65 true L (Online.toStock _ L (toOnline H E g N (𝒜 E))) +
      ∑ τ ∈ range N, (World.plain H E).mlwe65 (Online.toMlwe _ false L (toOnline H E g N (𝒜 E)) τ))) +
    NG * (N / 2 ^ 394 + N / 2 ^ 299) + (qG + p.T * a) * luck p
theorem uniformExpand : UniformExpand := fun p H 𝒜 NG N qG a L hb hL => by
  have h := fun E => Main.realizes p H E (𝒜 E) NG N qG a (hb E)
  have h2 := fun g => (Online.uniformExpand H N L _ (fun E => (h E).2 g) hL).1
  refine (expect_le_expect fun E _ => (h E).1).trans ?_
  rw [expect_add_distrib, expect_const univ_nonempty, expect_sum_comm]
  refine add_le_add_left ((sum_le_sum fun g _ => h2 g).trans_eq ?_) _
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
end Gyre.Reshare
