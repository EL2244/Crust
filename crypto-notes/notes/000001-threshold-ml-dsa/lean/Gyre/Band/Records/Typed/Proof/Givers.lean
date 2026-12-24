import Gyre.Band.Records.Typed.Statement.Givers
import Gyre.Band.Records.Typed.Proof
import Gyre.Band.Givers.Statement
import Gyre.Records.Proof.TypedGiversTop
/-! # Wide masks on the party with typed inputs, honest givers agree: the steps -/
namespace Gyre.Band.Records.Typed.Givers
open Common Gyre.Records
open Gyre.Reshare (luck)
open Gyre.Band.Engine (band)
open Gyre.Band.Reshare (toBand)
open scoped BigOperators

theorem unforgeable_of (hP : Provides) (G : band.Good) (hS : Gyre.Records.Givers.Hides band) (hE : Band.Givers.Unforgeable)
    (hB : Typed.Unforgeable) : Unforgeable := by
  intro p π _ _ _ enc enc₀ mat H E 𝒜 NG N Q a L fair hL W B S
  refine ⟨?_, (hB p π enc enc₀ mat H E 𝒜 NG N Q a L fair hL).2⟩
  let Q' := (p.T + 1) * (Q + 3 * a); let a' := p.N + 5 * a
  obtain ⟨h1, hb⟩ := Gyre.Records.Typed.Givers.down hP G hS NG N fair
  have h3 := hE p H E S NG N (Q' + p.N * a') a' L hb hL
  have e : (((Q' + p.N * a' : ℕ) : ℝ) + (p.T : ℝ) * (a' : ℝ)) * luck p = ((Q' : ℝ) + (p.N + p.T) * a') * luck p := by
    push_cast; ring
  dsimp only [oracle] at h3 ⊢
  linarith
theorem fromHighBits_of (hU : Unforgeable) : FromHighBits := by
  intro p π _ _ _ enc enc₀ mat H E 𝒜 NG N Q a L n pre R fair hL W B S
  obtain ⟨h, c⟩ := hU p π enc enc₀ mat H E 𝒜 NG N Q a L fair hL
  refine ⟨?_, fun g => LowBits.Main.asks W pre R n _ N (c g)⟩
  have hs := Finset.sum_le_sum (s := Finset.range NG) fun g _ => (LowBits.Main.forTypicalKeys H E Stock.key L pre R n
    (toStock W L (toBand H E g N S)) fun s hs => Stock.key_short hs).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  simp only [World.euf65] at h ⊢
  linarith
attribute [local irreducible] irregular Regularity.fine in
set_option exponentiation.threshold 600 in
theorem uniformExpand_of (hU : Unforgeable) : UniformExpand := by
  intro Ω _ _ E hE p π _ _ _ enc enc₀ mat H 𝒜 NG N Q a L fair hL B S
  have h := Finset.expect_le_expect (s := Finset.univ) fun ω _ =>
    (hU p (π ω) enc (enc₀ ω) (mat ω) (H ω) (E ω) (𝒜 ω) NG N Q a L (fair ω) hL).1
  have hs := mean_small hE NG N
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at h ⊢
  rw [mul_add (NG : ℝ)] at h ⊢
  simp only [B, S]
  linarith
end Gyre.Band.Records.Typed.Givers
