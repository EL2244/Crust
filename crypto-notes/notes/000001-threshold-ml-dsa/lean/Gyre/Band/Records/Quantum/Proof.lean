import Gyre.Band.Records.Quantum.Statement
import Gyre.Band.Keyed.Quantum.Proof
import Gyre.Band.Reshare.Proof.Core
import Gyre.Records.Quantum.Proof.Top
import Gyre.Records.Quantum.Proof.Pass
import Gyre.Records.Quantum.Proof.Sizes
import Gyre.Records.Late.Proof.Sum
/-! # The claims, from the steps of `Gyre.Records.Quantum` -/
noncomputable section
namespace Gyre.Band.Records.Lifted
open Common Classical Finset Gyre.Records Gyre.Records.Typed Gyre.Records.Typed.Lifted Quantum
open Gyre.Engine (Setup AtMost privately probes)
open Gyre.Keyed (Key Nil closed Digest Long)
open Gyre.Keyed.Typed.Lifted (circuit Stays Plainly played)
open Gyre.Band.Engine (band good opens)
open scoped BigOperators

theorem starts_banded {p : Setup} {π : Primitives} [Inhabited π.kem.EK] (enc mat H E) (g N : ℕ) (𝒜 : Typed.Adversary p π) :
    Starts (.plain H E) (banded enc mat H E g N 𝒜) N := fun _ => (Busy.closed' (seeds π) 0).bind_le (fun _ => Prog.Calls.map
  (Records.Late.Chain.starts_any _ H E band _ (fun _ m hm => by exact ⟨hm, fun _ => show m - 1 + 1 = m by omega⟩) _ N g _ _)) (by omega)
theorem byRules_of (h₀ : Splits) (h₁ : Conceals) (h₂ : Scrubs) (h₃ : Redraws) (h₄ : Follows) (hK : Records.Late.Keeps) (hR : Records.Late.Routes)
    (hS : Records.Late.Step) (hH : Records.Late.Hooks) (hE : Records.Late.Ends) (hB : Records.Late.Blanks) : ByRules := by
  intro p π _ _ enc mat H E 𝒜 NG N L a e₁ x e₂ e₃ fair hL z₁ zx z₂ z₃ m
  have st (g) := starts_banded enc mat H E g N 𝒜
  refine ⟨?_, st⟩
  have r := over_draw H E (fun rho s => Circuit.Reduce.host H (rho, E rho) s) (seeds π)
    (fun z => Records.Late.game (format mat z.public) band H E NG N (Lifted.simulator z enc mat band H E 𝒜)) NG
    (fun g z => Records.Late.toAny (format mat z.public) H E band Band.Engine.ask g N (Lifted.simulator z enc mat band H E 𝒜))
    (fun B => (World.plain H E).Pr (Band.game _ false B)) (fun _ => Env.pr_nonneg _ _)
    (fun B => (Env.ofReal_pr _ _).trans (Keyed.Lifted.band_mean H E B)) z₃ fun z =>
      (Records.Late.records_real (format mat z.public) H E (Lifted.simulator z enc mat band H E 𝒜) NG N good
        (fun rho s => Circuit.Reduce.host H (rho, E rho) s) Band.Engine.ask (fun _ _ => trivial) hK hR hS hH hE hB fair.1
        (fun a => Late.Chain.noDraw (code_plain mat z.public a)) (fun B => (World.plain H E).Pr (Band.game _ false B)) (fun _ => Env.pr_nonneg _ _)
        (fun B => (Env.ofReal_pr _ _).trans (Keyed.Lifted.band_mean H E B)) fun g B => Reshare.middle_band H E g N good opens B).trans
      (add_le_add_right (passes_any hK good enc mat H E 𝒜 a fair.1 (fun k => (m k).1) e₃ z₃ (fun k => (m k).2.2.2) z) _)
  have s := (sum_le_sum (s := range NG) fun g _ => (Band.unforgeable H E N L _ (st g) hL).1).trans_eq (by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul])
  have d := down_any h₀ h₁ h₂ h₃ h₄ good enc mat H E 𝒜 NG N a fair z₁ zx z₂ m (r.trans (add_le_add_left s _))
  have v := provides p.N π p.C (Typed.Givers.client enc mat band H E NG N 𝒜)
  unfold Below linkTerms; dsimp only; linarith
theorem againstQuantum_of (h : ByRules) : AgainstQuantum := fun p π _ _ enc mat H E A NG N L a q d k fair hL caps ha =>
  (h p π enc mat H E _ NG N L a _ _ _ _ fair hL (by unfold collisions collisionBound; positivity) (by positivity) (by positivity)
    (by unfold Typed.Lifted.chains chainBound; positivity) (meets_shadow A caps ha)).1
theorem fromHighBits_of (h : ByRules) : FromHighBits := by
  intro p π _ _ enc mat H E 𝒜 NG N L a n pre R e₁ x e₂ e₃ fair hL z₁ zx z₂ z₃ m W B
  obtain ⟨b, st⟩ := h p π enc mat H E 𝒜 NG N L a e₁ x e₂ e₃ fair hL z₁ zx z₂ z₃ m
  refine ⟨b.trans (add_le_add_right (rooted_mono p π a zx ?_) _), fun g => Band.asksHigh W L N n pre R _ (st g)⟩
  have hs := Finset.sum_le_sum (s := Finset.range NG) fun g _ => (LowBits.Main.forTypicalKeys H E Stock.key L pre R n
    (toStock W L (banded enc mat H E g N 𝒜)) fun s hs => Stock.key_short hs).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  simp only [World.euf65]
  linarith
theorem root_split {c b y w z x : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hy : 0 ≤ y) (hw : 0 ≤ w) (hz : 0 ≤ z) (hx : 0 ≤ x) :
    c + (√(b + y + w + z) + x) ^ 2 ≤ 2 * (c + (√(0 + y + w + z) + x) ^ 2) + 2 * b := by
  have h₁ : 0 ≤ b + y + w + z := by positivity
  have h₂ : 0 ≤ 0 + y + w + z := by positivity
  nlinarith [Real.sq_sqrt h₁, Real.sq_sqrt h₂, sq_nonneg (√(b + y + w + z) - x), mul_nonneg (Real.sqrt_nonneg (0 + y + w + z)) hx]
theorem rooted_le (p : Setup) (π : Primitives) (a : ℕ) {e₁ x e₂ e₃ b : ℝ} (z₁ : 0 ≤ e₁) (zx : 0 ≤ x) (z₂ : 0 ≤ e₂) (z₃ : 0 ≤ e₃) (hb : 0 ≤ b) :
    rooted p π a e₁ x e₂ e₃ b ≤ 2 * rooted p π a e₁ x e₂ e₃ 0 + 2 * b := by
  have : 0 ≤ π.clash := Env.pr_nonneg _ _
  have : 0 ≤ cross π := Env.pr_nonneg _ _
  exact root_split (by positivity) hb z₃ (by positivity) z₂ zx
attribute [local irreducible] irregular Regularity.fine in
theorem uniformExpand_of (h : ByRules) : UniformExpand := by
  intro Ω _ _ E hE p π _ _ enc mat H 𝒜 NG N L a e₁ x e₂ e₃ fair hL z₁ zx z₂ z₃ m B
  have hs : 𝔼 ω, 𝔼 rho, min 1 (N * (irregular (E ω rho) + 7 / 4 * Regularity.fine (E ω rho))) ≤ (N : ℝ) / 2 ^ 199 := by
    rw [Finset.expect_comm]
    rw [Finset.expect_congr rfl fun rho _ => hE (fun A => min 1 (N * (irregular A + 7 / 4 * Regularity.fine A))) rho,
      Finset.expect_const Finset.univ_nonempty]
    have h := Finset.expect_le_expect (s := Finset.univ) fun A _ => min_mul_le N (x := irregular A + 7 / 4 * Regularity.fine A)
    rw [← Finset.mul_expect] at h
    have h' := mul_le_mul_of_nonneg_left Band.small (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [mul_one_div] at h'
    exact h.trans h'
  have one (ω : Ω) := (h p (π ω) enc (mat ω) (H ω) (E ω) (𝒜 ω) NG N L a e₁ x e₂ e₃ (fair ω) hL z₁ zx z₂ z₃ (m ω)).1.trans
    (add_le_add_right (rooted_le p (π ω) a z₁ zx z₂ z₃ (by
      have a₁ : 0 ≤ ∑ g ∈ range NG, (World.plain (H ω) (E ω)).Pr (Band.game _ false (banded enc (mat ω) (H ω) (E ω) g N (𝒜 ω))) :=
        sum_nonneg fun _ _ => Env.pr_nonneg _ _
      exact a₁.trans ((sum_le_sum (s := range NG) fun g _ =>
        (Band.unforgeable (H ω) (E ω) N L _ (starts_banded enc (mat ω) (H ω) (E ω) g N (𝒜 ω)) hL).1).trans_eq
        (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul])))) _)
  have all := Finset.expect_le_expect (s := Finset.univ) fun ω _ => one ω
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg NG : (0 : ℝ) ≤ NG)
  simp only [mul_add, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at all hs' ⊢
  simp only [B]
  linarith
theorem total_of (hA : AgainstQuantum) : Total := by
  intro p π _ _ enc mat H E A NG N L a q d h s c e μ co he hL caps ha W B s₀ c₀ e₀ μ₀ hs hc he' hμ
  have ⟨hN, hT, _, hr, _, hs', hl, _⟩ := co
  have main := hA p π enc mat H E A NG N L a q d h ⟨by omega, by omega, by omega, he⟩ hL caps ha
  have l₁ : ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (forger p.C B i) ≤ 2 ^ 10 * s := (sum_le_card_nsmul _ _ _ fun i _ => hs i).trans (by
    rw [nsmul_eq_mul]; gcongr; exact_mod_cast (card_le_univ _).trans (by simpa using hN))
  have hl' : (π.slots : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hl
  have l₂ : ∑ y : Tag π.seats × Slot π, π.kem.cca Env.closed (distinguisher p.C B y.1 y.2) ≤ 50 * 2 ^ 30 * c :=
    (sum_le_card_nsmul _ _ _ fun y _ => hc y.1 y.2).trans (by
      rw [nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hs']; push_cast; gcongr)
  have l₃ : (2 * π.seats * π.slots : ℝ) * π.failure ≤ 50 * 2 ^ 30 * π.failure := by
    have : 0 ≤ π.failure := Env.pr_nonneg _ _
    rw [hs']; gcongr; push_cast; linarith
  have l₄ := (rooted_mono p π a (e₁ := collisions p q d h a) (e₂ := h / 2 ^ 256) (e₃ := Lifted.chains p π q d h a) (x := 2 * √((d : ℝ) * q / 2 ^ 256))
    (b' := NG * (e + μ + N / 2 ^ 299)) (by positivity) (show ∑ g ∈ range NG, W.euf65 true L (toStock W L (banded enc mat H E g N A.shadow)) +
      NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) ≤ _ from by
    have := sum_le_card_nsmul (range NG) _ e fun g _ => he' g
    rw [card_range, nsmul_eq_mul] at this
    have := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg NG)
    generalize (N : ℝ) / 2 ^ 299 = u
    linarith)).trans ((priced p π q d h a co).2 _ (by positivity))
  unfold Below linkTerms at main
  generalize (N : ℝ) / 2 ^ 299 = u at main l₄ ⊢
  dsimp only at main
  linarith
end Gyre.Band.Records.Lifted
