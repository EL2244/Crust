import Gyre.Band.Keyed.Quantum.Statement
import Gyre.Band.Engine.Proof.Good
import Gyre.Band.Corollary
import Gyre.Keyed.Quantum.Proof.Any
import Gyre.Keyed.Quantum.Proof.Pass
import Gyre.Late.Main
/-! # The claims, from the steps of `Gyre.Keyed.Quantum` -/
noncomputable section
namespace Gyre.Band.Keyed.Lifted
open Common Classical Finset Gyre.Engine Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted Gyre.Band.Engine Quantum Prog
open scoped BigOperators

theorem band_mean (H E) (B : Forger (.plain H E)) : (World.plain H E).env.law (Band.game _ false B) True =
    Late.worth H E (fun rho s => Circuit.Reduce.host H (rho, E rho) s) B := by
  rw [← mean_ind_true, Circuit.Reduce.band_eq]
  refine (Late.closed_mean _ _).trans ?_
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun rho _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun s _ => ?_
  rw [mean_lawWith_seq]
  erw [mean_lawWith_serve]
  refine mean_congr _ fun r _ => ?_
  simp only [Gyre.Circuit.Reduce.last, accepts_eq, pure_bind, mean_lawWith_pure, Bool.false_eq_true, if_false]; rfl
theorem starts_banded {p : Setup} {π : Primitives} (enc mat H E) (g N : ℕ) (𝒜 : Typed.Adversary p π) : Starts (.plain H E) (banded enc mat H E g N 𝒜) N :=
  fun _ => Prog.Calls.map (Late.Chain.starts_any _ H E band _ (fun _ m hm => by exact ⟨hm, fun _ => show m - 1 + 1 = m by omega⟩) _ N g _ _)
theorem byRules_of (h₀ : Splits) (h₁ : Conceals) (h₂ : Scrubs) (h₃ : Redraws) (h₄ : Follows) : ByRules := by
  intro p π _ enc mat H E 𝒜 NG N L a e₁ x e₂ e₃ hp hT hr he hL z₁ zx z₂ z₃ m
  have st (g) := starts_banded enc mat H E g N 𝒜
  refine ⟨?_, st⟩
  obtain ⟨names, ok⟩ := formats p π mat
  have r := Late.records_real (format mat) H E (Lifted.simulator enc mat band H E 𝒜) NG N good (fun rho s => Circuit.Reduce.host H (rho, E rho) s)
    Gyre.Band.Engine.ask (fun _ _ => trivial) Late.keeps Late.routes Late.step_holds Late.hooks Late.ends Late.blanks hp
    (fun a => Late.Chain.noDraw (ok.plain a)) (fun B => (World.plain H E).Pr (Band.game _ false B)) (fun _ => Env.pr_nonneg _ _)
    (fun B => (Env.ofReal_pr _ _).trans (band_mean H E B)) fun g B => middle_band H E g N good opens B
  have l := passes_any Late.keeps good enc mat H E 𝒜 a hp (fun k => (m k).1) e₃ z₃ fun k => (m k).2.2.2
  have s := (sum_le_sum (s := range NG) fun g _ => (Band.unforgeable H E N L _ (st g) hL).1).trans_eq (by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul])
  have d := down_any h₀ h₁ h₂ h₃ h₄ good enc mat H E 𝒜 NG N a hp hT hr he z₁ zx z₂ m (r.trans (add_le_add s l))
  have v := provides p.N π p.C (Typed.client enc mat band H E NG N 𝒜)
  unfold Below primitives; dsimp only; linarith
theorem againstQuantum_of (h : ByRules) : AgainstQuantum := fun p π _ enc mat H E A NG N L a q d k hp hT hr he hL caps ha =>
  (h p π enc mat H E _ NG N L a _ _ _ _ hp hT hr he hL (by unfold collisions collisionBound; positivity) (by positivity) (by positivity)
    (by unfold Typed.Lifted.chains chainBound; positivity) (meets_shadow A caps ha)).1
theorem fromHighBits_of (h : ByRules) : FromHighBits := by
  intro p π _ enc mat H E 𝒜 NG N L a n pre R e₁ x e₂ e₃ hp hT hr he hL z₁ zx z₂ z₃ m W B
  obtain ⟨b, st⟩ := h p π enc mat H E 𝒜 NG N L a e₁ x e₂ e₃ hp hT hr he hL z₁ zx z₂ z₃ m
  refine ⟨b.trans (add_le_add_right (rooted_mono p a zx ?_) _), fun g => Band.asksHigh W L N n pre R _ (st g)⟩
  have hs := Finset.sum_le_sum (s := Finset.range NG) fun g _ => (LowBits.Main.forTypicalKeys H E Stock.key L pre R n
    (toStock W L (banded enc mat H E g N 𝒜)) fun s hs => Stock.key_short hs).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  simp only [World.euf65]
  linarith
theorem rooted_le (p : Setup) (a : ℕ) {e₁ x e₂ e₃ b : ℝ} (h : 0 ≤ b + e₃ + 2 * p.N * a / 2 ^ 256 + e₂) :
    rooted p a e₁ x e₂ e₃ b ≤ e₁ + p.procs ^ 2 / 2 ^ 512 + 2 * (b + e₃ + 2 * p.N * a / 2 ^ 256 + e₂) + 2 * x ^ 2 := by
  unfold rooted; nlinarith [Real.sq_sqrt h, sq_nonneg (√(b + e₃ + 2 * p.N * a / 2 ^ 256 + e₂) - x)]
attribute [local irreducible] irregular Regularity.fine in
theorem uniformExpand_of (h : ByRules) : UniformExpand := by
  intro Ω _ _ E hE p π _ enc mat H 𝒜 NG N L a e₁ x e₂ e₃ hp hT hr he hL z₁ zx z₂ z₃ m B
  have hs : 𝔼 ω, 𝔼 rho, min 1 (N * (irregular (E ω rho) + 7 / 4 * Regularity.fine (E ω rho))) ≤ (N : ℝ) / 2 ^ 199 := by
    rw [Finset.expect_comm]
    rw [Finset.expect_congr rfl fun rho _ => hE (fun A => min 1 (N * (irregular A + 7 / 4 * Regularity.fine A))) rho,
      Finset.expect_const Finset.univ_nonempty]
    have h := Finset.expect_le_expect (s := Finset.univ) fun A _ => min_mul_le N (x := irregular A + 7 / 4 * Regularity.fine A)
    rw [← Finset.mul_expect] at h
    have h' := mul_le_mul_of_nonneg_left Band.small (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [mul_one_div] at h'
    exact h.trans h'
  have one (ω : Ω) := (h p (π ω) enc (mat ω) (H ω) (E ω) (𝒜 ω) NG N L a e₁ x e₂ e₃ hp hT hr he hL z₁ zx z₂ z₃ (m ω)).1.trans
    (add_le_add_right (rooted_le p a (by
      have a₁ : 0 ≤ ∑ g ∈ range NG, (World.plain (H ω) (E ω)).Pr (Band.game _ false (banded enc (mat ω) (H ω) (E ω) g N (𝒜 ω))) :=
        sum_nonneg fun _ _ => Env.pr_nonneg _ _
      have a₂ := (sum_le_sum (s := range NG) fun g _ => (Band.unforgeable (H ω) (E ω) N L _ (starts_banded enc (mat ω) (H ω) (E ω) g N (𝒜 ω)) hL).1).trans_eq
        (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul])
      have a₃ : (0 : ℝ) ≤ 2 * p.N * a / 2 ^ 256 := by positivity
      linarith)) _)
  have all := Finset.expect_le_expect (s := Finset.univ) fun ω _ => one ω
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg NG : (0 : ℝ) ≤ NG)
  simp only [mul_add, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at all hs' ⊢
  simp only [B]
  linarith
end Gyre.Band.Keyed.Lifted
