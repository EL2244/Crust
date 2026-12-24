import Gyre.Party.Quantum.Statement.Claim
import Gyre.Party.Quantum.Proof.Translate
import Gyre.Keyed.Quantum.Main
import Gyre.Band.Keyed.Quantum.Main
/-! # The claim on bytes from its layers -/
noncomputable section
namespace Gyre.Party.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Gyre.Party.Bridge Quantum
open scoped BigOperators

theorem jensen {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (x : ℝ) (hx : 0 ≤ x) :
    (𝔼 i, (√(u i) + x) ^ 2) ≤ (√(𝔼 i, u i) + x) ^ 2 := by
  have m0 : 0 ≤ 𝔼 i, u i := expect_nonneg fun i _ => hu i
  have c : (𝔼 i, √(u i)) ≤ √(𝔼 i, u i) := by
    apply Real.le_sqrt_of_sq_le
    have := expect_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun i => √(u i)) (fun _ => (1 : ℝ))
    simpa only [mul_one, one_pow, Real.sq_sqrt (hu _), expect_const univ_nonempty] using this
  have : (𝔼 i, (√(u i) + x) ^ 2) = (𝔼 i, u i) + 2 * x * (𝔼 i, √(u i)) + x ^ 2 := by
    rw [mul_expect, ← expect_add_distrib]
    conv_rhs => rw [← expect_const (s := (univ : Finset ι)) univ_nonempty (x ^ 2), ← expect_add_distrib]
    refine expect_congr rfl fun i _ => ?_
    rw [add_sq, Real.sq_sqrt (hu i)]; ring
  rw [this, add_sq, Real.sq_sqrt m0]; nlinarith
theorem rooted_mean {ι : Type} [Fintype ι] [Nonempty ι] (p : Setup) (a : ℕ) {e₁ x e₂ e₃ : ℝ} (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (zx : 0 ≤ x)
    (z₂ : 0 ≤ e₂) (z₃ : 0 ≤ e₃) : (𝔼 i, Gyre.Keyed.Typed.Lifted.rooted p a e₁ x e₂ e₃ (b i)) ≤ Gyre.Keyed.Typed.Lifted.rooted p a e₁ x e₂ e₃ (𝔼 i, b i) := by
  have := jensen (fun i => b i + e₃ + 2 * p.N * a / 2 ^ 256 + e₂) (fun i => by have := hb i; positivity) x zx
  simp only [Gyre.Keyed.Typed.Lifted.rooted, expect_add_distrib, Fintype.expect_const] at this ⊢
  linarith
theorem byRules_of (hS : Drawn.SeedsBy) : ByRules := by
  rintro wide p κ H E Ends 𝒜 NG N L a F G e₁ x e₂ e₃ y e ⟨ok, cd, hT, hr, sz, ha, hL⟩ z₁ zx z₂ z₃ zy m hid
  have s₁ := hS p κ H E Ends wide NG N 𝒜 a y e ok.1 ha zy hid
  have s₂ := translatesBy wide p κ H E Ends 𝒜 NG N a F G e₁ x e₂ e₃ ok cd sz z₁ m
  let 𝒯 (g : Table) := translatorOn (p := p) κ wide H E Ends g 𝒜
  have s₃ (g : Table) : Gyre.Keyed.chance p.C False (Gyre.Keyed.Typed.client enc (mat E) (suiteOf wide) H E NG N (𝒯 g)) ≤
      linkTerms κ H E wide (𝒯 g) NG N + Gyre.Keyed.Typed.Lifted.rooted p (movesOf p a G) e₁ x e₂ e₃ (keyTerms κ H E wide (𝒯 g) NG N L) ∧
      0 ≤ keyTerms κ H E wide (𝒯 g) NG N L := by
    have t := passes wide p κ H E Ends 𝒜 a F G e₁ x e₂ e₃ g ok m
    cases wide
    · refine ⟨Gyre.Keyed.Typed.Lifted.Main.byRules p _ enc (mat E) H E _ NG N L _ _ _ _ _ ok hT hr enc_injective hL z₁ zx z₂ z₃ t, ?_⟩
      have st := (Gyre.Keyed.Typed.Lifted.Main.hides p _ enc (mat E) H E _ NG N _ _ _ _ _ ok hT hr enc_injective z₁ zx z₂ z₃ t).2
      refine (sum_nonneg fun k _ => Env.pr_nonneg _ _).trans ((sum_le_sum fun k (_ : k ∈ range NG) => (Online.unforgeable H E N L _ (st k) hL).1).trans_eq ?_)
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; rfl
    · obtain ⟨b, st⟩ := Gyre.Band.Keyed.Lifted.Main.byRules p _ enc (mat E) H E _ NG N L _ _ _ _ _ ok hT hr enc_injective hL z₁ zx z₂ z₃ t
      refine ⟨b, (sum_nonneg fun k _ => Env.pr_nonneg _ _).trans ((sum_le_sum fun k (_ : k ∈ range NG) => (Band.unforgeable H E N L _ (st k) hL).1).trans_eq ?_)⟩
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; rfl
  have m₁ := expect_le_expect (s := univ) fun g _ => (s₃ g).1
  have m₂ := rooted_mean p (movesOf p a G) (e₁ := e₁) _ (fun g => (s₃ g).2) zx z₂ z₃
  rw [expect_add_distrib] at m₁
  exact s₁.trans (add_le_add_left (Real.sqrt_le_sqrt (by linarith)) _)
theorem SendsBy.calls {α : Type} {w} {P : Prog Move Move.Reply α} {a F} (h : SendsBy w P a F) : Law.Calls (fun y => !(y matches .hash _)) P a := by
  induction P generalizing a F with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    cases x
    case hash => exact ⟨Nat.zero_le _, fun r => ih r (h r)⟩
    case deliver => exact ⟨h.1, fun r => ih r (h.2.2 r)⟩
    all_goals exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Sends.calls {α : Type} {P : Prog Move Move.Reply α} {a F G} (h : Sends P a F G) : Law.Calls (fun y => !(y matches .hash _)) P a := h.1.calls
theorem masses_nonneg (p : Setup) (a : ℕ) (i) : 0 ≤ Drawn.masses p a i := by fin_cases i <;> simp only [Drawn.masses] <;> simp <;> positivity
theorem againstQuantum_of (hB : ByRules) : AgainstQuantum := by
  intro wide p κ H E Ends A NG N L a F G q d h pre caps hs
  let a' := movesOf p a G; let μ := Drawn.masses p a
  have zμ := masses_nonneg p a
  have cB (k) : (⟨A.S, A.start, fun _ => A.tree k⟩ : Attacker Unit _ _ _).Caps isHash 1 q d h := ⟨caps.1, fun _ => caps.2 k⟩
  have hide (k n) (ν : ℝ) := allClaims.2.2.1.1 _ _ _ _ _ 1 q d h (cB k) 1 n ν
  simp only [Nat.cast_one, one_mul] at hide
  have zero (k i) := hide k 0 (μ i)
  simp only [Nat.cast_zero, zero_add] at zero
  refine hB wide p κ H E Ends _ NG N L a F G _ _ _ _ _ _ pre (by unfold collided collisionBound; positivity) (by positivity) (by positivity)
    (by unfold linked chainBound; positivity) (fun i => ⟨by positivity, mul_nonneg (Nat.cast_nonneg _) (zμ i)⟩) (fun k => ⟨hs k, ?_, ?_, ?_⟩) fun k =>
      ⟨(hs k).calls, zero k 0, zero k 1, zero k 2⟩
  · have := allClaims.2.2.2.2.2.2.2.2.1 _ _ _ _ _ 1 q d h (cB k) 2 (2 * Gyre.Keyed.Typed.Lifted.busy p * a' + 2 * own p a F) (1 / 2 ^ 512) (by positivity)
    simp only [collided]; norm_num at this ⊢; exact this
  · have := hide k (own p a F) (1 / 2 ^ 256)
    simp only [div_eq_mul_inv, one_mul] at this ⊢; exact this
  · have := allClaims.2.2.2.2.2.2.2.2.2.1 _ _ _ ⟨A.S, A.start, fun _ => A.tree k⟩ isHash (fun _ => true) q d h (Gyre.Keyed.Typed.Lifted.sizes p (prims κ))
      (Gyre.Keyed.Typed.Lifted.chained p (prims κ) * a' + own p a F) (Gyre.Keyed.Typed.Lifted.parted p * a' + own p a F) (Late.share p)
      ⟨caps.1, fun _ => Gyre.Keyed.Typed.Lifted.fewer ((caps.2 k).mono (fun f u => ⟨⟨1, u⟩, Gyre.Keyed.Typed.Lifted.calls_fewer u le_rfl⟩) le_rfl le_rfl le_rfl)
        (fun x u => (Bool.and_eq_true_iff.1 u).1) le_rfl⟩ (Gyre.Keyed.Typed.Lifted.share_nonneg p) fun _ _ => le_rfl
    simp only [linked]; push_cast at this; exact this
end Gyre.Party.Lifted
