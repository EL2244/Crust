import Freshet.Dealing.Proof.Plan
import Common.Tools.Law
import Common.Laws
/-! # The bad events are rare: `BadStep` from its parts

`BadStep` bounds `lazyChanceTO 𝒜 badR + lazyChanceT 𝒜 badL`. Each bad event splits into parts that are bounded apart:
* `HiddenRare`: a hidden value of an honest dealer read before the lazy run draws it (`hidBad`), at most
  `2 Q / q^17` for `Q = qh + qm perMove` calls;
* `SaltRare`: a root of a link between honest parties called at its salt (`saltBad`), at most `qh / 2^256`;
* `LazyRows`: false rows of a corrupt base dealer under a held deal in the lazy run, the lazy form of `RowsConsistent`;
* `TablesRare`: the other clauses of `badL` (two openings with one digest, a corrupt lot's digest met only after an
  honest party took it), 64-byte events, at most `(3 Q² + (N + 3) Q) / 2^512`. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- The traced lazy run. -/
def lRunT (𝒜 : Adversary G) : O G (LEndingT G) := do lPlayT (← sample (unif (Rho × Mat))) 𝒜
/-- The traced lazy run, then the reads of `badR` at its end. -/
def runEnd (𝒜 : Adversary G) : O G (LEndingT G × EndVals G) := do let e ← lRunT 𝒜; let r ← endReads; pure (e, r)

theorem lazyChanceT_eq (𝒜 : Adversary G) (E : LEndingT G → Prop) :
    lazyChanceT 𝒜 E = (Env.random Point.law).Pr (E <$> lRunT 𝒜) := by
  simp only [lazyChanceT, Env.Pr, Env.law_random, lRunT]

theorem lazyChanceTO_badR (𝒜 : Adversary G) :
    lazyChanceTO 𝒜 badR = (Env.random Point.law).Pr ((fun x => hidBad x.1 x.2 ∨ saltBad x.1 x.2) <$> runEnd 𝒜) := by
  simp only [lazyChanceTO, Env.Pr, Env.law_random, runEnd, lRunT, badR, _root_.map_bind, LawfulMonad.bind_assoc, map_pure,
    LawfulMonad.pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  rfl

/-- The adversary's counts: `qh` calls of oracles and `qm` other moves. -/
def AdvCounts (𝒜 : Adversary G) (qh qm : ℕ) : Prop :=
  (∀ i, (𝒜 i).Calls Move.isHash qh) ∧ ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm

/-- **Hidden values are rare.** -/
def HiddenRare : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G) (qh qm : ℕ), AdvCounts 𝒜 qh qm →
  (Env.random Point.law).Pr ((fun x => hidBad x.1 x.2) <$> runEnd 𝒜) ≤ 2 * ((qh + qm * G.perMove : ℕ) : ℝ) / (Common.q : ℝ) ^ 17
/-- **Salts are rare.** -/
def SaltRare : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G) (qh qm : ℕ), AdvCounts 𝒜 qh qm →
  (Env.random Point.law).Pr ((fun x => saltBad x.1 x.2) <$> runEnd 𝒜) ≤ (qh : ℝ) / 2 ^ 256
/-- **False rows are rare in the lazy run.** -/
def LazyRows : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G) (Q : ℕ), (∀ i, (𝒜 i).Calls Move.isDealing Q) →
  lazyChanceT 𝒜 (fun e => e.toEnding.FalseRowsC) ≤
    3 * Q * ((G.N - G.f).choose (G.f + 2) : ℝ) * (2 / (Common.q : ℝ)) ^ G.reps + 9 * (Q : ℝ) ^ 2 / 2 ^ 512
/-- **The 64-byte events are rare.** -/
def TablesRare : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G) (qh qm : ℕ), AdvCounts 𝒜 qh qm →
  lazyChanceT 𝒜 (fun e => badL e ∧ ¬ e.toEnding.FalseRowsC) ≤
    (3 * ((qh + qm * G.perMove : ℕ) : ℝ) ^ 2 + (G.N + 3) * ((qh + qm * G.perMove : ℕ) : ℝ)) / 2 ^ 512

/-- **`BadStep` from its parts.** -/
theorem badStep_of (hH : HiddenRare) (hS : SaltRare) (hR : LazyRows) (hT : TablesRare) : BadStep := by
  intro G fit 𝒜 qh qm hh hm
  have hc : AdvCounts 𝒜 qh qm := ⟨hh, hm⟩
  have hpm : 1 ≤ G.perMove := by
    have : 0 < G.perMove := by unfold Setting.perMove; positivity
    omega
  have hQ' : qh + qm ≤ qh + qm * G.perMove := by nlinarith
  -- the real run's bad event
  have e1 : lazyChanceTO 𝒜 badR ≤
      2 * ((qh + qm * G.perMove : ℕ) : ℝ) / (Common.q : ℝ) ^ 17 + (qh : ℝ) / 2 ^ 256 := by
    rw [lazyChanceTO_badR]
    exact (Env.pr_le_add_of_imp (E := Env.random Point.law) (runEnd 𝒜) fun _ _ h => h).trans
      (add_le_add (hH G fit 𝒜 qh qm hc) (hS G fit 𝒜 qh qm hc))
  -- the lazy run's bad event
  have hd : ∀ i, (𝒜 i).Calls Move.isDealing (qh + qm) := fun i =>
    Prog.Calls.of_le (fun x _ => by cases x.isHash <;> simp) ((hh i).or (hm i))
  have e2 : lazyChanceT 𝒜 badL ≤
      (3 * ((qh + qm : ℕ) : ℝ) * ((G.N - G.f).choose (G.f + 2) : ℝ) * (2 / (Common.q : ℝ)) ^ G.reps +
        9 * ((qh + qm : ℕ) : ℝ) ^ 2 / 2 ^ 512) +
        (3 * ((qh + qm * G.perMove : ℕ) : ℝ) ^ 2 + (G.N + 3) * ((qh + qm * G.perMove : ℕ) : ℝ)) / 2 ^ 512 := by
    have s := Env.pr_le_add_of_imp (E := Env.random Point.law) (lRunT 𝒜) (A := badL)
      (B := fun e => e.toEnding.FalseRowsC) (C := fun e => badL e ∧ ¬ e.toEnding.FalseRowsC)
      fun e _ h => by by_cases hf : e.toEnding.FalseRowsC; exacts [.inl hf, .inr ⟨h, hf⟩]
    rw [← lazyChanceT_eq, ← lazyChanceT_eq, ← lazyChanceT_eq] at s
    exact s.trans (add_le_add (hR G fit 𝒜 (qh + qm) hd) (hT G fit 𝒜 qh qm hc))
  -- the sum
  refine (add_le_add (add_le_add e1 e2) le_rfl).trans ?_
  set Q := qh + qm * G.perMove
  have hQr : ((qh + qm : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ'
  have hqh : (qh : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show qh ≤ Q by omega)
  have hq : (0 : ℝ) < (Common.q : ℝ) := by norm_num [Common.q]
  have hC : (0 : ℝ) ≤ ((G.N - G.f).choose (G.f + 2) : ℝ) * (2 / (Common.q : ℝ)) ^ G.reps := by positivity
  have hUN : (1 : ℝ) ≤ ((G.U * G.N * (G.Λ + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  unfold lossDeal
  have h1 : 3 * ((qh + qm : ℕ) : ℝ) * ((G.N - G.f).choose (G.f + 2) : ℝ) * (2 / (Common.q : ℝ)) ^ G.reps ≤
      3 * (Q : ℝ) * ((G.N - G.f).choose (G.f + 2) : ℝ) * (2 / (Common.q : ℝ)) ^ G.reps := by
    have := mul_le_mul_of_nonneg_right hQr hC; nlinarith
  have h2 : 9 * ((qh + qm : ℕ) : ℝ) ^ 2 / 2 ^ 512 ≤ 9 * (Q : ℝ) ^ 2 / 2 ^ 512 := by
    have : ((qh + qm : ℕ) : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hQr 2
    gcongr
  have h3 : 2 * (Q : ℝ) / (Common.q : ℝ) ^ 17 ≤ 4 * (Q : ℝ) * ((G.U * G.N * (G.Λ + 1) + 1 : ℕ) : ℝ) / (Common.q : ℝ) ^ 17 := by
    have : 2 * (Q : ℝ) ≤ 4 * (Q : ℝ) * ((G.U * G.N * (G.Λ + 1) + 1 : ℕ) : ℝ) := by nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
    gcongr
  have h4 : (qh : ℝ) / 2 ^ 256 ≤ (Q : ℝ) / 2 ^ 256 := by gcongr
  have h5 : 9 * (Q : ℝ) ^ 2 / 2 ^ 512 + (3 * (Q : ℝ) ^ 2 + (G.N + 3) * (Q : ℝ)) / 2 ^ 512 + (Q : ℝ) ^ 2 / 2 ^ 512 =
      (13 * (Q : ℝ) ^ 2 + (G.N + 3) * Q) / 2 ^ 512 := by ring
  linarith [h1, h2, h3, h4, h5]

end Freshet.Dealing
