import Flurry.Proof.Base
import Flurry.Proof.Plan
import Common.Prog
import Common.Basic
import Common.Dist
import Common.Oracle
import Common.Tools.Mean
import Common.Laws
import Common.OracleGames.Proof.Mean
import Common.MLDSA
/-! # Split: sums of probabilities -/
noncomputable section
open Common
namespace Flurry.Cut
open Classical Finset Function MeasureTheory
open scoped ENNReal
variable {G : Setting} {σ α β Z : Type} {V : Z → Type}

/-- A bound by two probabilities that holds at each fixed oracle holds for drawn oracles. -/
theorem chance_le_add {p p₁ p₂ : Prog (Bytes ⊕ Own G) (Plain G) Prop}
    (h : ∀ g, mean (Common.fixed g p) ind ≤ mean (Common.fixed g p₁) ind + mean (Common.fixed g p₂) ind) :
    chance p ≤ chance p₁ + chance p₂ := by
  let _ : ∀ z, MeasurableSpace (Plain G z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (Plain G z) := fun _ => ⟨fun _ => trivial⟩
  have e : ∀ q : Prog (Bytes ⊕ Own G) (Plain G) Prop, chance q = ∫⁻ g, avg (Common.fixed g q) ind ∂whole plainLaw :=
    fun q => (mean_ind_true _).symm.trans (lazy_eq_integral plainLaw q ind fun _ => none)
  rw [e, e, e, ← lintegral_add_left (measurable_fixed p₁ ind)]
  exact lintegral_mono h

theorem fixed_state_bind (g : (z : Z) → V z) (p : StateT σ (Prog Z V) α) (k : α → StateT σ (Prog Z V) β) (s : σ) :
    Common.fixed g ((p >>= k) s) = (Common.fixed g (p s)).bind fun r => Common.fixed g (k r.1 r.2) := by
  show Common.fixed g (p s >>= fun r => k r.1 r.2) = _
  rw [fx_bind]
theorem fixed_state_pure (g : (z : Z) → V z) (a : α) (s : σ) :
    Common.fixed g ((pure a : StateT σ (Prog Z V) α) s) = PMF.pure (a, s) := rfl

theorem ends_le_add (g : (z : Bytes ⊕ Own G) → Plain G z) (c : Code G σ (Plain G)) (A : Mat)
    {W W₁ W₂ : Forgery G → Prop → Read → Mem G → σ → Prop}
    (h : ∀ f ok x m s, W f ok x m s → W₁ f ok x m s ∨ W₂ f ok x m s) (rho : Rho) (f : Forgery G) (s : Mem G × σ) :
    ends g c A W rho f s ≤ ends g c A W₁ rho f s + ends g c A W₂ rho f s := by
  simp only [ends, reading, fixed_state_bind, fixed_state_pure, mean_bind, mean_pure, ← mean_add]
  refine mean_mono _ fun r _ => ?_
  refine mean_mono _ fun r' _ => ?_
  exact (ind_mono (h _ _ _ _ _)).trans (ind_or_le _ _)

/-- Each event of a game that implies one of two others has at most the sum of their probabilities. -/
theorem game_le_add (c : Mat → Code G σ (Plain G)) (start : PMF σ) {W W₁ W₂ : Forgery G → Prop → Read → Mem G → σ → Prop}
    (h : ∀ f ok x m s, W f ok x m s → W₁ f ok x m s ∨ W₂ f ok x m s) (𝒜 : Attacker G) :
    chance (game c start W 𝒜) ≤ chance (game c start W₁ 𝒜) + chance (game c start W₂ 𝒜) := by
  refine chance_le_add fun g => ?_
  simp only [mean_game, ← mean_add]
  refine mean_mono _ fun A _ => mean_mono _ fun s0 _ => mean_mono _ fun rho _ => ?_
  simp only [worth, ← mean_add]
  exact mean_mono _ fun r _ => ends_le_add g (c A) A h rho r.1 r.2
end Flurry.Cut
