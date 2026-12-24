import Ml87.Quantum.Proof.HideRulesMean
import Common.Prog
import Common.Oracle
-- A copy of `Quantum.Proof.HideRulesSearch` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The rule Search, from the game of trees -/
noncomputable section
namespace Quantum.Hiding
open Classical Common MeasureTheory
open scoped ENNReal
variable {W X Z : Type} {Y : X → Type} {V : Z → Type}

/-- The game at one value w. -/
def atValue (Γ : Search.Game W V Y) (w : W) : Search.Game Unit V Y := ⟨PMF.pure (), Γ.ν, Γ.μ, fun _ => Γ.rare w⟩

theorem search_split (Γ : Search.Game W V Y) (P : Search.Player W V Y) :
    Search.chance Γ P = ∑' w, Γ.ω w * Search.chance (atValue Γ w) fun _ => P w := by
  unfold Search.chance
  refine (PMF.bind_apply ..).trans (tsum_congr fun w => congrArg _ ?_)
  symm
  refine (PMF.bind_apply ..).trans ?_
  rw [tsum_eq_single () nofun]
  exact (congrArg (· * _) (PMF.pure_apply_self ())).trans (one_mul _)

theorem search_family {Ω : Type} [MeasurableSpace Ω] {μΩ : Measure Ω} (Γ : Search.Game Unit V Y)
    {D : Prog (Search.Call Z X) (Search.Call.Reply V Y) Unit} {D' : Ω → Prog (Search.Call Z X) (Search.Call.Reply V Y) Unit}
    (hD : MeanEq μΩ D D') : Search.chance Γ (fun _ => D) = ∫⁻ g, Search.chance Γ (fun _ => D' g) ∂μΩ :=
  lazy_family hD _ (sample Γ.ω) Search.answer (fun _ => []) _

theorem search_linear {a b x : ℝ} (hx : 0 ≤ x) : (√(a * x) + 2 * √(b * x)) ^ 2 = x * (√a + 2 * √b) ^ 2 := by
  rw [Real.sqrt_mul' a hx, Real.sqrt_mul' b hx]
  have := Real.sq_sqrt hx
  calc _ = √x ^ 2 * (√a + 2 * √b) ^ 2 := by ring
  _ = _ := by rw [this]

theorem searchRule_of (br : Bridge) (bc : BridgeCounts) (gs : GameSearch) : SearchRule := by
  intro α Q R A o j q d h hA k n ε W X Z Y V Γ ε' H ok hsum fits
  set K : ℝ := (√(n + k * h : ℝ) + 2 * √(j * k * d * q : ℝ)) ^ 2 with hK
  have each (w : W) : Γ.ω w * Search.chance (atValue Γ w) (fun _ => (fun _ => ()) <$> (H w).run (A.shadow ())) ≤
      Γ.ω w * ε' w * .ofReal K := by
    by_cases hw : Γ.ω w = 0
    · simp [hw]
    have fin : ε' w ≠ ⊤ := fun e => by
      have := (ENNReal.le_tsum w).trans hsum
      rw [e, ENNReal.mul_top hw] at this
      exact ENNReal.ofReal_ne_top (top_le_iff.1 this)
    have : Nonempty α := by
      obtain ⟨r, _⟩ := (lazy (V := Search.Both V Y) (fun | .inl z => Γ.ν z | .inr x => Γ.μ x)
        (((H w).run (A.shadow ())).serve Search.answer []) fun _ => none).support_nonempty
      exact ⟨r.1⟩
    obtain ⟨Ω, mΩ, μΩ, hP, T, hT, hM⟩ := br Q _ α R _ A (H w) o _ (Law.Plain o · j) k q d h (fits w).1 hA
      (fun f hf => ⟨j, hf⟩)
    have hD : MeanEq μΩ ((H w).run (A.shadow ())) fun g => (T g).shadow A.start := hM
    rw [search_family _ (hD.map fun _ => ()), mul_assoc]
    refine mul_le_mul_right ((lintegral_mono (g := fun _ => ε' w * .ofReal K) fun g => ?_).trans (by simp)) _
    have caps := caps_of_skel ((hT g).1.mono (ok' := fun f => Law.Plain _ f (j * k)) (fun f' ⟨f, s, v, hf, e⟩ =>
      e ▸ bc.1 _ _ _ _ _ (H w) o _ j k f s v (fits w).1 hf) le_rfl le_rfl le_rfl) ((hT g).2.2 _ n (fits w))
    have key := gs X Z Y V (atValue Γ w) (ε' w).toReal A.S ((T g).mapOut fun _ => ()) A.start (j * k) q d (n + k * h)
      ENNReal.toReal_nonneg hA.1 (fun _ x => by rw [ENNReal.ofReal_toReal fin]; exact ok w x)
      (caps_mapOut (fun _ => ()) caps)
    rw [shadow_mapOut, search_linear ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal fin] at key
    push_cast at key
    exact key
  rw [search_split]
  refine (ENNReal.tsum_le_tsum each).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left hsum _).trans ?_
  rcases le_total ε 0 with he | he
  · simp [ENNReal.ofReal_of_nonpos he]
  · rw [search_linear he, ENNReal.ofReal_mul he]
end Quantum.Hiding
