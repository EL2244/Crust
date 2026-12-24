import SeedEngine.Proof.Game.SwapLaws
/-! Two families of hosts on one public state, with hidden values that a bijection matches. -/
noncomputable section
namespace SeedEngine.Proof.Game.Paper
open Common Finset Function Classical Swap
open scoped ENNReal

section Twin
variable {Q α σ σ' Ω U Z : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] [Fintype U] [Nonempty U]
  {h : (c : Q) → σ → PMF (R c × σ)} {h' : Ω × U → (c : Q) → σ' → PMF (R c × σ')} {plug : Z → Ω → σ} {plug' : Z → Ω × U → σ'}
  {Inv : Z → Prop} {Match : Z → Ω → Ω × U → Prop}

theorem mean_mul_mean {A B : Type} (p : PMF A) (w : A → ℝ≥0∞) (κ : A → PMF B) (V : A → B → ℝ≥0∞) :
    mean p (fun a => w a * mean (κ a) (V a)) = ∑' y, mean p fun a => w a * κ a y * V a y := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]

/-- If matched values get the same answers and public states, and later matches refine earlier ones, the runs agree. -/
theorem twin_run (fair : ∀ z, Inv z → ∃ β : Equiv.Perm (Ω × U), ∀ y, Match z y.1 (β y))
    (step : ∀ c z, Inv z → ∃ (κ : Ω → PMF (R c × Z)) (κ' : Ω × U → PMF (R c × Z)),
      (∀ a, h c (plug z a) = (κ a).map fun y => (y.1, plug y.2 a)) ∧
      (∀ ω, h' ω c (plug' z ω) = (κ' ω).map fun y => (y.1, plug' y.2 ω)) ∧ (∀ a ω, Match z a ω → κ a = κ' ω) ∧
      ∀ a, ∀ y ∈ (κ a).support, Inv y.2 ∧ ∀ a ω, Match y.2 a ω → Match z a ω)
    (g : α → ℝ≥0∞) (p : Prog Q R α) (z : Z) (hz : Inv z) (w : Ω → ℝ≥0∞) (w' : Ω × U → ℝ≥0∞)
    (hw : ∀ a ω, Match z a ω → w a = w' ω) :
    mean (unif Ω) (fun a => w a * mean (lawWith h p (plug z a)) fun r => g r.1) =
      mean (unif (Ω × U)) fun ω => w' ω * mean (lawWith (h' ω) p (plug' z ω)) fun r => g r.1 := by
  induction p generalizing z w w' with
  | ret x =>
    obtain ⟨β, hβ⟩ := fair z hz
    simp only [lawWith, mean_pure]
    rw [← mean_unif_equiv β fun ω => w' ω * g x, mean_unif_prod]
    refine mean_congr _ fun a _ => ?_
    exact (mean_const _ _).symm.trans (mean_congr _ fun u _ => congrArg (· * g x) (hw _ _ (hβ (a, u))))
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_congr _ fun a _ => (mean_mul l _ _).symm, mean_congr (unif (Ω × U)) fun a _ => (mean_mul l _ _).symm, mean_comm,
      mean_comm (unif (Ω × U))]
    exact mean_congr _ fun b _ => ih b z hz w w' hw
  | ask c k ih =>
    obtain ⟨κ, κ', e, e', same, next⟩ := step c z hz
    obtain ⟨β, hβ⟩ := fair z hz
    simp only [lawWith, mean_bind, e, e', mean_map]
    rw [mean_mul_mean, mean_mul_mean]
    refine tsum_congr fun y => ?_
    by_cases n : ∃ a, y ∈ (κ a).support
    · obtain ⟨a, ha⟩ := n
      obtain ⟨i, r⟩ := next a y ha
      exact ih y.1 y.2 i _ _ fun a ω m => by rw [hw a ω (r a ω m), same a ω (r a ω m)]
    · have zero (a) : κ a y = 0 := (PMF.apply_eq_zero_iff _ _).2 fun k => n ⟨a, k⟩
      have zero' (ω) : κ' ω y = 0 := by
        have := hβ (β.symm ω)
        rw [β.apply_symm_apply] at this
        rw [← same _ _ this, zero]
      simp only [zero, zero', mul_zero, zero_mul, mean_const]
end Twin

/-- Values at the places `S` change places with a table. -/
theorem exists_swap {A I : Type} {V : I → Type} {D : Type} (ρ : A → D) {J S : I → Prop} (hS : ∀ i, S i → J i) (f : A → ∀ i, V i)
    (h : ∀ a, OneOne (fun b => ρ b = ρ a) J f) :
    ∃ β : A × (∀ i, V i) → A × (∀ i, V i), Involutive β ∧ ∀ y, ρ y.1 = ρ (β y).1 ∧ ∀ i, S i → f y.1 i = (β y).2 i := by
  choose pre hpre using fun a => (h a).surj
  refine ⟨fun y => (pre y.1 fun i => if S i then y.2 i else f y.1 i, fun i => if S i then f y.1 i else y.2 i), fun y => ?_,
    fun y => ⟨(hpre _ _).1.symm, fun i hi => by simp only [if_pos hi]⟩⟩
  refine Prod.ext ((h y.1).inj _ _ ((hpre _ _).1.trans (hpre _ _).1) rfl fun i hi => ?_) (funext fun i => ?_)
  · rw [(hpre _ _).2 i hi]
    split_ifs with s
    · exact if_pos s
    · exact ((hpre _ _).2 i hi).trans (if_neg s)
  · dsimp only
    split_ifs with s
    · rw [(hpre _ _).2 i (hS i s), if_pos s]
    · rfl

end SeedEngine.Proof.Game.Paper
