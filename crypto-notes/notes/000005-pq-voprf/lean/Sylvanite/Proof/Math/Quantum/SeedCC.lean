import Sylvanite.Proof.Math.Quantum.ACC
import Sylvanite.Proof.Math.Quantum.Seed
/-! Answers under a fresh secret seed are as good as coins, in every quantum context. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Sd : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α : Type} {M : Reg Q} {TL TK : ℕ}

/-- The law of the result when every call gets a fresh uniform answer. -/
noncomputable def freshLaw (c : Comp Q R α) : PMF α :=
  (c.run (fun q (u : Unit) => (unif R q).map (·, u)) ()).map Prod.fst

theorem fresh_fst (c : Comp Q R α) : (fresh c).map Prod.fst = freshLaw c := by
  induction c with
  | pure a => simp [fresh, freshLaw, PMF.pure_map]
  | query q k ih =>
    simp only [fresh, freshLaw, PMF.map_bind, PMF.map_comp, run_query, PMF.bind_map] at ih ⊢
    exact congrArg _ (funext ih)
  | sample p k ih =>
    simp only [fresh, freshLaw, PMF.map_bind, run_sample] at ih ⊢
    exact congrArg _ (funext ih)

/-- The loss in amplitude for one seed. -/
noncomputable def seedErr (Sd : Type) [Fintype Sd] (TL TK : ℕ) : ℝ≥0∞ :=
  2 * rt (TL / Fintype.card Sd) + 2 * TK * rt (1 / Fintype.card Sd)

theorem seedErr_mono [Fintype Sd] {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    seedErr Sd a b ≤ seedErr Sd a' b' := by
  unfold seedErr; gcongr; exact rt_mono (by gcongr)

theorem seed_ACC [Fintype Sd] [Nonempty Sd] (seedOf : Q → Option Sd) {F : Sd → Comp Q R α}
    {μ : PMF α} {n : ℕ} (hs : ∀ s, Within (F s) {q | seedOf q = some s})
    (_hn : ∀ s, (F s).QBound n) (hμ : ∀ s, freshLaw (F s) = μ) :
    ACC (M := M) (fun q => seedOf q ≠ none) (seedErr Sd TL TK) TL TK
      (coin (PMF.uniformOfFintype Sd) >>= fun s => hon (F s)) (coin μ) := by
  have hμ' := fun s => (fresh_fst (F s)).trans (hμ s)
  exact ⟨fun γ K hK g hg L ψ h => (seed_amp seedOf hs hμ' hK hg h).1,
    fun γ K hK g hg L ψ h => (seed_amp seedOf hs hμ' hK hg h).2⟩

end Sylvanite.Quantum
