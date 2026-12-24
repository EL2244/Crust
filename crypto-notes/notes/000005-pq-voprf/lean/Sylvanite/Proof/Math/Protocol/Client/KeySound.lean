import Sylvanite.Proof.Math.Protocol.Client.GameCost
/-!
Lemmas for the key validation bound: the chance that two different queries in a random-oracle table read as one value,
and the chance of one value under a uniform law.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure bind
open Privacy Suite Client

section
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {V : Type} (v : (Σ q, R q) → Option V)

/-- Two different queries whose entries read as one value. -/
def Collides (L : Log Q R) : Prop :=
  ∃ x ∈ L, ∃ y ∈ L, x.1 ≠ y.1 ∧ ∃ a, v x = some a ∧ v y = some a

theorem collides_le {ε : ℝ≥0∞} (h : ∀ q a, Pr (unif R q) (fun r => v ⟨q, r⟩ = some a) ≤ ε)
    {α} {c : Comp Q R α} {T : ℕ} (hc : c.QBound T) :
    Pr (c.run (ro (unif R)) []) (fun o => Collides v o.2) ≤ T * (T * ε) := by
  refine le_trans (Pr_mono _ fun o _ h => ⟨o.2, List.suffix_refl _, h⟩)
    (hazard_nil (unif R) (Collides v) _ T (fun L q hL hl _ => ?_) hc (by simp [Collides]))
  refine le_trans (Pr_mono _ (F := fun r => ∃ y ∈ L, ∃ a, v y = some a ∧ v ⟨q, r⟩ = some a) ?_)
    ((pr_exists_mem_le _ _ _ ε fun y _ => ?_).trans (by gcongr))
  · rintro r - ⟨x, hx, y, hy, ne, a, e, e'⟩
    rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
    · exact absurd rfl ne
    · exact ⟨y, hy, a, e', e⟩
    · exact ⟨x, hx, a, e, e'⟩
    · exact absurd ⟨x, hx, y, hy, ne, a, e, e'⟩ hl
  · cases e : v y with
    | none => exact (pr_eq_zero (by simp)).le.trans zero_le
    | some a => exact le_trans (Pr_mono _ (by simp)) (h q a)
end

theorem pr_uniform_eq {α} [Fintype α] [Nonempty α] (a : α) :
    Pr (PMF.uniformOfFintype α) (· = a) ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [Pr_eq_tsum, tsum_eq_single a] <;> simp +contextual

end Sylvanite
