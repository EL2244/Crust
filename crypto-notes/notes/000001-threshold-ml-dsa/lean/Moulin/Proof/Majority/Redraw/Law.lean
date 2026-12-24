import Moulin.Proof.Engine.BaseEachLaw
import Moulin.Proof.Engine.Inner
import Moulin.Proof.First.Mean
import Moulin.Proof.Majority.Redraw.Plan
import MoulinMajority.Model.CheckField
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinMajority.Check
open Classical Finset
open scoped ENNReal
variable {α β : Type}

theorem mean_given_eq {π : PMF β} {C : β → Prop} (h : ∃ u, C u ∧ u ∈ π.support) (g : β → ℝ≥0∞) :
    mean (given π C) g = ∑' u, if C u then π u * (mean π fun x => if C x then 1 else 0)⁻¹ * g u else 0 := by
  obtain ⟨u, hu, hu'⟩ := h
  refine tsum_congr fun a => ?_
  rw [given_apply ⟨u, hu', hu⟩]
  split_ifs <;> simp

theorem balance : Balance := by
  intro Ω U μ π K C Ψ φ ψ some swap
  let D : Set (Ω × U) := {p | K p.1 ∧ C p.1 p.2}
  let term (g : Ω → U → ℝ≥0∞) (p : Ω × U) : ℝ≥0∞ :=
    μ p.1 * π p.2 * (mean π fun x => if C p.1 x then 1 else 0)⁻¹ * g p.1 p.2
  have sum (g : Ω → U → ℝ≥0∞) : ∑' ω, μ ω * (if K ω then mean (given π (C ω)) (g ω) else 0) = ∑' p, D.indicator (term g) p := by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun ω => ?_
    split_ifs with hK
    · rw [mean_given_eq (some ω hK), ← ENNReal.tsum_mul_left]
      refine tsum_congr fun u => ?_
      by_cases hC : C ω u <;> simp [D, term, hK, hC, mul_assoc]
    · simp [D, hK]
  have left : ∑' ω, μ ω * (if K ω then φ ω else 0) = ∑' p, D.indicator (term fun ω _ => φ ω) p := by
    rw [← sum fun ω _ => φ ω]; simp only [mean_const]
  have inj : Function.Injective fun p : D => Ψ p.1 := fun p q e => Subtype.ext <| by
    have hp := (swap p.1.1 p.1.2 p.2.1 p.2.2).2.2.2.2.2
    have hq := (swap q.1.1 q.1.2 q.2.1 q.2.2).2.2.2.2.2
    exact hp.symm.trans ((congrArg Ψ e).trans hq)
  rw [left, sum, ← _root_.tsum_subtype]
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (ENNReal.tsum_comp_le_tsum_of_injective inj _)
  obtain ⟨hK, hC, same, mass, le, -⟩ := swap p.1.1 p.1.2 p.2.1 p.2.2
  rw [Set.indicator_of_mem (show Ψ p.1 ∈ D from ⟨hK, hC⟩)]
  simp only [term]
  rw [show Ψ p.1 = Ψ (p.1.1, p.1.2) from rfl, same, mass]
  exact mul_le_mul_right le _

theorem pair_apply (p : PMF α) (q : PMF β) (a : α) (b : β) :
    (p >>= fun a => q >>= fun b => pure (a, b) : PMF (α × β)) (a, b) = p a * q b := by
  show (p.bind fun a => q.map (a, ·)) (a, b) = _
  rw [PMF.bind_apply, tsum_eq_single a fun a' ha => by
    rw [Base.map_apply_out (fun b' e => ha (congrArg Prod.fst e)), mul_zero]]
  rw [Base.map_apply_inj (Prod.mk_right_injective a)]

end MoulinMajority.Check
