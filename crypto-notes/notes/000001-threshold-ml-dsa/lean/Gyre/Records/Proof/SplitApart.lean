import Gyre.Records.Proof.Defs
import Gyre.Keyed.Proof.ServiceBase
/-! # The link keys differ, except with the chance that two of them clash -/
noncomputable section
namespace Gyre.Records
open Common Classical Function
open Gyre.Engine (Setup)
open scoped ENNReal
variable {α : Type} {n : ℕ}

/-- Two places of independent draws are two independent draws. -/
theorem mean_each_pair (l : PMF α) {i j : Fin n} (h : i ≠ j) (g : α → α → ℝ≥0∞) :
    mean (each n fun _ => l) (fun v => g (v i) (v j)) = mean l fun a => mean l fun b => g a b := by
  rw [mean_each_update _ i]
  refine mean_congr _ fun a _ => ?_
  rw [mean_each_update _ j]
  simp [update_of_ne h, update_of_ne h.symm]
/-- A union bound over the pairs of places. -/
theorem mean_each_clash {β : Type} (l : PMF α) (f : α → β) :
    mean (each n fun _ => l) (fun v => ind (¬ Injective fun i => f (v i))) ≤
      n ^ 2 * mean l fun a => mean l fun b => ind (f a = f b) := by
  calc _ ≤ mean (each n fun _ => l) fun v => ∑ x ∈ Finset.univ.offDiag, ind (f (v x.1) = f (v x.2)) := by
        refine mean_mono _ fun v _ => (ind_mono fun h => ?_).trans (ind_exists_mem_le _ _)
        obtain ⟨i, j, e, ne⟩ := not_injective_iff.1 h
        exact ⟨(i, j), by simpa using ne, e⟩
    _ = ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, mean l fun a => mean l fun b => ind (f a = f b) := by
        rw [mean_sum]
        exact Finset.sum_congr rfl fun x hx => mean_each_pair l (Finset.mem_offDiag.1 hx).2.2 fun a b => ind (f a = f b)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
        gcongr
        exact_mod_cast Nat.sub_le _ _
/-- The link keys of the seeds differ, except with the chance of a clash for each pair of slots. -/
theorem seeds_apart (p : Setup) (π : Primitives) :
    mean (Env.closed.law (seeds (n := p.N) π)) (fun z => ind (¬ z.Apart)) ≤ ENNReal.ofReal (π.slots ^ 2 * π.clash) := by
  have e : Env.closed.law (seeds (n := p.N) π) = Keyed.dist (seeds π) := Env.law_fixed _ _
  have c : ENNReal.ofReal π.clash =
      mean (Keyed.dist π.kem.keygen) fun a => mean (Keyed.dist π.kem.keygen) fun b => ind (a.1 = b.1) := by
    rw [Primitives.clash, Keyed.pr_closed, ENNReal.ofReal_toReal (mean_ne_top _ ind_le_one)]
    simp only [Keyed.dist_bind, mean_bind, Keyed.dist_pure, mean_pure]
  rw [e, ENNReal.ofReal_mul (by positivity), c, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  simp only [seeds, Keyed.dist_bind, mean_bind, Keyed.dist_pure, mean_pure, Seeds.Apart, mean_const, Keyed.dist_each]
  exact mean_each_clash _ _
end Gyre.Records
