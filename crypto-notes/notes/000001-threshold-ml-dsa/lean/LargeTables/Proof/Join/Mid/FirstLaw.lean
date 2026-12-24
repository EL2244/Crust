import LargeTables.Proof.Join.Mid.Defs
import Common.Tools.Product

/-! # The first batch: the law of the key as the image of a uniform draw -/
noncomputable section
namespace LargeTables.Run.Over.First
open Common Common.KeyOnly Common.Subgaussian Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinCores.Circuits (Bit)
variable {p : Profile} {F : Frame p}

theorem pi_unif {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] [i : Fintype (ι → β)] [Nonempty (ι → β)] :
    pi (fun _ : ι => unif β) = unif (ι → β) :=
  PMF.ext fun y => by
    rw [unif_apply, Subsingleton.elim i Pi.instFintype]
    simp [pi_apply, unif_apply, ENNReal.inv_pow]

variable (F) in
/-- The bits of all coefficients, and the coordinates of the seed. -/
abbrev Raw := (Entry → Fin F.key.drawn → F.bits.A) × (Fin F.bits.d → F.bits.P)
/-- A coefficient from its bits. -/
def coef (r : Fin F.key.drawn → F.bits.A) : ℤ := (F.key.value fun b => ((r b).val : Bit) : ℤ) - 4
def decode (r : Raw F) : Rho × Pair := (F.seed (F.toK (F.bits.glue r.2)), fun i => coef (r.1 (.inl i)), fun i => coef (r.1 (.inr i)))

theorem unif_cast {N : ℕ} [NeZero N] (h : N = 2) : (unif (ZMod N)).map (fun a => (a.val : Bit)) = unif Bit := by
  subst h
  have : (fun a : ZMod 2 => (a.val : Bit)) = id := funext fun a => ZMod.natCast_zmod_val a
  rw [this, PMF.map_id]

theorem law_coef : (unif (Fin F.key.drawn → F.bits.A)).map coef =
    (unif (Fin F.key.drawn → Bit)).map fun b => (F.key.value b : ℤ) - 4 := by
  have e : (unif (Fin F.key.drawn → F.bits.A)).map (fun r b => ((r b).val : Bit)) = unif (Fin F.key.drawn → Bit) := by
    rw [← pi_unif, ← pi_map (fun _ => unif F.bits.A) fun _ a => (a.val : Bit), ← pi_unif]
    exact congrArg pi (funext fun _ => unif_cast F.downL.size.2.2)
  rw [← e, PMF.map_comp]; rfl

theorem law_seed : (unif (Fin F.bits.d → F.bits.P)).map (fun y => F.seed (F.toK (F.bits.glue y))) = unif Rho := by
  have := unif_map_equiv ((F.bits.whole.equivFun.symm.toEquiv.trans F.toK.toEquiv).trans F.seed)
  refine Eq.trans (congrArg (PMF.map · _) (funext fun y => ?_)) this
  simp [Kind.glue, Module.Basis.equivFun_symm_apply]

theorem law_decode : (unif (Raw F)).map decode = drawnKey F := by
  refine ext_mean fun φ => ?_
  have pair : (unif (Entry → Fin F.key.drawn → F.bits.A)).map (fun r => ((fun i => coef (r (.inl i)), fun i => coef (r (.inr i))) : Pair)) =
      indep₂ (fun _ => (unif (Fin F.key.drawn → F.bits.A)).map coef) fun _ => (unif (Fin F.key.drawn → F.bits.A)).map coef := by
    refine ext_mean fun ψ => ?_
    rw [← pi_unif, pi_sum]
    simp only [indep₂, ← pi_eq_each, pi_map (fun _ => unif (Fin F.key.drawn → F.bits.A)) fun _ => coef, mean_bind, mean_map, mean_bind', mean_pure',
      Sum.elim_inl, Sum.elim_inr]
  simp only [drawnKey, mean_bind', mean_pure', ← law_coef, ← pair, ← law_seed (F := F), mean_map, mean_unif_prod]
  exact mean_comm _ _ _

end LargeTables.Run.Over.First
