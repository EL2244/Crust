import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Sample.Total
import Sylvanite.Proof.Math.Privacy.Blind
import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteBeta
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Protocol.ConcreteBeta
/-!
The law of the blind `β` that the concrete suite draws: it is close to a coset Gaussian about centres `ctr` that do
not depend on `μ`.
-/
namespace Sylvanite
open scoped ENNReal
open Params Privacy Sample Spec.Sample

theorem piPMF_nested {D A B α : Type} [Fintype D] [Fintype A] [Fintype B] (e : D ≃ A × B)
    (Q : D → PMF α) :
    ((piPMF fun a => piPMF fun b => Q (e.symm (a, b))).map fun k x => k (e x).1 (e x).2) =
      piPMF Q := by
  ext y
  have := map_equiv_apply (piPMF fun a => piPMF fun b => Q (e.symm (a, b)))
    ((Equiv.curry A B α).symm.trans (Equiv.arrowCongr e.symm (Equiv.refl α))) y
  refine Eq.trans this ?_
  simp only [piPMF_apply]
  rw [← e.symm.prod_comp, Fintype.prod_prod_type]; rfl

namespace Params
variable (P : Params)

/-- The centres `1/2 - i / 2^κ` for independent uniform `i < 2^κ`. -/
noncomputable def ctr (κ : ℕ) : PMF (Idx P P.Col → ℝ) :=
  (PMF.uniformOfFintype (Idx P P.Col → Fin (2 ^ κ))).map fun i x => 1 / 2 - (i x : ℕ) / 2 ^ κ

theorem ctr_support (κ : ℕ) : ∀ δ ∈ (P.ctr κ).support, ∀ x, |δ x| ≤ 1 / 2 := by
  intro δ hδ x
  obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hδ
  have h0 : (0 : ℝ) ≤ (i x : ℕ) / 2 ^ κ := by positivity
  have h1 : ((i x : ℕ) : ℝ) / 2 ^ κ ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (i x).2.le
  rw [abs_le]; constructor <;> linarith

/-- The stream and the output number that give each coefficient of `β`. -/
def betaPos : Idx P P.Col ≃ (Fin P.G × P.Blk) × Fin (P.m * (P.s * P.d)) where
  toFun x := ((x.1, x.2.1.1),
    finProdFinEquiv (x.2.1.2, finProdFinEquiv ((Neg.posEquiv P.hN).symm x.2.2)))
  invFun y := (y.1.1, (y.1.2, (finProdFinEquiv.symm y.2).1),
    Neg.posEquiv P.hN (finProdFinEquiv.symm (finProdFinEquiv.symm y.2).2))
  left_inv x := by simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv y := by simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Prod.mk.eta]

end Params

namespace Consts
variable {P : Params} (C : Consts P)

/-- The point of the coset made of the short lifts. -/
noncomputable def beta0 (P : Params) (μ : P.Blk → P.Slot → P.F) : Vec P P.Col :=
  fun γ c => Neg.ofSlots P.hN fun i => P.short (μ c.1 (slotAt P γ c.2 i))

theorem pi_beta0 (μ : P.Blk → P.Slot → P.F) : (full P).π (beta0 P μ) = μ := by
  funext b j
  show P.slots (fun g i => beta0 P μ g (b, i)) j = _
  simp only [Params.slots, beta0, Neg.slot_ofSlots, P.pi_short, slotAt]
  exact congrArg _ (P.slotPos.symm_apply_apply j)

theorem beta_eq (μ : P.Blk → P.Slot → P.F) (s : Fin P.G × P.Blk → Strm C.B) :
    C.beta μ s = (full P).T (fun x =>
      C.kOf (μ (P.betaPos x).1.2) (P.betaPos x).1.1 (s (P.betaPos x).1) (P.betaPos x).2) +
      beta0 P μ := by
  funext γ c
  refine Neg.ext_slot P.hN fun i => ?_
  show _ = Neg.slot P.hN (P.incl P.t * (coeffs P _).symm _ γ c + beta0 P μ γ c) i
  rw [beta, betaV_eq, Neg.slot_ofSlots, Neg.slot_add, incl, Neg.slot_incl_mul, beta0,
    Neg.slot_ofSlots]
  congr 2
  ext u
  rw [Neg.coeff_slot, Neg.coeff_ofCoeff,
    ← coeffs_apply (x := (γ, c, Neg.pos P.hN i u)), AddEquiv.apply_symm_apply]
  simp only [betaPos, Equiv.coe_fn_mk, ← Neg.posEquiv_apply, Equiv.symm_apply_apply]

theorem centre_close (μ : P.Blk → P.Slot → P.F) (g : Fin P.G × P.Blk) (j) :
    |((full P).T' (beta0 P μ) (P.betaPos.symm (g, j)) : ℝ) / (full P).p -
      centred (fracs P (μ g.2) g.1 j)| ≤ 1 / 2 ^ 128 := by
  obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective j
  have : (full P).T' (beta0 P μ)
      (P.betaPos.symm (g, finProdFinEquiv (c, finProdFinEquiv (i, u)))) =
      Neg.coeff (P.t' * P.short (μ g.2 (slotAt P g.1 c i))) u := by
    show coeffs P _ (mulV P _ (tz' P) (beta0 P μ)) _ = _
    rw [coeffs_apply]
    simp only [betaPos, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, Neg.posEquiv_apply,
      mulV_apply, tz', incl, beta0, Neg.incl_mul_ofSlots, Neg.coeff_ofSlots]
  rw [this]
  simp only [fracs, Equiv.symm_apply_apply, frac]
  exact (P.t'_mul_short_div _ u).symm ▸ centred_frac _ P.primep.out.pos

variable (N : Proofs P C.hashes)

/-- The concrete `β` is close to a coset Gaussian about centres that do not depend on `μ`. -/
theorem beta_close (h : cosetOk C.ladβ C.κβ (P.m * P.N) = true)
    (hB : cosetWords C.ladβ (P.m * P.N) ≤ 17 * C.B) (μ : P.Blk → P.Slot → P.F) :
    Close ((P.G * (P.e + 1) * cosetUnits C.ladβ (P.m * P.N) : ℕ) / 2 ^ 116) ((C.suite N).Dβ μ)
      (idealβ P (width C.ladβ / 2 ^ C.κβ) (P.ctr C.κβ) μ) := by
  have hN : P.m * P.N = P.m * (P.s * P.d) := congrArg _ P.hN
  rw [hN] at h hB ⊢
  have hl : C.ladβ.ok = true := by
    simp only [cosetOk, gaussOk, Bool.and_eq_true] at h; exact h.1.1.1.1.1
  have hw := width_pos hl
  have hs : 0 < width C.ladβ / 2 ^ C.κβ := by positivity
  set c : Idx P P.Col → ℝ := fun x => ((full P).T' (beta0 P μ) x : ℝ) / (full P).p with hc
  have h1 := Close.piPMF fun g : Fin P.G × P.Blk => by
    have := coset_units h le_rfl (fracs P (μ g.2) g.1) (centre_close μ g)
    rw [← piPMF_cosetIdeal _ hs, ← Strm.law_take hB] at this
    exact this
  have h2 := (h1.map fun k x => k (P.betaPos x).1 (P.betaPos x).2).map
    fun n => (full P).T n + beta0 P μ
  rw [piPMF_nested P.betaPos fun x => cosetIdeal C.κβ (width C.ladβ / 2 ^ C.κβ) (c x)] at h2
  have e1 : (C.suite N).Dβ μ = (PMF.uniformOfFintype _).map (C.beta μ) := rfl
  have e2 : idealβ P (width C.ladβ / 2 ^ C.κβ) (P.ctr C.κβ) μ =
      (piPMF fun x => cosetIdeal C.κβ (width C.ladβ / 2 ^ C.κβ) (c x)).map
        fun n => (full P).T n + beta0 P μ := by
    simp only [idealβ, ctr, PMF.bind_map, Function.comp_def,
      (full P).gauss_eq_map hs _ (pi_beta0 μ), dGaussVec_eq_piPMF fun _ => hs, cosetIdeal]
    rw [← PMF.map_bind, ← piPMF_uniform, piPMF_bind (β := fun _ => ℤ) _
      fun x (i : Fin (2 ^ C.κβ)) =>
        dGauss (width C.ladβ / 2 ^ C.κβ) (1 / 2 - (i : ℕ) / 2 ^ C.κβ - c x)]
  rw [e1, e2, ← piPMF_uniform, funext (C.beta_eq μ)]
  rw [← piPMF_map, PMF.map_comp, PMF.map_comp] at h2
  refine Close.mono h2 (le_of_eq ?_)
  simp [mul_div_assoc]

end Consts
end Sylvanite
