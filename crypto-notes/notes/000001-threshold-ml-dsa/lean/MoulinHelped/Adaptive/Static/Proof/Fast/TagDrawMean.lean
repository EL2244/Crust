-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagDrawMean`.
import Moulin.Proof.Signer.Whole.FrameMean
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalDefs
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
section
variable {K ι : Type} [Fintype K] [AddCommGroup K] [Fintype ι] [DecidableEq ι]
theorem mean_mix (i : ι) (J : Fin 8 → Prop) [DecidablePred J] (Ψ : (ι → Fin 8 → K) → ℝ≥0∞) : avg (unif (ι → Fin 8 → K)) Ψ =
    avg (unif (ι → Fin 8 → K)) fun n => avg (unif (Fin 8 → K)) fun y => Ψ (update n i fun c => if J c then y c else n i c) := by
  let f : (ι → Fin 8 → K) × (Fin 8 → K) →+ (ι → Fin 8 → K) :=
    .mk' (fun x => update x.1 i fun c => if J c then x.2 c else x.1 i c) fun x y => funext₂ fun m c => by
      by_cases e : m = i
      · subst e; simp only [update_self, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
      · simp only [update_of_ne e, Pi.add_apply, Prod.fst_add]
  rw [← Up.mean_unif_onto f (fun n => ⟨(n, n i), ?_⟩) Ψ, Up.mean_unif_prod]
  · rfl
  · show update n i (fun c => if J c then n i c else n i c) = n
    simp only [ite_self, update_eq_self]
theorem mean_one (c : Fin 8) (ψ : K → ℝ≥0∞) : avg (unif (Fin 8 → K)) (fun y => ψ (y c)) = avg (unif K) ψ :=
  Up.mean_unif_onto (Pi.evalAddMonoidHom (fun _ : Fin 8 => K) c) (surjective_eval c) ψ
theorem mean_three (c : Fin 8) (hc : 2 ≤ c.val) (ψ : K → K → K → ℝ≥0∞) : avg (unif (Fin 8 → K)) (fun y => ψ (y 0) (y 1) (y c)) =
    avg (unif K) fun a => avg (unif K) fun b => avg (unif K) (ψ a b) := by
  let f : (Fin 8 → K) →+ K × K × K := .mk' (fun y => (y 0, y 1, y c)) fun _ _ => rfl
  refine (Up.mean_unif_onto f (fun x => ⟨fun k => if k = 0 then x.1 else if k = 1 then x.2.1 else x.2.2, ?_⟩)
    fun x => ψ x.1 x.2.1 x.2.2).trans ?_
  · have h0 : c ≠ 0 := by rintro rfl; simp at hc
    have h1 : c ≠ 1 := by rintro rfl; simp at hc
    show (_, _, _) = x
    simp [h0, h1]
  · rw [Up.mean_unif_prod]; exact congrArg _ (funext fun a => Up.mean_unif_prod _)
theorem mean_shifts (a₀ b₀ : K) (F : K → K → K) (ψ : K → K → K → ℝ≥0∞) :
    avg (unif (Fin 8 → K)) (fun e => ψ (a₀ + e 0) (b₀ + e 1) (e 6 - F (e 0) (e 1))) = avg (unif (Fin 8 → K)) fun y => ψ (y 0) (y 1) (y 4) := by
  rw [mean_three 6 (by decide) fun a b c => ψ (a₀ + a) (b₀ + b) (c - F a b), mean_three 4 (by decide),
    ← Up.mean_unif_add' a₀ fun a => avg (unif K) fun b => avg (unif K) (ψ a b)]
  refine congrArg _ (funext fun a => ?_)
  rw [← Up.mean_unif_add' b₀ fun b => avg (unif K) (ψ (a₀ + a) b)]
  exact congrArg _ (funext fun b => Up.mean_unif_sub' (F a b) _)
theorem mean_keys (i : ι) (ψ : K × K → ℝ≥0∞) : avg (unif (ι → Fin 8 → K)) (fun n => ψ (n i 6, n i 7)) = avg (unif (K × K)) ψ := by
  let f : (ι → Fin 8 → K) →+ K × K := .mk' (fun n => (n i 6, n i 7)) fun _ _ => rfl
  exact Up.mean_unif_onto f (fun x => ⟨fun _ k => if k = 6 then x.1 else x.2, rfl⟩) ψ
end
def split (x y e : Elt) : Elt := (if x.1 = 0 then y.1 else e.1 / x.1, if x.2 = 0 then y.2 else e.2 / x.2)
attribute [local irreducible] MoulinMajority.Check.instFintypeF4 MoulinMajority.instFintypeF8
theorem mean_split (x : Elt) (ψ : Elt → ℝ≥0∞) :
    (avg (unif Elt) fun y => avg (unif Elt) fun e => ψ (split x y e)) = avg (unif Elt) ψ := by
  let f : Elt × Elt →+ Elt := .mk' (fun p => split x p.1 p.2) fun p q => by
    refine Prod.ext ?_ ?_ <;> simp only [split, Prod.fst_add, Prod.snd_add] <;> split_ifs <;> first | rfl | exact add_div ..
  refine Eq.trans (Up.mean_unif_prod fun p : Elt × Elt => ψ (f p)).symm (Up.mean_unif_onto f (fun z => ⟨(z, z * x), ?_⟩) ψ)
  refine Prod.ext ?_ ?_ <;> simp only [f, AddMonoidHom.mk'_apply, split, Prod.fst_mul, Prod.snd_mul] <;> split_ifs with h <;>
    first | rfl | exact mul_div_cancel_right₀ _ h
end MoulinHelped.Adaptive.Tags
