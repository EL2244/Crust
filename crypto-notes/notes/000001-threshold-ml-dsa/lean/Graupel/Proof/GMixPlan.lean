import Graupel.Proof.GLawGVFMask
import Graupel.Proof.GRunPlan
import Graupel.Proof.GateSpec
open Common Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Mldsa.LawG Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)
open Graupel.Proof.Run (Place)
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (Hidden source)
set_option synthInstance.maxSize 2048

abbrev Pairs := Mask.Pr (Fin 7) (Fin 10072)
abbrev Co := Pairs × Bool
theorem maskSpot_inj : Injective fun m : Fin 7 × Fin 12 × Bool => maskSpot m.1 m.2.1 m.2.2 := by
  intro a b; revert a b; decide +kernel
theorem exists_duo : ∃ e : Pairs ≃ Fin 2 × Spot, ∀ m, e (.inl m) = (1, maskSpot m.1 m.2.1 m.2.2) := by
  let f (m : Fin 7 × Fin 12 × Bool) : Fin 2 × Spot := (1, maskSpot m.1 m.2.1 m.2.2)
  have hf : Injective f := fun a b h => maskSpot_inj (congrArg Prod.snd h)
  have hc : Fintype.card {p // p ∉ Set.range f} = 10072 := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective hf]; simp
  exact ⟨((Equiv.ofInjective f hf).sumCongr (Fintype.equivFinOfCardEq hc).symm).trans (Equiv.Set.sumCompl _), fun m => rfl⟩
def duo : Pairs ≃ Fin 2 × Spot := exists_duo.choose
def co : Co ≃ Fin 4 × Spot where
  toFun i := (⟨2 * (duo i.1).1 + i.2.toNat, by have := i.2.toNat_le; omega⟩, (duo i.1).2)
  invFun x := (duo.symm (⟨x.1 / 2, by omega⟩, x.2), decide (x.1.val % 2 = 1))
  left_inv := fun ⟨p, b⟩ => Prod.ext (duo.symm_apply_eq.2 (Prod.ext (Fin.ext (by cases b <;> simp; omega)) rfl))
    (by cases b <;> simp)
  right_inv := fun ⟨w, s⟩ => by
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq, and_true]
    exact Fin.ext (by by_cases h : w.val % 2 = 1 <;> simp [h] <;> omega)
def mixer : Matrix Co Co ℝ := fun i j =>
  (mix (fun w s => if (w, s) = co j then 1 else 0) (co i).1 (co i).2 : ℤ) / √20480
def split : Place → Fin 11 × Fin 256
  | .inl i => (i.divNat.castAdd 6, i.modNat)
  | .inr i => (i.divNat.natAdd 5, i.modNat)
def slot (k : Fin 7) (i : Place) : Co := co.symm ((noncePlace k (split i).1).1, (noncePlace k (split i).1).2, (split i).2)
theorem place_inj : Injective fun x : Fin 7 × Fin 11 => noncePlace x.1 x.2 := by intro a b; revert a b; decide +kernel
def tries : Layout Co (Fin 7) where
  I k := univ.image (slot k)
  disj k k' h := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j, -, e⟩ := mem_image.1 hx'
    have e' := co.symm.injective e
    have : noncePlace k' (split j).1 = noncePlace k (split i).1 :=
      Prod.ext (congrArg (·.1) e') (congrArg (·.2.1) e')
    exact h (congrArg Prod.fst (place_inj (a₁ := (k', _)) (a₂ := (k, _)) this)).symm
  rep k := slot k (.inl 0)
  rep_mem k := mem_image_of_mem _ (mem_univ _)

theorem fixed0 : (0 : ℝ) ≤ 1 / 769 ^ 3 := by positivity
theorem fixed1 : (1 / 769 ^ 3 : ℝ) < 1 := by norm_num
abbrev signLaw : Signs Co := Mask.σm fixed0 fixed1
abbrev State := Gate.Hidden Co × (Fin 7 → Mask.Mk × Fin P4)
def extra (k : Fin 7) (ξ : Gate.Hidden Co) (m : Mask.Mk × Fin P4) : ℝ := Mask.κ (1 / 769 ^ 3) k ξ.1 m.1 * Rejection.noiseChance m.2.val
def weightOf (ξ : State) : ℝ := (Gate.source mixer signLaw).w ξ.1 * ∏ k, extra k ξ.1 (ξ.2 k)
def vectorOf (ξ : State) : Co → ℝ := VU.LU.x rho mixer (Mask.sub ξ.1.1 fun k => (ξ.2 k).1) ξ.1.2
abbrev Seeds := Residues × (Fin 7 × Fin 12 × Bool → Bool)
def blockOf (φ : Residues) : PlainBlock := fun j t π => stepMaps π (φ j t π)
def shifted (φ : ZP) : Fin 769 := ⟨(φ + 384).val, ZMod.val_lt _⟩
def cells (φ : Residues) (n : Fin 9) (s : Spot) : Fin 769 × Fin 769 :=
  (shifted (entry φ ⟨n % 3, by omega⟩ s ⟨n / 3, by omega⟩), shifted (entry φ ⟨n % 3, by omega⟩ s ⟨3 + n / 3, by omega⟩))
def plus (φ : Residues) (w : Fin 4) (s : Spot) : Bool := decide (signs (blockOf φ) w s = 1)
def state (ω : Seeds) : State :=
  ((fun i => match i with
      | (.inl m, true) => ω.2 m
      | i => plus ω.1 (co i).1 (co i).2,
    fun i => (cells ω.1 ⟨2 * (co i).1, by omega⟩ (co i).2, cells ω.1 ⟨2 * (co i).1 + 1, by omega⟩ (co i).2)),
  fun k => (fun i => (plus ω.1 3 (maskSpot k i false), plus ω.1 3 (maskSpot k i true)), modP4 (exponentialNoise (blockOf ω.1) k)))
def indexOf (μ : Mask.Mk) : ℕ := ∑ i : Fin 12, ((μ i).1 != (μ i).2).toNat * 2 ^ (11 - i.val)
def flat (x : Pair) : Place → ℤ := Sum.elim x.1 x.2

def Mixes : Prop := Flat mixer
def Slots : Prop := (∀ k, Injective (slot k)) ∧ ∀ k m, (Sum.inl m, true) ∉ tries.I k
def Weights : Prop := ∀ ξ, ENNReal.ofReal (weightOf ξ) = (unif Seeds).map state ξ
def Nonces : Prop := ∀ ω k i, vectorOf (state ω) (slot k i) = rho / (VU.σ * √20480) * flat (nonce (blockOf ω.1) k) i
def Masks : Prop := ∀ ω k, maskBits (blockOf ω.1) k = indexOf ((state ω).2 k).1
def Source : Prop := Mixes ∧ Slots ∧ Weights ∧ Nonces ∧ Masks
end Graupel.Proof.Plan
