import Graupel.Flat.Proof.Peeks.Defs
import Graupel.Proof.Fit.Source
import Common.Tools.Given
/-! # Flat Graupel: a block, given its hidden state -/
noncomputable section
namespace Graupel.Flat.Peeking
open Classical Finset Function Common Graupel.Rejection Graupel.Rejection.Fit Graupel.Rejection.Abstract Graupel.Proof
open Graupel.Proof.Plan Mldsa.LawG.VG
set_option synthInstance.maxSize 2048

section
variable {α β γ δ : Type}
theorem map_chance (p : PMF α) (f : α → β) (b : β) : p.map f b = chance p (f · = b) := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
/-- A draw splits into the value of a function and a draw given that value. -/
theorem bind_fibre (p : PMF α) (f : α → γ) : (p.map f).bind (fun v => given p fun x => f x = v) = p := by
  refine PMF.ext fun x => ?_
  rw [← mean_ind_eq, mean_bind, ← mean_ind_eq p]
  have e (v : γ) : p.map f v * mean (given p fun y => f y = v) (fun b => ind (b = x)) =
      mean p fun y => if f y = v then ind (y = x) else 0 := by
    have := mul_mean_given p (fun y => f y = v) (fun b => ind (b = x))
    rw [map_chance, chance]
    convert this using 2
  rw [mean, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f y) fun v hv => if_neg hv.symm, if_pos rfl]
/-- A value that `f` fixes leaves the draw given `f`. -/
theorem map_fibre (p : PMF α) (f : α → γ) (g : α → β) (n : γ → β) (h : ∀ a, g a = n (f a)) (c : α → δ) :
    p.map (fun a => (g a, c a)) = (p.map f).bind fun v => ((given p fun x => f x = v).map c).map (n v, ·) := by
  conv_lhs => rw [← bind_fibre p f, PMF.map_bind]
  refine bind_congr_support _ fun v hv => ?_
  rw [PMF.map_comp]
  refine bind_congr_support _ fun a ha => ?_
  have e : f a = v := given_passes (test := fun x => f x = v) (by rwa [PMF.mem_support_iff, map_chance] at hv) ha
  simp only [Function.comp_apply, h a, e]
end

theorem paired_apply (m : PMF ℕ) (a : Coins) : paired m a = heads a.1 * m a.2 := by
  obtain ⟨e, r⟩ := a
  rw [paired, PMF.bind_apply, tsum_eq_single e fun e' he => by simp [PMF.map_apply, he.symm]]
  simp [PMF.map_apply]

/-- The distribution of the mask bits given the hidden state. -/
def bitsGiven (ξ : Hidden Coordinate) (k : Fin 7) : PMF ℕ :=
  (given (unif Draw) (Fit.hidden · = ξ)).map fun ω => maskBits (plain ω.1) k
theorem bitsGiven_eq (ξ k r) : (bitsGiven ξ k r).toReal = chanceGiven ξ (maskBits · k = r) := by
  rw [bitsGiven, map_chance, chanceGiven]
theorem maskBits_lt (ω : Draw) (k) : maskBits (plain ω.1) k < 2 ^ 12 :=
  ((lam_val _).trans (masks ω k).symm).ge.trans_lt (lam ((state ω).2 k).1).2
theorem bitsGiven_even (ξ k) : NearEven (bitsGiven ξ k) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [bitsGiven, PMF.map_apply]
    exact ENNReal.tsum_eq_zero.2 fun ω => if_neg fun e => absurd (maskBits_lt ω k) (not_lt.2 (hr.trans_eq e))
  · rw [bitsGiven_eq]; exact maskNearUniform ξ k r hr

theorem nonce_eq {ω ω' : Draw} (h : Fit.hidden ω = Fit.hidden ω') : nonce (plain ω.1) = nonce (plain ω'.1) := funext fun k => by
  have e (p) : flat (nonce (plain ω.1) k) p = flat (nonce (plain ω'.1) k) p := by
    have := (x_slot ω k p).symm.trans (h ▸ x_slot ω' k p)
    exact_mod_cast mul_left_cancel₀ grain_pos.ne' this
  exact Prod.ext (funext fun i => e (.inl i)) (funext fun i => e (.inr i))

theorem coins_given (ξ) : (given (unif Draw) (Fit.hidden · = ξ)).map (fun ω => coinsOf (plain ω.1)) =
    each 7 fun k => paired (bitsGiven ξ k) := by
  refine PMF.ext fun v => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  have e : (fun b => coinsOf b = v) = fun b => ∀ k, modP4 (exponentialNoise b k) = (v k).1 ∧ maskBits b k = (v k).2 :=
    funext fun b => propext (funext_iff.trans (forall_congr' fun k => Prod.ext_iff))
  have i := independent ξ (fun k => (v k).1) fun k => (v k).2
  rw [← e, chanceGiven] at i
  rw [map_chance, i, each_apply, ENNReal.toReal_prod]
  refine prod_congr rfl fun k _ => ?_
  rw [paired_apply, ENNReal.toReal_mul, bitsGiven_eq, headLaw_eq, residue_self]

theorem splits : Splits := by
  refine ⟨Hidden Coordinate, (unif Draw).map Fit.hidden, fun ξ => nonce (plain (invFun Fit.hidden ξ).1), bitsGiven,
    bitsGiven_even, ?_⟩
  rw [← block_eq, PMF.map_comp]
  refine (map_fibre (unif Draw) Fit.hidden (fun ω => nonce (plain ω.1)) (fun ξ => nonce (plain (invFun Fit.hidden ξ).1))
    (fun ω => nonce_eq (invFun_eq ⟨ω, rfl⟩).symm) fun ω => coinsOf (plain ω.1)).trans ?_
  simp only [coins_given]
end Graupel.Flat.Peeking
