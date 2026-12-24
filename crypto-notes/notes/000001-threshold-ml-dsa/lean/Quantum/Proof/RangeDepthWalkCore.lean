import Quantum.Proof.RangeDepthWalkTree
import Common.Oracle
import Common.Prog
/-! # The start of the walk, and the statement Core -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep
namespace Walk
open Classical Common Matrix Finset
variable {C Y U A α : Type} [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype A] {S : Regs}
  (a : C → Y → A) (ψ : S.Basis → ℂ)

/-- The ideal state with an empty database. -/
def first : Ideal S.Basis C Y U → ℂ := fun j => if j.2 = fun _ => none then ψ j.1 else 0
/-- The joint state before any call. -/
def flat : Joint S.Basis C Y U A := fun b _ => ψ b / (√(Fintype.card (A → U)) : ℝ) / (√(Fintype.card (C → Y)) : ℝ)
theorem thin_first : Thin 0 (first (C := C) (Y := Y) (U := U) ψ) := by
  intro j hj
  have e : j.2 = fun _ => none := by by_contra e; exact hj (if_neg e)
  refine ⟨fun x x' p p' h => ?_, ?_⟩
  · rw [e] at h; cases h
  · simp [e]
theorem len_first : len (first (C := C) (Y := Y) (U := U) ψ) = √(mass ψ) := by
  unfold len mass
  rw [Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single fun _ => none] <;> simp +contextual [first]
theorem dist_first (hR : RotBasic) (h0 : RotStart) : dist (U := U) a (flat ψ) (first ψ) = 0 := by
  have e := h0 S.Basis C Y U A fun b _ => ψ b / (√(Fintype.card (A → U)) : ℝ)
  have i := (hR _ (genR fun _ => univ : Matrix (Real S.Basis C Y U A) _ ℂ) 0 0 (-(Real.pi / 2))).2.1
  rw [neg_neg] at i
  have : comp (flat (A := A) (C := C) (Y := Y) (U := U) ψ) = iota a *ᵥ first ψ := by
    unfold comp flat
    rw [← e, mulVec_mulVec, i]
    funext j
    simp only [mulVec, dotProduct, one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [sum_eq_single (j.1, lift a j.2.1 j.2.2)]
    · by_cases h : j.2.1 = fun _ => none
      · have : lift a (fun _ => none) j.2.2 = fun _ => none := rfl
        simp [iota, first, h, this, div_eq_mul_inv, mul_comm]
      · have : ¬ lift a j.2.1 j.2.2 = fun _ => none := fun e => h (funext fun c => by simpa [lift] using congrFun e c)
        simp [first, h, this]
    · intro j' _ hj; simp [iota, hj]
    · simp
  simp [dist, this, len]
theorem chance_eq (E : α → Prop) {t : Tree S C (fun _ => Y × U) α} {enc q d N}
    (c : t.Caps (fun _ => true) (Once (fun _ => true) enc) q d N) (h : mass ψ = 1) :
    chance a (t.shadow ψ) E = P a E t (flat ψ) := by
  unfold chance P Range.avg
  rw [sum_div]
  refine sum_congr rfl fun w _ => ?_
  have e : (fun b => flat (A := A) (C := C) (Y := Y) (U := U) ψ b w) =
      ((1 : ℂ) / (√(Fintype.card (A → U)) : ℝ) / (√(Fintype.card (C → Y)) : ℝ)) • ψ := by
    funext b; simp only [flat, Pi.smul_apply, smul_eq_mul]; ring
  have t1 : Range.table (answers a w) = fixedHost (R := fun _ => Y × U) (answers a w) := rfl
  rw [e, real_smul, t1, mean_eq_form _ (fun _ => Range.eval (answers a w)) _ c ?_ h, ← (real_form _ _ E c _).2,
    ENNReal.toReal_ofReal (real_form _ _ E c _).1, Fintype.card_prod]
  · simp only [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, one_pow,
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) _)]
    push_cast; ring
  · rintro f s ⟨x, _, rfl⟩
    rw [lawWith, fixedHost, PMF.pure_bind, lawWith]; rfl
end Walk
open _root_.Quantum.Deep.Walk in
theorem core (hS : Step) (hR : RotBasic) (h0 : RotStart) (hI : IotaNorm) : Core := by
  intro C Y U A A' α _ _ _ _ _ _ _ a a' S t enc q d N ψ E ha ha' c h
  have := walk E enc hS hR hI ha ha' (q + N) t (m := 0) c (by omega) (flat ψ) (flat ψ) (first ψ) (thin_first ψ)
  rw [dist_first a ψ hR h0, dist_first a' ψ hR h0, len_first, h, ← chance_eq a ψ E c h, ← chance_eq a' ψ E c h] at this
  simpa [Common.Near, deep] using this
end Quantum.Deep
