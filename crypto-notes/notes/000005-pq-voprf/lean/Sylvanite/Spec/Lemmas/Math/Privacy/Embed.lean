import Sylvanite.Spec.Math.Privacy.Defs
import Sylvanite.Spec.Ring
import Sylvanite.Spec.Lemmas.Eqns.Spec.Ring
/-!
`incl h : Neg ℤ d → Neg ℤ N` (N = s·d, x ↦ x^s): `emb` at w after `incl` equals `emb` at w^s, and `incl` preserves
`nsq`, the sum of squared coefficients.
-/
namespace Sylvanite.Privacy

open Complex Sylvanite.Neg Matrix
open scoped BigOperators ComplexConjugate

variable {N : ℕ}

theorem emb_incl {s d : ℕ} (h : N = s * d) (w : ℂ) (hw : w ^ N = -1) (t : Neg ℤ d) :
    emb w hw (incl h t) = emb (w ^ s) (by rw [← pow_mul, ← h, hw]) t := by
  change ((emb w hw).comp (incl h)) t = _
  congr 1
  refine AdjoinRoot.ringHom_ext (RingHom.ext_int _ _) ?_
  simp [incl, evalAt, x]

theorem coeff_x_pow [NeZero N] (i : Fin N) : coeff (x ℤ N ^ (i : ℕ)) = Pi.single i 1 := by
  funext j
  simp [coeff_apply, rep_x_pow, Polynomial.coeff_X_pow, Pi.single_apply, Fin.val_inj]

theorem incl_x_pow {s d : ℕ} (h : N = s * d) (k : ℕ) :
    incl h (x ℤ d ^ k) = x ℤ N ^ (s * k) := by
  simp [incl, evalAt, x, pow_mul]

theorem sum_sq_spread {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (c : α → ℤ) :
    ∑ j, (∑ k, (Pi.single (f k) (c k) : β → ℤ)) j ^ 2 = ∑ k, c k ^ 2 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
    Finset.sum_image fun a _ b _ e => hf e]
  · simp [Pi.single_apply, hf.eq_iff]
  · intro j _ hj
    have : ∀ k, j ≠ f k := fun k e => hj (by simp [e])
    simp [this]

theorem nsq_incl [NeZero N] {s d : ℕ} [NeZero d] (h : N = s * d) (t : Neg ℤ d) :
    nsq (incl h t) = nsq t := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun e => NeZero.ne N (by rw [h, e, zero_mul])
  have hv : ∀ k, (pos h ⟨0, hs⟩ k : ℕ) = s * k := fun k => zero_add _
  have hf : Function.Injective (pos h ⟨0, hs⟩) := fun a b e => by
    have := congrArg Fin.val e
    rw [hv, hv] at this
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hs this)
  obtain ⟨c, rfl⟩ : ∃ c, t = ofCoeff c := ⟨_, (ofCoeff_coeff t).symm⟩
  have e0 : ofCoeff c = ∑ i, c i • x ℤ d ^ (i : ℕ) := rfl
  have e : coeff (incl h (ofCoeff c)) =
      ∑ k, (Pi.single (pos h ⟨0, hs⟩ k) (c k) : Fin N → ℤ) := by
    rw [e0, map_sum (incl h), map_sum coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul (incl h), incl_x_pow, ← hv, map_zsmul coeff, coeff_x_pow, ← Pi.single_smul,
      smul_eq_mul, mul_one]
  rw [nsq, nsq, e, coeff_ofCoeff, sum_sq_spread hf]

end Sylvanite.Privacy
