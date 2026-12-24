import Graupel.Proof.Release.Clear
import Graupel.Statement.Strong.Release.Clear
/-! # Graupel: from the record on ciphertexts to the record in the clear, with the hashes -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type} (win : List Mark → Goal (scheme F T N) α) (C : Finset Party)
  (A : Threshold.Adversary (scheme F T N) α)
theorem success_keys :
    success F T N win C A = (Env.random Oracle.dist).Pr (keyGen >>= fromKeys F T N (entries F T N) win C A) :=
  congrArg (Env.random Oracle.dist).Pr ((Law.bind_assoc _ _ _).trans ((Law.bind_assoc _ _ _).trans ((Law.bind_assoc keyGen _ _).trans rfl)))
theorem rest_eq {κ : Keys} (right : E.Right κ) (pos : 0 < T) :
    fromKeys F T N (clearEntries F T N κ) win C A κ = fromKeys F T N (entries F T N) win C A κ := by
  unfold fromKeys
  refine congrArg _ (funext fun a => congrArg _ (funext fun K => congrArg (· >>= _) ?_))
  refine serve_eq (I := fun g => ∀ i, Reached (dealt F T N κ a K i) (g.1.state i)) (fun x g u => ?_)
    (fun x g u => Leaves.map _ (stays F T N x g.1 u)) _ _ fun _ => .start
  exact congrArg (· <$> _) (funext fun r => by rw [same_entries F T N right pos a K g.1 u])
/-- Two games that agree on right keys differ by ε at most. -/
theorem near_keys {f f' : Keys → Prog Oracle Oracle.Ans Prop} (same : ∀ κ, E.Right κ → f κ = f' κ) {ε : ℝ} (h0 : 0 ≤ ε)
    (h : E.Correct ε) : (Env.random Oracle.dist).Pr (keyGen >>= f) ≤ (Env.random Oracle.dist).Pr (keyGen >>= f') + ε := by
  let H := (Env.random Oracle.dist).answer
  let s₀ : (Env.random Oracle.dist).σ := fun _ => none
  let μ := lawWith H keyGen s₀
  have form (f : Keys → Prog Oracle Oracle.Ans Prop) : (Env.random Oracle.dist).law (keyGen >>= f) True =
      ∑' r, μ r * ((lawWith H (f r.1) r.2).map Prod.fst) True := by
    have e : (Env.random Oracle.dist).law (keyGen >>= f) = (lawWith H (keyGen.bind f) s₀).map Prod.fst := PMF.pure_bind _ _
    rw [e, lawWith_bind, PMF.map_bind, PMF.bind_apply]
  have bad : ∑' r, μ r * (if ¬ E.Right r.1 then 1 else 0) ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) h
    have : keyGenDist = μ.map Prod.fst := Common.Channels.Quantum.lazy_eq_lawAns _ _ _
    rw [this, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases u : E.Right r.1 <;> simp [Set.indicator, u]
  have le : (Env.random Oracle.dist).law (keyGen >>= f) True ≤ (Env.random Oracle.dist).law (keyGen >>= f') True + .ofReal ε := by
    rw [form, form]
    refine le_trans ?_ (add_le_add le_rfl bad)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases u : E.Right r.1
    · rw [same _ u]; exact le_self_add
    · rw [if_pos u]; exact (PMF.coe_le_one _ _).trans le_add_self
  unfold Env.Pr
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) le).trans ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h0]
theorem inClear : InClear := fun _ F T N C _ win A => ⟨success_keys F T N win C A, fun ε pos h0 h => by
  have a := near_keys (fun _ u => rest_eq F T N win C A u pos) h0 h
  have b := near_keys (fun _ u => (rest_eq F T N win C A u pos).symm) h0 h
  rw [success_keys, successClear, abs_le]
  constructor <;> linarith⟩
end Graupel.Release.Marks
