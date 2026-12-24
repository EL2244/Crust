import Sylvanite.Proof.Math.Uc.Rename
import Sylvanite.Proof.Math.Nizk.RomZkGeneric
/-! Collisions of output parts among a class of queries. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Sylvanite.Comp hiding pure
variable {Q A O Rest β : Type} [DecidableEq Q] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  (split : A ≃ O × Rest) (p : Q → Prop) [DecidablePred p]

/-- Two different queries in `p` have answers with the same output part. -/
def Collides (L : Log Q fun _ => A) : Prop :=
  ∃ e ∈ L, ∃ e' ∈ L, p e.1 ∧ p e'.1 ∧ e.1 ≠ e'.1 ∧ (split e.2).1 = (split e'.2).1

private def pairs (k n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (k + i)

private theorem pairs_succ (k n : ℕ) : pairs k (n + 1) = k + pairs (k + 1) n := by
  simp only [pairs, Finset.sum_range_succ', add_comm k]
  simp [add_comm, add_left_comm]

private theorem pairs_mono (k : ℕ) {n m : ℕ} (h : n ≤ m) : pairs k n ≤ pairs k m :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

omit [DecidableEq Q] in
theorem collides_new (L : Log Q fun _ => A) (h : ¬ Collides split p L) (q : Q) :
    Pr (PMF.uniformOfFintype A) (fun a => Collides split p (⟨q, a⟩ :: L)) ≤
      (if p q then L.countP (p ·.1) else 0 : ℕ) * (Fintype.card O : ℝ≥0∞)⁻¹ := by
  have key : ∀ a, Collides split p (⟨q, a⟩ :: L) →
      p q ∧ ∃ e ∈ L.filter (p ·.1), (split a).1 = (split e.2).1 := by
    rintro a ⟨e, (_ | ⟨_, m⟩), e', (_ | ⟨_, m'⟩), x, y, z, w⟩
    · exact absurd rfl z
    · exact ⟨x, e', by simpa using ⟨m', y⟩, w⟩
    · exact ⟨y, e, by simpa using ⟨m, x⟩, w.symm⟩
    · exact absurd ⟨e, m, e', m', x, y, z, w⟩ h
  split_ifs with hq
  · refine (Privacy.Pr_mono _ fun a _ c => (key a c).2).trans ?_
    rw [List.countP_eq_length_filter]
    refine Pr_exists_list_le _ _ _ fun e _ => ?_
    have := Privacy.Pr_map (PMF.uniformOfFintype A) (fun a => (split a).1) (· = (split e.2).1)
    rw [← this, unif_fst]
    simp only [Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton]
    simp
  · exact (pr_eq_zero fun a _ c => hq (key a c).1).le.trans zero_le

private theorem collides_aux {c : Comp Q (fun _ => A) β} {n : ℕ}
    (hc : c.Cost (fun q => if p q then 1 else 0) n) (L : Log Q fun _ => A) (h : ¬ Collides split p L) :
    Pr (c.run (ro (unif fun _ => A)) L) (fun o => Collides split p o.2) ≤
      pairs (L.countP (p ·.1)) n * (Fintype.card O : ℝ≥0∞)⁻¹ := by
  classical
  induction hc generalizing L with
  | pure a n => rw [pr_eq_zero (by simpa using h)]; exact zero_le
  | query q k n _ ih =>
    cases hq : L.get q with
    | some r =>
      rw [run_query, ro_of_some _ hq, PMF.pure_bind]
      exact (ih r L h).trans (by gcongr; exact pairs_mono _ (by omega))
    | none =>
      rw [run_query, ro_of_none _ hq, PMF.bind_map, pr_bind_ex]
      refine (ex_le_add _ (g := fun r => if Collides split p (⟨q, r⟩ :: L) then 1 else 0)
        (c := pairs (L.countP (p ·.1) + if p q then 1 else 0) n * (Fintype.card O : ℝ≥0∞)⁻¹)
        fun r _ => ?_).trans ?_
      · by_cases hr : Collides split p (⟨q, r⟩ :: L)
        · rw [if_pos hr]; exact (Privacy.Pr_le_one _ _).trans le_self_add
        · rw [if_neg hr, zero_add]
          simpa [List.countP_cons] using ih r _ hr
      · rw [← pr_eq_ex]
        refine (add_le_add (collides_new split p L h q) le_rfl).trans ?_
        rw [← add_mul, ← Nat.cast_add]
        gcongr
        split_ifs
        · rw [add_comm 1, pairs_succ]
        · simp
  | sample d k n _ ih => exact Privacy.Pr_bind_le _ _ _ fun b _ => ih b L h

/-- The birthday bound for at most `T` queries in `p`. -/
theorem collides_le {c : Comp Q (fun _ => A) β} {T : ℕ}
    (hc : c.Cost (fun q => if p q then 1 else 0) T) :
    Pr (c.run (ro (unif fun _ => A)) []) (fun o => Collides split p o.2) ≤
      T ^ 2 / (2 * Fintype.card O) := by
  refine (collides_aux split p hc [] (by simp [Collides])).trans ?_
  have : 2 * pairs 0 T ≤ T ^ 2 := by
    simp only [pairs, zero_add]
    rw [mul_comm, Finset.sum_range_id_mul_two, sq]; gcongr; omega
  rw [List.countP_nil, div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
  gcongr
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
  exact_mod_cast this

end Sylvanite.Final.Uc
