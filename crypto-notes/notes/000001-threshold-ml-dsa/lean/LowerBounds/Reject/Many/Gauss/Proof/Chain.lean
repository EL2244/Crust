import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic
/-! # The chain over the parties, with many challenges

`P k B` is the chance of a pass with challenge `k` under the play `B`. Let `best m` be its supremum over the challenges and
over the plays in which the parties from `m` on are honest. Each such play passes with chance at most `K · best m` in all,
so a step for one party gives `best m ≤ ρ · best (m + 1) + λ K ε · best m`. -/
namespace LowerBounds.Reject.Many.Gauss
open Function Finset
open scoped ENNReal

theorem sum_le_mul {K : ℕ} (f : Fin K → ℝ≥0∞) {a : ℝ≥0∞} (h : ∀ k, f k ≤ a) : ∑ k, f k ≤ K * a :=
  (sum_le_sum fun k _ => h k).trans (by simp)

theorem chain_many {T K : ℕ} {X : Type} (ok : Fin T → X → Prop) (hon : X) (hok : ∀ j, ok j hon)
    (P : Fin K → (Fin T → X) → ℝ≥0∞) (hP : ∀ k B, (∀ i, ok i (B i)) → P k B ≤ 1) {ρ : Fin T → ℝ} {lam ε : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hlam : 0 ≤ lam) (hε : 0 ≤ ε) (hlt : lam * (K * ε) < 1)
    (hstep : ∀ j B, (∀ i, ok i (B i)) → B j = hon → ∀ k S, (∀ y, ok j y → P k (update B j y) ≤ S) →
      P k B ≤ ENNReal.ofReal (ρ j) * S +
        ENNReal.ofReal lam * (ENNReal.ofReal ε * max (∑ k, P k fun _ => hon) (∑ k, P k B))) :
    ∑ k, (P k fun _ => hon) ≤ K * ENNReal.ofReal (∏ j, ρ j / (1 - lam * (K * ε))) := by
  let best : ℕ → ℝ≥0∞ := fun m =>
    ⨆ (B : {B : Fin T → X // (∀ i, ok i (B i)) ∧ ∀ i : Fin T, m ≤ i.val → B i = hon}) (k : Fin K), P k B.1
  have le_best : ∀ m B, (∀ i, ok i (B i)) → (∀ i : Fin T, m ≤ i.val → B i = hon) → ∀ k, P k B ≤ best m :=
    fun m B h1 h2 k => le_iSup₂_of_le (⟨B, h1, h2⟩ : {B : Fin T → X // _}) k le_rfl
  have sum_le : ∀ m B, (∀ i, ok i (B i)) → (∀ i : Fin T, m ≤ i.val → B i = hon) → ∑ k, P k B ≤ K * best m :=
    fun m B h1 h2 => sum_le_mul _ (le_best m B h1 h2)
  have one : ∀ m, best m ≤ 1 := fun m => iSup₂_le fun B k => hP k _ B.2.1
  set x := lam * (K * ε) with hx
  have hx0 : 0 ≤ x := by positivity
  have step : ∀ j : Fin T, best j ≤ ENNReal.ofReal (ρ j / (1 - x)) * best (j + 1) := fun j => by
    have h1 : best j ≤ ENNReal.ofReal (ρ j) * best (j + 1) + ENNReal.ofReal x * best j := iSup₂_le fun B k => by
      refine (hstep j B.1 B.2.1 (B.2.2 j le_rfl) k (best (j + 1)) fun y hy => le_best _ _ (fun i => ?_) (fun i hi => ?_) k).trans
        (add_le_add_right ?_ _)
      · by_cases h : i = j
        · subst h; rwa [update_self]
        · rw [update_of_ne h]; exact B.2.1 i
      · rw [update_of_ne (fun h => by subst h; omega)]; exact B.2.2 i (by omega)
      · rw [hx, ENNReal.ofReal_mul hlam, mul_assoc, mul_comm (K : ℝ), ENNReal.ofReal_mul hε, ENNReal.ofReal_natCast,
          mul_assoc]
        gcongr
        exact max_le (sum_le j _ hok fun _ _ => rfl) (sum_le j _ B.2.1 B.2.2)
    have fin : ∀ m, best m ≠ ⊤ := fun m => ne_top_of_le_ne_top ENNReal.one_ne_top (one m)
    have hj := hρ j
    have h2 : 0 < 1 - x := sub_pos.2 hlt
    rw [← ENNReal.ofReal_toReal (fin j), ← ENNReal.ofReal_toReal (fin (j + 1)), ← ENNReal.ofReal_mul hj,
      ← ENNReal.ofReal_mul hx0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    rw [← ENNReal.ofReal_toReal (fin j), ← ENNReal.ofReal_toReal (fin (j + 1)), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    linarith
  have key : ∀ m, m ≤ T →
      best 0 ≤ (∏ j ∈ univ.filter (fun j : Fin T => j.val < m), ENNReal.ofReal (ρ j / (1 - x))) * best m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hset : univ.filter (fun j : Fin T => j.val < m + 1) =
          insert ⟨m, by omega⟩ (univ.filter fun j : Fin T => j.val < m) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hset, prod_insert (by simp), mul_comm (ENNReal.ofReal _), mul_assoc]
      exact (ih (by omega)).trans (mul_le_mul_right (step ⟨m, by omega⟩) _)
  have h0 := key T le_rfl
  rw [filter_true_of_mem (fun j _ => j.2)] at h0
  refine (sum_le 0 _ hok fun _ _ => rfl).trans (mul_le_mul_right ?_ _)
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => div_nonneg (hρ j) (sub_pos.2 hlt).le]
  exact h0.trans (mul_le_of_le_one_right' (one T))

end LowerBounds.Reject.Many.Gauss
