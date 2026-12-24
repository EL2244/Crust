import Graupel.Keygen.Program.Proof.Picks
/-! # The layout meets the engine's conditions -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin.Engine (Setup Form)
variable {G : Setup}

/-- A symmetric matrix with entries at least 0 and row sums at most 5 has operator norm at most 5. -/
theorem norm_of_rows {ι : Type} [Fintype ι] {M : ι → ι → ℝ} (pos : ∀ k j, 0 ≤ M k j) (symm : ∀ k j, M k j = M j k)
    (rows : ∀ k, ∑ j, M k j ≤ 5) (a : ι → ℝ) : ∑ k, (∑ j, M k j * a j) ^ 2 ≤ 25 * ∑ k, a k ^ 2 := by
  have one (k) : (∑ j, M k j * a j) ^ 2 ≤ 5 * ∑ j, M k j * a j ^ 2 :=
    (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun j _ => pos k j) (fun j _ => mul_nonneg (pos k j) (sq_nonneg (a j)))
      fun j _ => le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (rows k) (sum_nonneg fun j _ => mul_nonneg (pos k j) (sq_nonneg _)))
  refine (sum_le_sum fun k _ => one k).trans ?_
  rw [← mul_sum, sum_comm, show (25 : ℝ) = 5 * 5 by norm_num, mul_assoc, mul_sum univ fun k => a k ^ 2]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
  rw [← sum_mul, sum_congr rfl fun k _ => symm k j]
  exact mul_le_mul_of_nonneg_right (rows j) (sq_nonneg _)
theorem row_sum (L : Moulin.Engine.Layout G) (k : Fin 176) :
    ∑ j, L.mat k j = ((L.pairs.countP fun p => p.1 = k) + (L.pairs.countP fun p => p.2 = k) : ℕ) := by
  unfold Moulin.Engine.Layout.mat
  induction L.pairs with
  | nil => simp
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.countP_cons, Nat.cast_add, sum_add_distrib] at ih ⊢
    simp [ite_and]
    linarith
theorem engine_pairs : let l := pairs.map fun p => (Fin.ofNat 176 p.1, Fin.ofNat 176 p.2)
    (l.length ≤ 192 ∧ l.Nodup ∧ ∀ p ∈ l, p.1 ≤ p.2 ∧ p.2.val < 95) ∧
      ∀ k, (l.countP fun p => p.1 = k) + (l.countP fun p => p.2 = k) ≤ 5 :=
  ⟨⟨by decide +kernel, by decide +kernel, List.forall_mem_map.2 (by decide +kernel)⟩, by decide +kernel⟩
theorem idle_lt {n : ℕ} (h : n < 347409 + 5901) : free n < 16384 * 95 := by unfold free; split_ifs <;> omega

theorem steps_within {ok : Form → Prop} (h : ∀ f, ok (form f)) : ∀ f n say y N, total ((List.range' n f).flatMap rounds) ≤ N →
    (steps (G := G) f n say y).Within ok N
  | 0, _, _, _, _, _ => trivial
  | f + 1, n, say, y, N, hN => by
    rw [List.range'_succ, List.flatMap_cons, total, List.map_append, List.sum_append] at hN
    rw [steps]
    refine ⟨?_, List.forall_mem_map.2 fun g _ => h g, fun _ => ?_⟩
    · rw [List.length_map, forms_length, total]; omega
    · dsimp only
      split_ifs
      exacts [steps_within h f _ _ _ _ (by rw [List.length_map, forms_length, total, total]; omega), trivial]
theorem steps_lists : ∀ f n say y, (f = 0 → say = false) → (steps (G := G) f n say y).Lists say
  | 0, _, _, _, h => fun _ => h rfl
  | f + 1, n, say, y, _ => by
    rw [steps]
    refine ⟨rfl, rfl, fun _ => ?_⟩
    dsimp only
    split_ifs
    exacts [steps_lists f _ _ _ fun _ => rfl, fun _ => rfl]

theorem fits : Fits := fun G t => by
  refine ⟨engine_pairs.1, norm_of_rows (fun _ _ => by unfold Moulin.Engine.Layout.mat; positivity) (fun _ _ => add_comm _ _) fun k => ?_,
    ⟨fun p q e => ?_, fun p => ?_⟩, fun p c h => ?_, fun cells g => ?_, fun cells g => ?_⟩
  · rw [row_sum]; exact_mod_cast engine_pairs.2 k
  · have := free_inj (spot_inj ((idle_lt ?_).trans (by norm_num)) ((idle_lt ?_).trans (by norm_num)) e)
    all_goals rcases p with p | p <;> rcases q with q | q <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq] at * <;> omega
  · have : free (347409 + p.elim (·.val) (5895 + ·.val)) < 16384 * 95 :=
      idle_lt (by rcases p with p | p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)
    simp only [layout, spot, Fin.val_ofNat]; omega
  · have := shown_iff.1 h
    simp only [layout, List.length_map, pairs_len]; omega
  · simp only [layout, List.length_map, pairs_len]
    split_ifs
    refine steps_within (fun f v hv => ?_) _ _ _ _ _ (le_trans (Nat.le_add_left _ _) counts.2.2.2.2.2)
    · rcases v with x | x <;> exact not_not.1 fun c => hv (if_neg c)
    · trivial
  · simp only [layout]
    split_ifs
    exacts [steps_lists _ _ _ _ (by omega), nofun]
end Graupel.Keygen.Program
