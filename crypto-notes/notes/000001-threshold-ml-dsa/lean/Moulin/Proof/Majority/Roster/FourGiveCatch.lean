import Moulin.Proof.Majority.Roster.FourGiveMark
noncomputable section
namespace Moulin.Engine.Maj.Marked
open Classical Finset Polynomial
open scoped ENNReal
variable {G : Setup}

theorem curved_off (a : Account G) (u : Secrets) {r : ℕ} (hr : a.t.to = some r)
    (h : Curved r (fun p => (a.zero u).1 (.inl p)) fun j p => (a.holds u j).1 (.inl p)) :
    Curved r 0 fun j p => (a.off j).1 (.inl p) := by
  intro p
  obtain ⟨f, hd, h0, hj⟩ := h p
  let c (e : ℕ) : Fp := ∑ o ∈ insert none (a.t.old.image some), nth (a.loose u o).1 e (.inl p)
  have key (j) : (a.holds u j).1 (.inl p) =
      (a.zero u).1 (.inl p) + ∑ e ∈ range (G.t r - 1), node j ^ (e + 1) * c e + (a.off j).1 (.inl p) := by
    simp only [Account.holds, Account.zero, Account.dealt, hr, Option.elim_some, Option.elim_none, Prod.fst_add, Prod.fst_sum, Pi.add_apply,
      Finset.sum_apply, sum_add_distrib, zero_pow (Nat.succ_ne_zero _), zero_mul, sum_const_zero, add_zero, c, mul_sum]
    rw [sum_comm]
  refine ⟨f - C (f.eval 0) - ∑ e ∈ range (G.t r - 1), monomial (e + 1) (c e), ?_, ?_, fun j m => ?_⟩
  · refine mem_degreeLT.1 (sub_mem (sub_mem (mem_degreeLT.2 hd) (mem_degreeLT.2 (lt_of_le_of_lt ?_ hd)))
      (Submodule.sum_mem _ fun e he => mem_degreeLT.2 ((degree_monomial_le _ _).trans_lt ?_)))
    · by_cases z : f.eval 0 = 0
      · rw [z, C_0, degree_zero]; exact bot_le
      · rw [degree_C z]; exact zero_le_degree_iff.2 fun e => z (by rw [e, eval_zero])
    · have := mem_range.1 he
      exact_mod_cast (by omega : e + 1 < G.t r)
  · simp [eval_finsetSum]
  · have := hj j m
    simp only [eval_sub, eval_C, eval_finsetSum, eval_monomial, this, h0, key, mul_comm (c _)]
    ring
theorem veils_congr {r : ℕ} {v v' : Points G} (h₀ : v none = v' none) (h : ∀ j ∈ G.on r \ G.C, v (some j) = v' (some j)) :
    veils r v = veils r v' := by
  ext g
  unfold veils
  rw [h₀]
  exact and_congr (not_congr (curved_congr fun j hj => by rw [h j hj])) (curved_congr fun j hj => by rw [h j hj])
theorem mem_veils {a : Account G} {u g r} (h₁ : ¬ Curved r (fun p => (a.zero u).1 (.inl p)) fun j p => (a.holds u j).1 (.inl p))
    (h₂ : Curved r (said g (a.zero u)) fun j => said g (a.holds u j)) : g ∈ veils r (a.points u) := ⟨h₁, h₂⟩
end Moulin.Engine.Maj.Marked
