import Refine.RimeEarned.Proof.Groups.Deal.Adds
import Refine.RimeEarned.Statement.Guards
/-! # The test of the dealer, and the polynomials of a deal -/
noncomputable section
namespace Refine.RimeEarned.Guards
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Rust rime_earned RimeCapped Groups Groups.Deal Polynomial Finset
theorem reduced {v} (h : Reduced v) : Residues 7 v fun p => (valueAt v p : ZMod prime) :=
  res_of h.1 fun p hp => ⟨h.2 p hp, rfl⟩
theorem deal_tests [rime_earned.Ext] : ∀ ρ ∈ rows, ρ.kind = .groups → ∀ (t : Usize) (v : Slice groups.store.Body) (s : Slice _),
    t.val = ρ.T → v.length = ρ.N → (∀ x ∈ v.val, Reduced x.share.val) → Reduced s.val → groups.deal.adds_up t v s
    ⦃ (· = true ↔ Groups.AddsUp ρ (valueAt s.val ·) fun i p => valueAt (v.val.map (·.share.val))[i]! p) ⦄ := by
  intro ρ hm hk t v s ht lv hv hs
  refine adds_up_spec ⟨hm, hk⟩ t ht v ⟨lv, fun i hi => ?_⟩ s (by simpa using reduced hs)
  have hi : i < v.val.length := hi.trans_eq lv.symm
  rw [getElem!_pos (v.val.map _) i (by simpa), List.getElem_map, getElem!_pos v.val i hi]
  exact reduced (hv _ (List.getElem_mem _))
theorem dealt_add : DealtAdd := by
  intro ρ hm hk key s p
  have n := (Three.nums ⟨hm, hk⟩).1
  refine ⟨C (s p : ZMod prime) + ∑ r ∈ range (ρ.T - 1), C (below (Hx "deal-shares" [key]) (256 * ρ.l * r + p)) * X ^ (ρ.T - 1 - r),
    ?_, ?_, fun i => by simp [shared, eval_finset_sum]⟩
  · have pos : (0 : WithBot ℕ) < ρ.T := by exact_mod_cast (by omega : 0 < ρ.T)
    refine (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt pos) ?_)
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun r hr => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : ρ.T - 1 - r < ρ.T))
  · rw [eval_add, eval_C, eval_finset_sum, sum_eq_zero, add_zero]
    intro r hr
    have := mem_range.1 hr
    rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), mul_zero]
end Refine.RimeEarned.Guards
