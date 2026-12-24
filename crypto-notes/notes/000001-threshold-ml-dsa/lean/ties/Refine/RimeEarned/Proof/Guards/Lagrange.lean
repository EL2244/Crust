import Refine.RimeEarned.Statement.Guards
/-! # Shares on one polynomial add up to its value at zero -/
noncomputable section
namespace Refine.RimeEarned.Guards
open Classical Finset Rust RimeCapped Polynomial

instance prime_fact : Fact prime.Prime := ⟨by norm_num [prime]⟩
theorem members_nodup (S : ℕ) : (Groups.members S).Nodup := List.nodup_range.filter _
theorem members_lt {S i} (h : i ∈ Groups.members S) : i < 32 := List.mem_range.1 (List.mem_filter.1 h).1
theorem node_inj (S : ℕ) : Set.InjOn (fun i : ℕ => (i + 1 : ZMod prime)) (Groups.members S).toFinset := fun a ha b hb e => by
  have ha := members_lt (List.mem_toFinset.1 ha)
  have hb := members_lt (List.mem_toFinset.1 hb)
  have e : (a : ZMod prime) = b := add_right_cancel e
  have := (ZMod.natCast_eq_natCast_iff' a b prime).1 e
  rwa [Nat.mod_eq_of_lt (ha.trans (by norm_num [prime])), Nat.mod_eq_of_lt (hb.trans (by norm_num [prime]))] at this
theorem groups_add : GroupsAdd := by
  intro S k share z f p hd h
  have nd := members_nodup S
  have hd : (f p).degree < #(Groups.members S).toFinset := by rwa [List.toFinset_card_of_nodup nd]
  rw [Lagrange.eq_interpolate (node_inj S) hd, Lagrange.interpolate_apply, eval_finset_sum, Int.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ nd]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨e1, e2, e3⟩ := h i (List.mem_toFinset.1 hi)
  obtain ⟨X, -, e2⟩ := Option.map_eq_some_iff.1 e2
  have et : ((Groups.members S).erase i).toFinset = (Groups.members S).toFinset.erase i := by ext l; simp [nd.mem_erase_iff]
  rw [Function.comp_apply, ← e2]
  simp only [ZMod.coe_valMinAbs, e1, e3, eval_mul, eval_C, Lagrange.basis, eval_prod]
  rw [mul_comm, ← List.prod_toFinset _ (nd.erase i), et]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  rw [show (i + 1 : ZMod prime) - (j + 1) = -((j : ZMod prime) - i) by ring, inv_neg]
  ring
end Refine.RimeEarned.Guards
