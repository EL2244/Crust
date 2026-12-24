import MoulinUnaided.Adaptive.Shown.Statement
import MoulinUnaided.Proof.Sharing
/-! # A corruption shows the party's values, and T points give the key -/
noncomputable section
namespace MoulinUnaided.Adaptive.Shown
open Common Common.Threshold Moulin Finset Classical Polynomial

theorem shows : Shows := fun Q g i => ⟨fun h => congrArg pure (if_pos ⟨trivial, h⟩), List.mem_cons_self, fun sid h => by
  refine (if_pos fun j hj => Option.some.inj hj ▸ h).trans ?_
  exact congrArg (fun x => (pure (some x, g) : Prog _ _ _)) (if_pos h)⟩
variable {K V : Type} [_root_.Field K] [AddCommGroup V] [Module K V] {c : Committee τ} {bad : ℕ → Prop} {S : Finset ℕ}
theorem sum_power (hK : Apart K) (h : #c.parties ≤ 128) (hS : S ⊆ c.parties) (hT : c.T ≤ #S) {e : ℕ} (few : e + #(c.parties.filter bad) < c.T) :
    ∑ j ∈ S, lagrange K c.parties S j * (vanish K c bad j * (rank c.parties j : K) ^ e) = 0 ^ e := by
  let f : K[X] := ∏ i ∈ c.parties.filter bad, (1 - C (rank c.parties i : K)⁻¹ * X)
  have ev (x : K) : (f * X ^ e).eval x = (∏ i ∈ c.parties.filter bad, (1 - x / rank c.parties i)) * x ^ e := by
    simp only [f, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow, div_eq_inv_mul]
  have d : f.degree ≤ #(c.parties.filter bad) := (degree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ =>
    (degree_sub_le _ _).trans (max_le (degree_one_le.trans zero_le_one) (degree_C_mul_X_le _))).trans_eq (by rw [nsmul_eq_mul, mul_one]))
  have deg : (f * X ^ e).degree < (#S : WithBot ℕ) := ((degree_mul_le _ _).trans (add_le_add d (degree_X_pow_le e))).trans_lt (by
    exact_mod_cast (show #(c.parties.filter bad) + e < #S by omega))
  simpa only [ev, zero_div, sub_zero, prod_const_one, one_mul, vanish] using sum_lagrange hK h hS _ deg
theorem sum_sharing (hK : Apart K) (h : #c.parties ≤ 128) (few : #(c.parties.filter bad) < c.T) (hS : S ⊆ c.parties) (hT : c.T ≤ #S) (k : V) (ψ) :
    ∑ j ∈ S, lagrange K c.parties S j • sharing K c bad k ψ j = k := by
  have a := sum_power (bad := bad) hK h hS hT (e := 0) (by omega)
  simp only [pow_zero, mul_one] at a
  simp only [sharing, smul_add, smul_sum, smul_smul, sum_add_distrib, ← sum_smul, a, one_smul, add_eq_left]
  rw [sum_comm]
  refine sum_eq_zero fun e he => ?_
  rw [← sum_smul, sum_power hK h hS hT (mem_filter.1 he).2, zero_pow (Nat.succ_ne_zero _), zero_smul]
theorem opens : Opens := ⟨fun _ _ _ => Function.update_self .., fun _ _ _ _ => add_zero _, fun t bad shares N s g gen h few r hr S hS hT => by
  obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  obtain ⟨w, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨d, hd, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  obtain ⟨ψ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hd
  have m : x.M.1 = keyVec s := by
    obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨M, hM, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    rw [gen, Option.isNone_none, if_pos rfl] at hM
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hM
    rfl
  refine m ▸ congrArg Prod.fst (Eq.trans (sum_congr rfl fun j hj => congrArg _ ?_) (sum_sharing apart_Fp h few hS hT x.M ψ.1))
  dsimp only
  rw [if_pos (hS hj), Prod.fst_add]
  exact add_sub_cancel_left (N j).1 _⟩
end MoulinUnaided.Adaptive.Shown
