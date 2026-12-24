import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Protocol.Omu.IdealAlg
/-! One query does not tell the PRF from random, and it would if the ideal values lay in the whole field. -/
open ENNReal Finset
namespace Sylvanite.Witness.PrfOne
variable (P : Params)

theorem g_pos : 0 < P.g := Nat.pos_of_ne_zero (right_ne_zero_of_mul P.l_mul_g_ne_zero)

theorem fiber_le (u : P.F) : #{z : P.F | P.chi z = u} ≤ P.g := by
  classical
  refine le_trans ?_ (Polynomial.card_nthRoots P.g u)
  refine le_trans (card_le_card (t := (Polynomial.nthRoots P.g u).toFinset) fun z hz => ?_) (Multiset.toFinset_card_le _)
  simpa [Polynomial.mem_nthRoots (g_pos P), Params.chi] using (mem_filter.1 hz).2

theorem fiber_eq (u : P.Mu) : #{z : P.F | P.chi z = u} = P.g := by
  classical
  have h : ∑ v : P.Mu, #{z : P.F | P.chi z = v} = ∑ _v : P.Mu, P.g := by
    have e : ∑ v : P.Mu, #{z : P.F | P.chi z = v} = #{z : P.F | z ≠ 0} := by
      rw [← card_biUnion]
      · congr 1; ext z
        simp only [mem_biUnion, mem_univ, mem_filter, true_and]
        constructor
        · rintro ⟨v, hv⟩ rfl
          exact P.ne_zero_of_pow_l v.2 (by rw [← hv, P.chi_zero])
        · intro hz; exact ⟨⟨P.chi z, P.chi_pow_l hz⟩, rfl⟩
      · intro a _ b _ hab
        simp only [Function.onFun, disjoint_left, mem_filter, mem_univ, true_and]
        intro z h1 h2; exact hab (Subtype.ext (h1.symm.trans h2))
    rw [e, sum_const, card_univ, P.card_Mu, filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card, smul_eq_mul]
    have := P.hlg; omega
  exact (sum_eq_sum_iff_of_le fun (v : P.Mu) _ => fiber_le P v).1 h u (mem_univ _)

/-- The sum over the field of a function of the symbol. -/
theorem sum_chi (d : P.F → ℝ≥0∞) (a : P.F) :
    ∑ k : P.F, d (P.chi (k + a)) = d 0 + P.g * ∑ u : P.Mu, d u := by
  classical
  rw [show ∑ k : P.F, d (P.chi (k + a)) = ∑ z : P.F, d (P.chi z) from Equiv.sum_comp (Equiv.addRight a) fun z => d (P.chi z), ← add_sum_erase _ _ (mem_univ (0 : P.F)), P.chi_zero]
  congr 1
  rw [mul_sum]
  have : ∀ u : P.Mu, (P.g : ℝ≥0∞) * d u = ∑ z ∈ univ.erase (0 : P.F), if P.chi z = u then d (P.chi z) else 0 := fun u => by
    rw [← sum_filter, sum_congr rfl (g := fun _ => d u) fun z hz => by rw [(mem_filter.1 hz).2], sum_const, nsmul_eq_mul]
    congr 2
    rw [← fiber_eq P u]; congr 1; ext z
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, iff_and_self]
    rintro h rfl; exact P.ne_zero_of_pow_l u.2 (by rw [← h, P.chi_zero])
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hz := (mem_erase.1 hz).1
  rw [sum_eq_single (⟨P.chi z, P.chi_pow_l hz⟩ : P.Mu)]
  · simp
  · intro b _ hb; rw [if_neg fun h => hb (Subtype.ext h.symm)]
  · simp

theorem marginal {M : Type} [Fintype M] [Nonempty M] (a : P.F) (D : M → PMF Bool) :
    ((PMF.uniformOfFintype (P.F → M)).bind fun f => D (f a)) true = ((PMF.uniformOfFintype M).bind D) true := by
  classical
  have h := Hidden.ex_update (M := fun _ : P.F => M) a fun f => D (f a) true
  simp only [Function.update_self, ex_const] at h
  simpa only [PMF.bind_apply, Ex] using h

theorem one_query (a : P.F) (D : P.F → PMF Bool) :
    prfAdv P (.query a fun y => .sample (D y) .pure) ≤ (P.p : ℝ≥0∞)⁻¹ := by
  classical
  have ev : ∀ H : P.F → P.F, (Comp.query a fun y => Comp.sample (D y) Comp.pure : Comp P.F (fun _ => P.F) Bool).eval H = D (H a) :=
    fun H => by simp [Comp.eval]
  simp only [prfAdv, ev]
  set S := ∑ u : P.Mu, D u true
  have r : ((PMF.uniformOfFintype P.F).bind fun k => D (P.chi (k + a))) true = (P.p : ℝ≥0∞)⁻¹ * (D 0 true + P.g * S) := by
    rw [PMF.bind_apply, tsum_fintype, ← sum_chi P (fun y => D y true) a, mul_sum]; simp [ZMod.card]
  have i : ((PMF.uniformOfFintype P.Mu).bind fun u => D u) true = (P.l : ℝ≥0∞)⁻¹ * S := by
    rw [PMF.bind_apply, tsum_fintype, mul_sum]; simp [P.card_Mu]
  have hS : S ≤ P.l := by
    calc S ≤ ∑ _u : P.Mu, (1 : ℝ≥0∞) := sum_le_sum fun u _ => PMF.coe_le_one _ _
      _ = P.l := by simp [P.card_Mu]
  have hp : (P.p : ℝ≥0∞) = P.l * P.g + 1 := by exact_mod_cast P.hlg.symm
  have l0 : (P.l : ℝ≥0∞) ≠ 0 := by exact_mod_cast P.l_ne_zero
  have p0 : (P.p : ℝ≥0∞) ≠ 0 := by exact_mod_cast P.primep.out.ne_zero
  have key : (P.l : ℝ≥0∞)⁻¹ = (P.p : ℝ≥0∞)⁻¹ * P.g + (P.p : ℝ≥0∞)⁻¹ * (P.l : ℝ≥0∞)⁻¹ := by
    calc (P.l : ℝ≥0∞)⁻¹ = (P.p : ℝ≥0∞)⁻¹ * (P.p * (P.l : ℝ≥0∞)⁻¹) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel p0 (by simp), one_mul]
      _ = _ := by
          rw [← mul_add]; congr 1
          rw [hp, add_mul, one_mul, mul_right_comm, ENNReal.mul_inv_cancel l0 (by simp), one_mul]
  unfold adv
  rw [marginal P a fun u : P.Mu => D u, r, i]
  refine sup_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_)
  · rw [mul_add, add_comm]
    refine add_le_add ?_ ((mul_le_mul' le_rfl (PMF.coe_le_one (D 0) true)).trans (mul_one _).le)
    rw [← mul_assoc]; exact mul_le_mul' (by rw [key]; exact le_self_add) le_rfl
  · rw [key, add_mul, mul_add]
    refine add_le_add (by rw [mul_assoc]; exact le_add_self) ?_
    rw [mul_assoc]
    refine (mul_le_mul' le_rfl (?_ : (P.l : ℝ≥0∞)⁻¹ * S ≤ 1)).trans (by simp)
    exact (mul_le_mul' le_rfl hS).trans (ENNReal.inv_mul_cancel l0 (by simp)).le

/-- `prfAdv` with ideal values in the whole field. -/
noncomputable def prfAdvField (B : Comp P.F (fun _ => P.F) Bool) : ℝ≥0∞ :=
  adv ((PMF.uniformOfFintype P.F).bind fun k => B.eval fun a => P.chi (k + a))
    ((PMF.uniformOfFintype (P.F → P.F)).bind fun f => B.eval fun a => (f a : P.F))

theorem field_broken : (P.p : ℝ≥0∞)⁻¹ * (P.g * P.l) ≤
    prfAdvField P (.query 0 fun y => .pure (decide (y ^ P.l = 1))) + (P.p : ℝ≥0∞)⁻¹ * P.l := by
  classical
  let D : P.F → PMF Bool := fun y => PMF.pure (decide (y ^ P.l = 1))
  have ev : ∀ H : P.F → P.F, (Comp.query 0 fun y => Comp.pure (decide (y ^ P.l = 1)) : Comp P.F (fun _ => P.F) Bool).eval H = D (H 0) :=
    fun H => rfl
  simp only [prfAdvField, ev]
  have one : ∑ u : P.Mu, D u true = P.l := by
    rw [sum_congr rfl (g := fun _ => 1) fun u _ => by simp [D, u.2]]; simp [P.card_Mu]
  have r : (P.p : ℝ≥0∞)⁻¹ * (P.g * P.l) ≤ ((PMF.uniformOfFintype P.F).bind fun k => D (P.chi (k + 0))) true := by
    rw [PMF.bind_apply, tsum_fintype, ← one]
    refine (mul_le_mul' le_rfl (le_add_self (b := D 0 true))).trans_eq ?_
    rw [← sum_chi P (fun y => D y true) 0, mul_sum]; simp [ZMod.card]
  have i : ((PMF.uniformOfFintype (P.F → P.F)).bind fun f => D (f 0)) true = (P.p : ℝ≥0∞)⁻¹ * P.l := by
    rw [marginal P 0 D, PMF.bind_apply, tsum_fintype, ← P.card_Mu, Fintype.card_subtype]
    simp [D, ZMod.card, sum_ite, mul_comm]
  rw [← i, add_comm]
  exact r.trans (le_add_adv _ _)

end Sylvanite.Witness.PrfOne
