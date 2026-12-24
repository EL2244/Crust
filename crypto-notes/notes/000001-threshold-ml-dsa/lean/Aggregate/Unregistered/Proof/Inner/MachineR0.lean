import Aggregate.Inner.Proof.Machine.R0
import Aggregate.Unregistered.Proof.Inner.MachineR1

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Inner.Any

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

theorem Rm.planeRoot_eq (M : Rm K) (η : ℕ → E) (a b : Tab K) (π : Fin 2) (x u : ℕ) :
    planeRoot M.β M.n M.lr0 M.hc (fun π y => M.Rt η b π (M.we + y))
      (fun π y => M.Rt η b π (M.wk + y)) (fun y => M.Rt η b 0 (M.wa + y)) a b π x u =
      mono η (M.rootVec a b π x u) := by
  unfold planeRoot Rm.rootVec
  split_ifs with h1 h2 h3
  · simp only [mono_sum, mono_ite, Rm.Rt]
  · simp only [mono_sum, mono_ite, Rm.Rt]
  · simp only [mono_sum, mono_ite, Rm.Rt, h3]
  · exact (mono_zero η).symm

def viaOmega (k0 m : ℕ) : List (ℕ × ℕ) :=
  (List.range 32).filterMap fun o =>
    (omegaAt (o + 32 * (m % 16 + 16 * k0 + 32 * (m / 16)))).map fun x => (x, ex o)

theorem viaOmega_perm : ∀ k0 < 2, ∀ m < 64, (viaOmega k0 m).Perm (factors k0 m) ∧
    ∀ f ∈ factors k0 m, f.1 < 1024 := by decide +kernel

theorem omega_high : ∀ c < 128, ∀ o < 32, 25 ≤ o → omegaAt (o + 32 * c) = none := by decide +kernel

theorem factors_sum : ∀ m < 28, ((factors 0 m).map fun f => 2 ^ f.2).sum ≤ 2 ^ 23 + 31 ∧
    ((factors 1 m).map fun f => 2 ^ f.2).sum ≤ 2 ^ 13 ∧
    (∀ f ∈ factors 0 m, f.1 < 512) ∧ ∀ f ∈ factors 1 m, f.1 < 512 := by decide +kernel

theorem factors_sum_lane : ∀ m < 52, 28 ≤ m → ((factors 0 m).map fun f => 2 ^ f.2).sum ≤ 2 ^ 23 - 1 ∧
    factors 1 m = [] := by decide +kernel

theorem Rm.listProd_eq [CharP E 2] (M : Rm K) (η : ℕ → E) (a b : Tab K) {om : ℕ → ℕ → E}
    (hom : ∀ x y, om x y = if omegaAt x = some y then 1 else 0) {k0 : ℕ} (hk : k0 < 2) (π : Fin 2)
    {ρ : ℕ} (hρ : ρ < 2 ^ 12) :
    listProd om (fun π x u => mono η (M.rootVec a b π x u)) k0 π ρ = M.LN η a b k0 π ρ := by
  obtain ⟨hp, hlt⟩ := viaOmega_perm k0 hk (ρ / 64) (by omega)
  unfold Rm.LN Rm.linkVec
  rw [mono_list, ← (hp.map _).prod_eq, viaOmega, ← prod_filterMap, listProd,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  refine prod_congr rfl fun o ho => ?_
  cases h : omegaAt (o + 32 * (ρ / 64 % 16 + 16 * k0 + 32 * (ρ / 64 / 16))) with
  | none => simp [hom, h]
  | some x =>
    have hx : x < 1024 := hlt (x, ex o) (hp.subset (List.mem_filterMap.2
      ⟨o, List.mem_range.2 (mem_range.1 ho), by rw [h]; rfl⟩))
    simp only [hom, h, Option.some.injEq, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, hx,
      if_true, Option.map_some]
    rw [mono_mul, add_pow_char_pow, one_pow, add_assoc, Front.one_add_one, add_zero]

noncomputable def Rm.left (M : Rm K) (a b : Tab K) (π : Fin 2) (ρ t : ℕ) : ℕ :=
  M.ltVec b π ρ t + M.linkVec a b π 0 ρ t + if ρ = M.one ∧ t = 0 then 1 else 0
noncomputable def Rm.right (M : Rm K) (a b : Tab K) (π : Fin 2) (ρ t : ℕ) : ℕ :=
  M.tau b π ρ t + prime π * M.kf b π ρ t + M.linkVec a b π 1 ρ t

theorem Rm.ltVec_zero (M : Rm K) (hM : M.Ok) (b : Tab K) (π : Fin 2) {ρ : ℕ}
    (h : ρ < 64 * 52 ∨ ρ = M.one) (t : ℕ) : M.ltVec b π ρ t = 0 :=
  sum_eq_zero fun i hi => by rw [hM.bare.2 ρ h i (mem_range.1 hi)]

theorem Rm.summand_eq [CharP E 2] (M : Rm K) (hM : M.Ok) (η : ℕ → E) (a b : Tab K) (π : Fin 2)
    (ρ : ℕ) : M.summand η a b π ρ = mono η (M.left a b π ρ) + mono η (M.right a b π ρ) := by
  have h2 := CharTwo.two_eq_zero (R := E)
  have hr : mono η (M.right a b π ρ) = M.Rt η b π ρ * M.Rk η b π ρ * M.LN η a b 1 π ρ := by
    unfold Rm.right Rm.Rt Rm.Rk Rm.LN
    rw [mono_add, mono_add]
  have hl : mono η (M.left a b π ρ) = M.LT η b π ρ * M.LN η a b 0 π ρ *
      if ρ = M.one then η 0 else 1 := by
    unfold Rm.left Rm.LT Rm.LN
    rw [mono_add, mono_add]
    congr 1
    split_ifs with h <;> simp [mono, h, prod_range_succ']
  have z1 : ρ < 64 * 52 ∨ ρ = M.one → M.LT η b π ρ = 1 := fun h => by
    simp [Rm.LT, mono, M.ltVec_zero hM b π h]
  have z2 : 64 * 52 ≤ ρ → M.LN η a b 0 π ρ = 1 := fun h => by
    simp [Rm.LN, mono, M.linkVec_zero a b π 0 h]
  have h1 := hM.bare.1
  rw [hr, hl, Rm.summand]
  by_cases ho : ρ = M.one
  · rw [z1 (Or.inr ho), z2 (by omega), if_pos ho, if_pos ho]
    linear_combination 2 * h2
  · rw [if_neg ho, if_neg ho]
    by_cases h : ρ < 64 * 52
    · rw [z1 (Or.inl h)]; linear_combination h2
    · rw [z2 (by omega)]; linear_combination h2

theorem Rm.tau_le (M : Rm K) (b : Tab K) (π : Fin 2) (ρ t : ℕ) : M.tau b π ρ t ≤ 2 ^ 23 - 1 :=
  limb_le _ _ _

theorem Rm.kf_le (M : Rm K) (b : Tab K) (π : Fin 2) (ρ t : ℕ) : M.kf b π ρ t ≤ 2 ^ M.KB - 1 := by
  refine le_trans (sum_le_sum (g := fun e => 2 ^ e) fun e _ => by split_ifs <;> simp) ?_
  rw [Nat.geomSum_eq le_rfl]; simp

theorem Rm.ltVec_le (M : Rm K) (hM : M.Ok) (b : Tab K) (π : Fin 2) (ρ t : ℕ) :
    M.ltVec b π ρ t ≤ 32 * (16 * ((2 ^ 23 - 1) * (2 * (2 ^ 23 - 1)))) := by
  refine sum_le_mul fun i _ => ?_
  split
  · refine sum_le_mul fun j _ => ?_
    split
    · rename_i x y hx hy
      refine Nat.mul_le_mul (limb_le _ _ _) ?_
      have hn := (hM.ranges.2.2 _ _ hx).2
      unfold Rm.baseVec
      split_ifs with h1 h2
      · exact (M.tau_le _ _ _ _).trans (by norm_num)
      · exact absurd ⟨not_lt.1 h1, by rw [pow_succ] at h2; omega⟩ hn
      · dsimp only
        split_ifs
        · exact (M.tau_le _ _ _ _).trans (by norm_num)
        · exact Nat.mul_le_mul_left _ (M.tau_le _ _ _ _)
        · exact Nat.zero_le _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem Rm.rootVec_le (M : Rm K) (a b : Tab K) (π : Fin 2) (x u t : ℕ) :
    M.rootVec a b π x u t ≤ (if x < 512 then 4 else 8) * 2 ^ M.n * (2 ^ 23 - 1) := by
  unfold Rm.rootVec
  split_ifs with h1 h2 h3 h4 h5
  · refine (sum_le_mul (c := 4 * (2 ^ 23 - 1)) fun j _ => sum_le_mul fun h _ => ?_).trans
      (le_of_eq (by ring))
    split_ifs
    · exact M.tau_le _ _ _ _
    · exact Nat.zero_le _
  · omega
  · refine (sum_le_mul (c := 2 ^ 23 - 1) fun j _ => ?_).trans (Nat.mul_le_mul_right _ (by omega))
    split_ifs
    · exact M.tau_le _ _ _ _
    · exact Nat.zero_le _
  · refine (sum_le_mul (c := 8 * (2 ^ 23 - 1)) fun j _ => sum_le_mul fun h _ => ?_).trans
      (le_of_eq (by ring))
    split_ifs
    · exact M.tau_le _ _ _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem Rm.linkVec_le (M : Rm K) (a b : Tab K) (π : Fin 2) (k0 ρ t : ℕ) {c : ℕ}
    (hc : ∀ f ∈ factors k0 (ρ / 64), (if f.1 < 512 then 4 else 8) ≤ c) :
    M.linkVec a b π k0 ρ t ≤
      c * 2 ^ M.n * (2 ^ 23 - 1) * ((factors k0 (ρ / 64)).map fun f => 2 ^ f.2).sum := by
  unfold Rm.linkVec
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun f hf => by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ ((M.rootVec_le a b π _ _ t).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hc f hf))))

theorem Rm.sides_le (M : Rm K) (hM : M.Ok) {Q W : ℕ} {κ : ℚ} (hL : M.Lines Q W κ) (a b : Tab K)
    (π : Fin 2) (ρ t : ℕ) : M.left a b π ρ t ≤ W ∧ M.right a b π ρ t ≤ W := by
  obtain ⟨h1, h2, h2', h3, -⟩ := hL
  have hp : prime π ≤ prime 0 := by fin_cases π <;> simp [prime]
  have hv : M.tau b π ρ t + prime π * M.kf b π ρ t ≤ 2 ^ 23 - 1 + prime 0 * (2 ^ M.KB - 1) :=
    add_le_add (M.tau_le _ _ _ _) (Nat.mul_le_mul hp (M.kf_le _ _ _ _))
  unfold Rm.left Rm.right
  have hone := hM.bare.1
  by_cases h : ρ < 64 * 28
  · obtain ⟨s0, s1, c0, c1⟩ := factors_sum (ρ / 64) (by omega)
    rw [M.ltVec_zero hM b π (Or.inl (by omega)), if_neg (by omega), zero_add, add_zero]
    exact ⟨((M.linkVec_le a b π 0 ρ t fun f hf => (if_pos (c0 f hf)).le).trans
        (Nat.mul_le_mul_left _ s0)).trans h2,
      (add_le_add hv ((M.linkVec_le a b π 1 ρ t fun f hf => (if_pos (c1 f hf)).le).trans
        (Nat.mul_le_mul_left _ s1))).trans h3⟩
  by_cases h' : ρ < 64 * 52
  · obtain ⟨s0, s1⟩ := factors_sum_lane (ρ / 64) (by omega) (by omega)
    have z : M.linkVec a b π 1 ρ t = 0 := by simp [Rm.linkVec, s1]
    rw [M.ltVec_zero hM b π (Or.inl h'), if_neg (by omega), zero_add, add_zero, z]
    refine ⟨((M.linkVec_le a b π 0 ρ t (c := 8) fun f _ => by split_ifs <;> omega).trans
      (Nat.mul_le_mul_left _ s0)).trans (le_trans (le_of_eq (by ring)) h2'),
      le_trans (add_le_add hv (Nat.zero_le _)) h3⟩
  · rw [M.linkVec_zero a b π 0 (by omega), M.linkVec_zero a b π 1 (by omega)]
    refine ⟨le_trans ?_ h1, le_trans (add_le_add hv (Nat.zero_le _)) h3⟩
    have := M.ltVec_le hM b π ρ t
    split_ifs <;> omega

end Aggregate.Iop.Inner.Any
