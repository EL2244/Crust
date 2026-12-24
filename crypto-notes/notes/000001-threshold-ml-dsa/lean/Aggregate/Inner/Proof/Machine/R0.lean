import Aggregate.Inner.Proof.Machine.R1
import Aggregate.Inner.Proof.Verifier.Switch

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Inner

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

theorem mono_zero (η : ℕ → E) : mono η (fun _ => 0) = 1 := by simp [mono]

theorem mono_add (η : ℕ → E) (x y : ℕ → ℕ) : mono η (fun t => x t + y t) = mono η x * mono η y := by
  simp [mono, pow_add, prod_mul_distrib]

theorem mono_congr (η : ℕ → E) {x y : ℕ → ℕ} (h : ∀ t < 9, x t = y t) : mono η x = mono η y :=
  prod_congr rfl fun t ht => by rw [h t (mem_range.1 ht)]

theorem mono_sum {ι : Type} (η : ℕ → E) (s : Finset ι) (x : ι → ℕ → ℕ) :
    mono η (fun t => ∑ i ∈ s, x i t) = ∏ i ∈ s, mono η (x i) := by
  simp only [mono, ← prod_pow_eq_pow_sum]
  exact prod_comm

theorem mono_mul (η : ℕ → E) (k : ℕ) (x : ℕ → ℕ) : mono η (fun t => k * x t) = mono η x ^ k := by
  simp only [mono, ← prod_pow, ← pow_mul, mul_comm]

theorem mono_ite (η : ℕ → E) (c : Prop) [Decidable c] (x : ℕ → ℕ) :
    mono η (fun t => if c then x t else 0) = if c then mono η x else 1 := by
  split_ifs <;> simp [mono]

theorem Rm.planeRoot_eq (M : Rm K) (η : ℕ → E) (a b : Tab K) (π : Fin 2) (x u : ℕ) :
    planeRoot M.β M.n M.lr0 M.hc (fun π y => M.Rt η b π (M.we + y))
      (fun π y => M.Rt η b π (M.wk + y)) a b π x u = mono η (M.rootVec a b π x u) := by
  unfold planeRoot Rm.rootVec
  split_ifs
  · simp only [mono_sum, mono_ite, Rm.Rt]
  · simp only [mono_sum, mono_ite, Rm.Rt]

def viaOmega (k0 m : ℕ) : List (ℕ × ℕ) :=
  (List.range 32).filterMap fun o =>
    (omegaAt (o + 32 * (m % 16 + 16 * k0 + 32 * (m / 16)))).map fun x => (x, ex o)

theorem viaOmega_perm : ∀ k0 < 2, ∀ m < 32, (viaOmega k0 m).Perm (factors k0 m) ∧
    ∀ f ∈ factors k0 m, f.1 < 512 := by decide +kernel

theorem omega_high : ∀ c < 64, ∀ o < 32, 25 ≤ o → omegaAt (o + 32 * c) = none := by decide +kernel

theorem factors_sum : ∀ m < 28, ((factors 0 m).map fun f => 2 ^ f.2).sum ≤ 2 ^ 23 + 31 ∧
    ((factors 1 m).map fun f => 2 ^ f.2).sum ≤ 2 ^ 13 := by decide +kernel

theorem prod_filterMap {α : Type} (g : ℕ → Option α) (F : α → E) : ∀ l : List ℕ,
    (l.map fun o => match g o with | some x => F x | none => 1).prod = ((l.filterMap g).map F).prod
  | [] => rfl
  | o :: l => by
    rw [List.map_cons, List.prod_cons, prod_filterMap g F l, List.filterMap_cons]
    cases g o <;> simp

theorem mono_list (η : ℕ → E) {α : Type} (x : α → ℕ → ℕ) : ∀ l : List α,
    mono η (fun t => (l.map fun f => x f t).sum) = (l.map fun f => mono η (x f)).prod
  | [] => by simp [mono]
  | f :: l => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [mono_add, mono_list η x l]

theorem Rm.listProd_eq [CharP E 2] (M : Rm K) (η : ℕ → E) (a b : Tab K) {om : ℕ → ℕ → E}
    (hom : ∀ x y, om x y = if omegaAt x = some y then 1 else 0) {k0 : ℕ} (hk : k0 < 2) (π : Fin 2)
    {ρ : ℕ} (hρ : ρ < 2 ^ 11) :
    listProd om (fun π x u => mono η (M.rootVec a b π x u)) k0 π ρ = M.LN η a b k0 π ρ := by
  obtain ⟨hp, hlt⟩ := viaOmega_perm k0 hk (ρ / 64) (by omega)
  unfold Rm.LN Rm.linkVec
  rw [mono_list, ← (hp.map _).prod_eq, viaOmega, ← prod_filterMap, listProd,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  refine prod_congr rfl fun o ho => ?_
  cases h : omegaAt (o + 32 * (ρ / 64 % 16 + 16 * k0 + 32 * (ρ / 64 / 16))) with
  | none => simp [hom, h]
  | some x =>
    have hx : x < 512 := hlt (x, ex o) (hp.subset (List.mem_filterMap.2
      ⟨o, List.mem_range.2 (mem_range.1 ho), by rw [h]; rfl⟩))
    simp only [hom, h, Option.some.injEq, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, hx,
      if_true, Option.map_some]
    rw [mono_mul, add_pow_char_pow, one_pow, add_assoc, Front.one_add_one, add_zero]

noncomputable def Rm.left (M : Rm K) (a b : Tab K) (π : Fin 2) (ρ t : ℕ) : ℕ :=
  M.ltVec b π ρ t + M.linkVec a b π 0 ρ t + if ρ = M.one ∧ t = 0 then 1 else 0
noncomputable def Rm.right (M : Rm K) (a b : Tab K) (π : Fin 2) (ρ t : ℕ) : ℕ :=
  M.tau b π ρ t + prime π * M.kf b π ρ t + M.linkVec a b π 1 ρ t

theorem Rm.ltVec_zero (M : Rm K) (hM : M.Ok) (b : Tab K) (π : Fin 2) {ρ : ℕ}
    (h : ρ < 64 * 28 ∨ ρ = M.one) (t : ℕ) : M.ltVec b π ρ t = 0 :=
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
  have z1 : ρ < 64 * 28 ∨ ρ = M.one → M.LT η b π ρ = 1 := fun h => by
    simp [Rm.LT, mono, M.ltVec_zero hM b π h]
  have z2 : 64 * 28 ≤ ρ → M.LN η a b 0 π ρ = 1 := fun h => by
    simp [Rm.LN, mono, M.linkVec_zero a b π 0 h]
  have h1 := hM.bare.1
  rw [hr, hl, Rm.summand]
  by_cases ho : ρ = M.one
  · rw [z1 (Or.inr ho), z2 (by omega), if_pos ho, if_pos ho]
    linear_combination 2 * h2
  · rw [if_neg ho, if_neg ho]
    by_cases h : ρ < 64 * 28
    · rw [z1 (Or.inl h)]; linear_combination h2
    · rw [z2 (by omega)]; linear_combination h2

theorem limb_le (β : Module.Basis (Fin 64) (ZMod 2) K) (w : K) (h : ℕ) : limb β w h ≤ 2 ^ 23 - 1 :=
  Nat.le_sub_one_of_lt (Nat.mod_lt _ (by norm_num))

theorem Rm.tau_le (M : Rm K) (b : Tab K) (π : Fin 2) (ρ t : ℕ) : M.tau b π ρ t ≤ 2 ^ 23 - 1 :=
  limb_le _ _ _

theorem Rm.kf_le (M : Rm K) (b : Tab K) (π : Fin 2) (ρ t : ℕ) : M.kf b π ρ t ≤ 2 ^ M.KB - 1 := by
  refine le_trans (sum_le_sum (g := fun e => 2 ^ e) fun e _ => by split_ifs <;> simp) ?_
  rw [Nat.geomSum_eq le_rfl]; simp

theorem sum_le_mul {n c : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i ≤ c) : ∑ i ∈ range n, f i ≤ n * c := by
  simpa using sum_le_card_nsmul (range n) f c fun i hi => h i (mem_range.1 hi)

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
    M.rootVec a b π x u t ≤ 4 * 2 ^ M.n * (2 ^ 23 - 1) := by
  unfold Rm.rootVec
  split_ifs
  · refine (sum_le_mul (c := 4 * (2 ^ 23 - 1)) fun j _ => sum_le_mul fun h _ => ?_).trans
      (le_of_eq (by ring))
    split_ifs
    · exact M.tau_le _ _ _ _
    · exact Nat.zero_le _
  · refine (sum_le_mul (c := 2 ^ 23 - 1) fun j _ => ?_).trans (Nat.mul_le_mul_right _ (by omega))
    split_ifs
    · exact M.tau_le _ _ _ _
    · exact Nat.zero_le _

theorem Rm.linkVec_le (M : Rm K) (a b : Tab K) (π : Fin 2) (k0 ρ t : ℕ) :
    M.linkVec a b π k0 ρ t ≤
      4 * 2 ^ M.n * (2 ^ 23 - 1) * ((factors k0 (ρ / 64)).map fun f => 2 ^ f.2).sum := by
  unfold Rm.linkVec
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun f _ => by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (M.rootVec_le a b π _ _ t)

theorem Rm.sides_le (M : Rm K) (hM : M.Ok) {Q W : ℕ} {κ : ℚ} (hL : M.Lines Q W κ) (a b : Tab K)
    (π : Fin 2) (ρ t : ℕ) : M.left a b π ρ t ≤ W ∧ M.right a b π ρ t ≤ W := by
  obtain ⟨h1, h2, h3, -⟩ := hL
  have hp : prime π ≤ prime 0 := by fin_cases π <;> simp [prime]
  have hv : M.tau b π ρ t + prime π * M.kf b π ρ t ≤ 2 ^ 23 - 1 + prime 0 * (2 ^ M.KB - 1) :=
    add_le_add (M.tau_le _ _ _ _) (Nat.mul_le_mul hp (M.kf_le _ _ _ _))
  unfold Rm.left Rm.right
  by_cases h : ρ < 64 * 28
  · obtain ⟨s0, s1⟩ := factors_sum (ρ / 64) (by omega)
    have hone := hM.bare.1
    rw [M.ltVec_zero hM b π (Or.inl h), if_neg (by omega), zero_add, add_zero]
    exact ⟨((M.linkVec_le a b π 0 ρ t).trans (Nat.mul_le_mul_left _ s0)).trans h2,
      (add_le_add hv ((M.linkVec_le a b π 1 ρ t).trans (Nat.mul_le_mul_left _ s1))).trans h3⟩
  · rw [M.linkVec_zero a b π 0 (by omega), M.linkVec_zero a b π 1 (by omega)]
    refine ⟨le_trans ?_ h1, le_trans (add_le_add hv (Nat.zero_le _)) h3⟩
    have := M.ltVec_le hM b π ρ t
    split_ifs <;> omega

theorem point_update {m : ℕ} (d : Fin m → E) (i : Fin m) (x : E) :
    point (Function.update d i x) = Function.update (point d) i x := by
  funext k
  by_cases h : k = i
  · subst h; simp [point]
  · rw [Function.update_of_ne h]
    unfold point
    split_ifs with hk
    · rw [Function.update_of_ne fun e => h (congrArg Fin.val e)]
    · rfl

theorem mono_update (η : ℕ → E) {t : ℕ} (ht : t < 9) (r : E) (x : ℕ → ℕ) :
    mono (Function.update η t r) x = r ^ x t * ∏ i ∈ (range 9).erase t, η i ^ x i := by
  rw [mono, ← mul_prod_erase _ _ (mem_range.2 ht), Function.update_self]
  exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])

theorem mono_update_high (η : ℕ → E) {t : ℕ} (ht : 9 ≤ t) (r : E) (x : ℕ → ℕ) :
    mono (Function.update η t r) x = mono η x :=
  prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (by have := mem_range.1 hi; omega)]

theorem chance_mono_eq [Fintype E] {x y : ℕ → ℕ} {W : ℕ} (hx : ∀ t, x t ≤ W) (hy : ∀ t, y t ≤ W)
    (h : ¬ ∀ t < 9, x t = y t) :
    Compressed.chance {d : Fin 14 → E | (∀ i < 9, point d i ≠ 0) ∧ mono (point d) x = mono (point d) y} ≤
      (W : ℚ) / Fintype.card E := by
  obtain ⟨t, ht, hne⟩ : ∃ t < 9, x t ≠ y t := by simpa using h
  refine chance_le_of_lines ⟨t, by omega⟩ _ (by positivity) fun d => ?_
  simp only [Set.mem_setOf_eq, point_update, mono_update _ ht]
  by_cases hz : ∀ i ∈ (range 9).erase t, point d i ≠ 0
  · set A := ∏ i ∈ (range 9).erase t, point d i ^ x i
    set B := ∏ i ∈ (range 9).erase t, point d i ^ y i
    have hA : A ≠ 0 := prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hz i hi)
    have hp : (monomial (x t) A - monomial (y t) B : E[X]) ≠ 0 := fun e => by
      have := congrArg (fun P => coeff P (x t)) e
      simp [coeff_monomial, hne.symm, hA] at this
    refine le_trans (chance_mono fun r hr => ?_) (Front.chance_roots _ hp (d := W) ?_)
    · simp only [Set.mem_setOf_eq, eval_sub, eval_monomial] at hr ⊢
      rw [mul_comm A, mul_comm B, hr.2, sub_self]
    · exact (natDegree_sub_le _ _).trans (max_le ((natDegree_monomial_le _).trans (hx t))
        ((natDegree_monomial_le _).trans (hy t)))
  · refine le_trans (le_of_eq ?_) (show (0 : ℚ) ≤ _ by positivity)
    rw [← chance_empty (Ω := E)]
    congr 1
    refine Set.eq_empty_of_forall_notMem fun r hr => hz fun i hi => ?_
    have := hr.1 i (mem_range.1 (mem_of_mem_erase hi))
    rwa [Function.update_of_ne (ne_of_mem_erase hi)] at this

end Aggregate.Iop.Inner
