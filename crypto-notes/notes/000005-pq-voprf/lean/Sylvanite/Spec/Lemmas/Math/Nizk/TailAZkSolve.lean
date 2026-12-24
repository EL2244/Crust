import Sylvanite.Spec.Lemmas.Math.Nizk.TailAZkRankMore
import Sylvanite.Spec.Lemmas.Eqns.Math.Nizk.TailAZkRank
/-!
When the rank is full, the masks `U₀`, `U₁` can cancel any rows in the sumcheck messages and in `V`.
-/
open Polynomial Finset
namespace Sylvanite.Nizk.ZkA
open TailA
variable {F K : Type} [Field F] [Field K] [Algebra F K] {m k μ : ℕ}

theorem roundMsg_add (a : ℕ → Fin k → K) (w w' : ℕ → K[X]) (rs : List K) :
    roundMsg μ a (w + w') rs = roundMsg μ a w rs + roundMsg μ a w' rs := by
  simp only [roundMsg, foldAll_add, Pi.add_apply, dot_add_right, dot_sub_right, Prod.mk_add_mk,
    ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun _ _ => by ring

theorem roundMsg_smul (a : ℕ → Fin k → K) (s : K) (w : ℕ → K[X]) (rs : List K) :
    roundMsg μ a (s • w) rs = s • roundMsg μ a w rs := by
  simp only [roundMsg, foldAll_smul, Pi.smul_apply, dot_smul_right, dot_sub_right, Prod.smul_mk,
    smul_eq_mul, mul_sum, mul_sub]

theorem tabW_add (P P' : Fin m → F[X]) (u₀ u₀' u₁ u₁' : K[X]) :
    tabW μ (P + P') (u₀ + u₀') (u₁ + u₁') = tabW μ P u₀ u₁ + tabW μ P' u₀' u₁' := by
  funext i
  simp only [tabW, Pi.add_apply]
  split_ifs
  · rfl
  · rfl
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> simp

theorem tabW_zero (u₀ u₁ : K[X]) (i : ℕ) : tabW μ (0 : Fin m → F[X]) u₀ u₁ i =
    if i = 0 then u₀ else if i = 2 ^ μ - 1 then u₁ else 0 := by simp [tabW]

theorem tabW_smul (s : K) (u₀ u₁ : K[X]) :
    tabW μ (0 : Fin m → F[X]) (s • u₀) (s • u₁) = s • tabW μ (0 : Fin m → F[X]) u₀ u₁ := by
  funext i; simp only [tabW_zero, Pi.smul_apply]; split_ifs <;> simp

/-- Zero messages and `V = 0` force every claim to zero. -/
theorem cubeSum_zero {a : ℕ → Fin k → K} {w : ℕ → K[X]} {rs : List K} (hl : rs.length = μ)
    (hr : ∀ r ∈ rs, r ≠ 0 ∧ r ≠ 1) (hs : ∀ j < μ, roundMsg μ a w (rs.take j) = 0)
    (hV : foldAll μ rs w 0 = 0) : ∀ j ≤ μ, cubeSum μ a w (rs.take j) = 0 := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => rw [List.take_of_length_le hl.le, cubeSum_full hl, hV, dot_zero_right]
  | of_succ j hj ih =>
    have hj' : j < rs.length := by omega
    have := chainStep_roundMsg (μ := μ) (rs := rs.take j) (by simp; omega) a w rs[j]
    rw [← List.take_succ_eq_append_getElem hj', ih, hs j hj] at this
    simpa [chainStep, (hr _ (List.getElem_mem hj')).1] using this

theorem two_rows {a : ℕ → Fin k → K} {rs : List K} (hl : rs.length = μ) (u₀ u₁ : K[X]) {j : ℕ}
    (hj : j < μ) :
    (roundMsg μ a (tabW μ (0 : Fin m → F[X]) u₀ u₁) (rs.take j)).1 =
      ((rs.take j).map (1 - ·)).prod * dot (pv μ a rs j) u₀ ∧
    cubeSum μ a (tabW μ (0 : Fin m → F[X]) u₀ u₁) (rs.take j) =
      ((rs.take j).map (1 - ·)).prod * dot (pv μ a rs j) u₀ +
        (rs.take j).prod * dot (nv μ a rs j) u₁ := by
  obtain ⟨ν, hν⟩ : ∃ ν, μ = j + (ν + 1) := ⟨μ - j - 1, by omega⟩
  have hlen : (rs.take j).length = j := by simp; omega
  have e3 : μ - j = ν + 1 := by omega
  set w := tabW μ (0 : Fin m → F[X]) u₀ u₁ with hw
  have hp : 0 < 2 ^ ν := by positivity
  have e5 : 2 ^ μ = 2 ^ j * 2 ^ (ν + 1) := by rw [hν, pow_add]
  have e6 : 2 ^ (ν + 1) = 2 * 2 ^ ν := pow_succ' ..
  have e7 : 2 ^ (ν + 1) ≤ 2 ^ j * 2 ^ (ν + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have low : ∀ i < 2 ^ (ν + 1) - 1, foldAll μ (rs.take j) w i =
      ((rs.take j).map (1 - ·)).prod • (if i = 0 then u₀ else 0) := by
    intro i hi
    have := foldAll_low (ν + 1) (rs.take j) w i fun b h1 h2 => by
      have h3 : (b + 1) * 2 ^ (ν + 1) ≤ 2 ^ j * 2 ^ (ν + 1) :=
        Nat.mul_le_mul_right _ (by rw [hlen] at h2; omega)
      have h4 : 2 ^ (ν + 1) ≤ b * 2 ^ (ν + 1) := Nat.le_mul_of_pos_left _ h1
      rw [add_mul, one_mul] at h3
      rw [hw, tabW_zero, if_neg (by omega), if_neg (by omega)]
    rw [hlen, ← hν] at this
    rw [this, hw, tabW_zero, if_neg (show ¬ i = 2 ^ μ - 1 by omega)]
  have high : foldAll μ (rs.take j) w (2 ^ (ν + 1) - 1) = (rs.take j).prod • u₁ := by
    have := foldAll_high (ν + 1) (rs.take j) w (2 ^ (ν + 1) - 1) fun b h2 => by
      have h3 : (b + 2) * 2 ^ (ν + 1) ≤ 2 ^ j * 2 ^ (ν + 1) :=
        Nat.mul_le_mul_right _ (by rw [hlen] at h2; omega)
      rw [add_mul] at h3
      rw [hw, tabW_zero, if_neg (by omega), if_neg (by omega)]
    rw [hlen, ← hν, Nat.sub_mul, one_mul] at this
    rw [this, hw, tabW_zero, if_neg (by omega), if_pos (by omega)]
  have s0 : ∀ n, 0 < n → n ≤ 2 ^ (ν + 1) - 1 →
      ∑ i ∈ range n, dot (foldAll μ (rs.take j) a i) (foldAll μ (rs.take j) w i) =
        ((rs.take j).map (1 - ·)).prod * dot (pv μ a rs j) u₀ := by
    intro n h1 h2
    rw [sum_eq_single 0]
    · rw [low 0 (by omega), if_pos rfl, dot_smul_right, pv]
    · intro b hb h0
      rw [low b (by have := mem_range.1 hb; omega), if_neg h0, smul_zero, dot_zero_right]
    · intro h; exact absurd (mem_range.2 h1) h
  constructor
  · simp only [roundMsg, hlen, e3, Nat.add_sub_cancel]
    exact s0 _ hp (by omega)
  · simp only [cubeSum, hlen, e3]
    rw [show 2 ^ (ν + 1) = 2 ^ (ν + 1) - 1 + 1 by omega, sum_range_succ, s0 _ (by omega) le_rfl,
      high, dot_smul_right, nv, e3]

/-- If `mat` is invertible, rows `P` in a subspace `N` that holds a lift of each low monomial can be cancelled by
masks in `N`. -/
theorem solve (hμ : 1 ≤ μ) (hm : m + 2 * μ ≤ 2 ^ μ) (hk : 2 * μ ≤ k) {a : Fin m → Fin k → K}
    {rs : List K} (hl : rs.length = μ) (hr : ∀ r ∈ rs, r ≠ 0 ∧ r ≠ 1)
    (hd : (mat μ (tabA μ a) rs).det ≠ 0) (N : Submodule K K[X]) (P : Fin m → F[X])
    (hP : ∀ r, (P r).map (algebraMap F K) ∈ N) (q : Fin (2 * μ) → K[X]) (hq : ∀ c, q c ∈ N)
    (hq' : ∀ c, ∀ c' < k, (q c).coeff c' = ((X : K[X]) ^ c.val).coeff c') :
    ∃ u₀ ∈ N, ∃ u₁ ∈ N, (∀ j < μ, roundMsg μ (tabA μ a) (tabW μ P u₀ u₁) (rs.take j) = 0) ∧
      foldAll μ rs (tabW μ P u₀ u₁) 0 = 0 ∧
      ∑ r, dot (a r) ((P r).map (algebraMap F K)) + u₀.coeff 0 + u₁.coeff 1 = 0 := by
  have h0 := eqv_ne_zero hl hr 0
  have h1 := eqv_ne_zero hl hr (2 ^ μ - 1)
  set α := eqv μ rs 0 with hα
  set β := eqv μ rs (2 ^ μ - 1) with hβ
  let E : (Fin (2 * μ) → K) →ₗ[K] K[X] := Fintype.linearCombination K q
  have hE : ∀ u, E u ∈ N := fun u => by
    simp only [E, Fintype.linearCombination_apply]
    exact N.sum_mem fun c _ => N.smul_mem _ (hq c)
  have hdot : ∀ b : Fin k → K, ∀ u, dot b (E u) = dot b (∑ c, u c • (X : K[X]) ^ c.val) :=
    fun b u => dot_congr b fun c hc => by
      simp only [E, Fintype.linearCombination_apply, finsetSum_coeff, coeff_smul, hq' _ c hc]
  let tw : (Fin (2 * μ) → K) → ℕ → K[X] := fun u =>
    tabW μ (0 : Fin m → F[X]) (-(α⁻¹ * β) • E u) (E u)
  have hV : ∀ u, foldAll μ rs (tw u) 0 = 0 := fun u => by
    simp only [tw, foldAll_tabW hμ hm hl, Pi.zero_apply, Polynomial.map_zero, smul_zero,
      sum_const_zero, zero_add, ← hα, ← hβ, smul_smul]
    rw [← add_smul, show α * -(α⁻¹ * β) + β = 0 by field_simp; ring, zero_smul]
  let s : (Fin (2 * μ) → K) →ₗ[K] (Fin μ → K × K) :=
    { toFun := fun u j => roundMsg μ (tabA μ a) (tw u) (rs.take j)
      map_add' := fun u v => funext fun j => by
        rw [Pi.add_apply, ← roundMsg_add, ← tabW_add, add_zero, ← smul_add, ← map_add]
      map_smul' := fun c u => funext fun j => by
        rw [Pi.smul_apply, RingHom.id_apply, ← roundMsg_smul, ← tabW_smul, smul_comm c,
          ← map_smul] }
  have inj : Function.Injective s := by
    refine (injective_iff_map_eq_zero s).2 fun u hu => mat_ker hd fun j hj => ?_
    have hs : ∀ j < μ, roundMsg μ (tabA μ a) (tw u) (rs.take j) = 0 :=
      fun j hj => congrFun hu ⟨j, hj⟩
    have hc := cubeSum_zero hl hr hs (hV u) j hj.le
    obtain ⟨t1, t2⟩ := two_rows (F := F) (m := m) (a := tabA μ a) hl (-(α⁻¹ * β) • E u) (E u) hj
    have hne := prod_take_ne hr j
    rw [hs j hj] at t1
    rw [hc, ← t1] at t2
    rw [dot_smul_right] at t1
    rw [← hdot, ← hdot]
    generalize ((rs.take j).map (1 - ·)).prod = γ at t1 hne
    exact ⟨by simpa [hne.1, h0, h1] using t1, by simpa [hne.2] using t2⟩
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, mul_comm])).1 inj
  set VP := ∑ r : Fin m, eqv μ rs (slot μ r) • (P r).map (algebraMap F K) with hVP
  have hVN : VP ∈ N := N.sum_mem fun r _ => N.smul_mem _ (hP r)
  obtain ⟨u, hu⟩ := sur fun j => -roundMsg μ (tabA μ a) (tabW μ P (-α⁻¹ • VP) 0) (rs.take j)
  have et : tabW μ P (-α⁻¹ • VP + -(α⁻¹ * β) • E u) (E u) =
      tabW μ P (-α⁻¹ • VP) 0 + tw u := by rw [← tabW_add, add_zero, zero_add]
  have hs : ∀ j < μ, roundMsg μ (tabA μ a)
      (tabW μ P (-α⁻¹ • VP + -(α⁻¹ * β) • E u) (E u)) (rs.take j) = 0 := fun j hj => by
    rw [et, roundMsg_add]
    exact add_eq_zero_iff_neg_eq.2 (congrFun hu ⟨j, hj⟩).symm
  have hV' : foldAll μ rs (tabW μ P (-α⁻¹ • VP + -(α⁻¹ * β) • E u) (E u)) 0 = 0 := by
    rw [et, foldAll_add, Pi.add_apply, hV, foldAll_tabW hμ hm hl, ← hVP, ← hα, smul_smul,
      show α * -α⁻¹ = -1 by field_simp]
    simp
  refine ⟨_, N.add_mem (N.smul_mem _ hVN) (N.smul_mem _ (hE u)), _, hE u, hs, hV', ?_⟩
  rw [← cubeSum_nil hμ hm hk]
  exact cubeSum_zero hl hr hs hV' 0 (Nat.zero_le _)

end Sylvanite.Nizk.ZkA
