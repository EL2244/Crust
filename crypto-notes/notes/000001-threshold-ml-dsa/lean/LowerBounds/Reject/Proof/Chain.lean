import LowerBounds.Reject.Statement
/-! # The chain on bare numbers

Let `S k` be the best pass rate when parties `i < k` feed states of their choice. One party's bound gives
`S k ≤ ρ_k S (k + 1) + λ ε S k`, and the steps multiply from `S T ≤ 1` down to `S 0`. -/
noncomputable section
namespace LowerBounds.Reject
open Classical Function Finset

theorem chain_holds : Chain := by
  intro T X A P ρ e lam ε hA hP hρ hlam hlt step err x₀ hx₀
  let Adm := {x : Fin T → X // ∀ i, x i ∈ A i}
  have hne : Nonempty Adm := ⟨⟨x₀, hx₀⟩⟩
  let S : ℕ → ℝ := fun k => ⨆ x : Adm, P k x.1
  have hbdd : ∀ k, BddAbove (Set.range fun x : Adm => P k x.1) :=
    fun k => ⟨1, by rintro _ ⟨x, rfl⟩; exact (hP k x.1).2⟩
  have hS1 : ∀ k, S k ≤ 1 := fun k => ciSup_le fun x => (hP k x.1).2
  have hle : ∀ k (x : Adm), P k x.1 ≤ S k := fun k x => le_ciSup (hbdd k) x
  have hS0 : ∀ k, 0 ≤ S k := fun k => (hP k x₀).1.trans (hle k ⟨x₀, hx₀⟩)
  have hpos : 0 < 1 - lam * ε := by linarith
  let r : Fin T → ℝ := fun j => ρ j / (1 - lam * ε)
  have hr : ∀ j, 0 ≤ r j := fun j => div_nonneg (hρ j) hpos.le
  have hstep : ∀ j : Fin T, S j ≤ r j * S (j + 1) := by
    intro j
    refine ciSup_le fun x => ?_
    have h1 : (⨆ y : A j, P (j + 1) (update x.1 j y)) ≤ S (j + 1) := by
      have : Nonempty (A j) := (hA j).to_subtype
      refine ciSup_le fun y => ?_
      have hy : ∀ i, update x.1 j (y : X) i ∈ A i := by
        intro i
        by_cases h : i = j
        · subst h; simp [y.2]
        · simpa [update_of_ne h] using x.2 i
      exact hle (j + 1) ⟨_, hy⟩
    have h2 := step j x.1 x.2
    have h3 := err j x.1 x.2
    have h4 : ρ j * (⨆ y : A j, P (j + 1) (update x.1 j y)) ≤ ρ j * S (j + 1) :=
      mul_le_mul_of_nonneg_left h1 (hρ j)
    have h5 : lam * e j x.1 ≤ lam * (ε * P j x.1) := mul_le_mul_of_nonneg_left h3 hlam
    have h6 : P j x.1 * (1 - lam * ε) ≤ ρ j * S (j + 1) := by nlinarith
    have h7 : r j * S (j + 1) = ρ j * S (j + 1) / (1 - lam * ε) := by
      simp only [r]; ring
    rw [h7, le_div_iff₀ hpos]
    exact h6
  have key : ∀ m, m ≤ T → S (T - m) ≤ ∏ j ∈ univ.filter (fun j : Fin T => T - m ≤ (j : ℕ)), r j := by
    intro m
    induction m with
    | zero =>
      intro _
      have : univ.filter (fun j : Fin T => T - 0 ≤ (j : ℕ)) = ∅ := by
        ext j; simp [j.isLt]
      rw [this, prod_empty]
      exact hS1 _
    | succ m ih =>
      intro hm
      have hk : T - (m + 1) < T := by omega
      let k : Fin T := ⟨T - (m + 1), hk⟩
      have hk1 : (k : ℕ) + 1 = T - m := by simp [k]; omega
      have hs := hstep k
      rw [hk1] at hs
      have hset : univ.filter (fun j : Fin T => T - (m + 1) ≤ (j : ℕ)) =
          insert k (univ.filter (fun j : Fin T => T - m ≤ (j : ℕ))) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, k]
        constructor
        · intro h
          by_cases hj : (j : ℕ) = T - (m + 1)
          · left; exact Fin.ext hj
          · right; omega
        · rintro (h | h)
          · rw [h]
          · omega
      have hnot : k ∉ univ.filter (fun j : Fin T => T - m ≤ (j : ℕ)) := by
        simp [k]; omega
      rw [hset, prod_insert hnot]
      calc S (T - (m + 1)) = S k := rfl
        _ ≤ r k * S (T - m) := hs
        _ ≤ r k * ∏ j ∈ univ.filter (fun j : Fin T => T - m ≤ (j : ℕ)), r j :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (hr k)
  have h0 := key T le_rfl
  have hall : univ.filter (fun j : Fin T => T - T ≤ (j : ℕ)) = univ := by
    ext j; simp
  rw [hall, Nat.sub_self] at h0
  exact (hle 0 ⟨x₀, hx₀⟩).trans h0

end LowerBounds.Reject
