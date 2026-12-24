import LowerBounds.Reductions.Proof.LockSpace
/-! # Witness and control for the bound on locks

The chain lock meets the bound for the range test with equality. A single row of degree two breaks the bound for degree
one, so the premise on the degree is needed. -/
noncomputable section
namespace LowerBounds.Reductions.Witness
open Common Classical Finset MvPolynomial Matrix Module
variable {F : Type} [Field F] {k n s : ℕ}

/-- One chain for each value `i` of the key and each opened value `l`. Row `j` shows `(x_l - β_j) κ_j + κ_(j+1)`, and the last
row shows `(x_l - β_j) κ_j`. Value `i` of the key is the sum of the first secrets of its chains. If `x_l` is none of the
`β_j`, the chain unwinds from its end. If `x_l = β_j`, it breaks at row `j`. -/
def chain (k n s : ℕ) (β : ℕ → F) : Lock F n (Fin k × Fin n × Fin (s + 1)) (Fin k × Fin n × Fin (s + 1)) (Fin k) where
  M := of fun r c => (if c = r then X r.2.1 - C (β r.2.2) else 0) +
    if c.1 = r.1 ∧ c.2.1 = r.2.1 ∧ c.2.2.val = r.2.2 + 1 then 1 else 0
  Θ := of fun i c => if c.1 = i ∧ c.2.2 = 0 then 1 else 0

theorem chain_degree (β : ℕ → F) : (chain k n s β).Degree 1 := fun r c => by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> split_ifs
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by simp))
  all_goals simp

theorem chain_row (β : ℕ → F) (x : Fin n → F) (κ : Fin k × Fin n × Fin (s + 1) → F) (i l j) :
    ((chain k n s β).M.map (eval x)).mulVec κ (i, l, j) =
      (x l - β j) * κ (i, l, j) + if h : j.val + 1 < s + 1 then κ (i, l, ⟨j + 1, h⟩) else 0 := by
  simp only [mulVec, dotProduct, map_apply, chain, of_apply, map_add, apply_ite (eval x), map_sub, eval_X, eval_C, map_zero, map_one,
    add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  congr 1
  split_ifs with h
  · rw [sum_eq_single (i, l, ⟨j + 1, h⟩) (fun c _ hc => if_neg fun e => hc (Prod.ext e.1 (Prod.ext e.2.1 (Fin.ext e.2.2))))
      (by simp)]
    simp
  · exact sum_eq_zero fun c _ => if_neg fun e => by have := c.2.2.2; omega

theorem chain_releases (β : ℕ → F) (x : Fin n → F) (h : ∀ l, ∀ j < s + 1, x l ≠ β j) : (chain k n s β).gap x = 0 := by
  have : LinearMap.ker ((chain k n s β).M.map (eval x)).mulVecLin = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun κ hκ => funext fun ⟨i, l, j⟩ => ?_
    have row := fun j => (chain_row β x κ i l j).symm.trans (congrFun hκ _)
    induction j using Fin.reverseInduction with
    | last => simpa [sub_ne_zero.2 (h l s s.lt_succ_self)] using row (Fin.last s)
    | cast j ih =>
      have := row j.castSucc
      rw [dif_pos (by simp), show (⟨j.castSucc.val + 1, _⟩ : Fin (s + 1)) = j.succ from rfl, ih] at this
      simpa [sub_ne_zero.2 (h l j (by omega))] using this
  rw [Lock.gap, this, Submodule.map_bot, finrank_bot]

theorem chain_hides (β : ℕ → F) (x : Fin n → F) {l₀ : Fin n} {j₀ : ℕ} (hj : j₀ < s + 1) (h : x l₀ = β j₀) :
    (chain k n s β).gap x = k := by
  have : (LinearMap.ker ((chain k n s β).M.map (eval x)).mulVecLin).map (chain k n s β).Θ.mulVecLin = ⊤ := by
    refine eq_top_iff.2 fun u _ => ⟨fun c => if c.2.1 = l₀ then u c.1 * ∏ j ∈ range c.2.2, (β j - x l₀) else 0, ?_, ?_⟩
    · refine funext fun ⟨i, l, j⟩ => (chain_row β x _ i l j).trans ?_
      by_cases e : l = l₀
      · subst e
        have step : (x l - β j) * (u i * ∏ j ∈ range j, (β j - x l)) = -(u i * ∏ j ∈ range (j + 1), (β j - x l)) := by
          rw [prod_range_succ]; ring
        simp only [if_true, step, Pi.zero_apply]
        split_ifs with hl
        · simp
        · rw [prod_eq_zero (i := j₀) (mem_range.2 (by omega)) (by rw [h, sub_self])]; simp
      · simp [e]
    · funext i
      simp only [mulVecLin_apply, mulVec, dotProduct, chain, of_apply, ite_mul, one_mul, zero_mul]
      rw [sum_eq_single (i, l₀, 0) (fun c _ hc => ?_) (by simp)]
      · simp
      · split_ifs with e e'
        · exact absurd (Prod.ext e.1 (Prod.ext e' e.2)) hc
        all_goals rfl
  rw [Lock.gap, this, finrank_top, finrank_fin_fun]

/-- A linear lock for the range test that never errs and has exactly `1280 · 3136` rows for each value of its key. -/
theorem chain_meets (k : ℕ) : ∃ L : Lock Fq 1280 (Fin k × Fin 1280 × Fin 3136) (Fin k × Fin 1280 × Fin 3136) (Fin k),
    L.Degree 1 ∧ (∀ x, ¬ L.Errs k x) ∧ Fintype.card (Fin k × Fin 1280 × Fin 3136) = k * (1280 * 3136) := by
  have v : ∀ j : ℕ, (((j : Fq) - (1568 : ℕ)).val : ℤ) = (j % 8380417 - 1568) % 8380417 := fun j => by
    rw [val_shift, ZMod.val_natCast]; simp [q]
  refine ⟨chain k 1280 3135 fun j => (j : Fq) - (1568 : ℕ), chain_degree _, fun x => ?_, by simp⟩
  unfold Lock.Errs
  split_ifs with p
  · rw [chain_releases _ x fun l j hj e => ?_]
    · exact lt_irrefl _
    · have := p l; have := v j; rw [← e] at this; simp only [q] at *; omega
  · obtain ⟨l, hl⟩ := not_forall.1 p
    have := (x l).val_lt
    rw [chain_hides _ x (l₀ := l) (j₀ := ((x l).val + 1568) % 8380417) (by simp only [q] at *; omega) ?_]
    · exact lt_irrefl _
    · rw [show 8380417 = q from rfl, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel_right]

/-- The row `x (x - 1) κ`, with the key `κ`. -/
def square : Lock ℚ 1 Unit Unit Unit := ⟨of fun _ _ => X 0 * (X 0 - 1), of fun _ _ => 1⟩

theorem square_gap (t : ℚ) : square.gap (0 + t • 1) = if t * (t - 1) = 0 then 1 else 0 := by
  have e : ∀ κ : Unit → ℚ, (square.M.map (eval (0 + t • 1))).mulVec κ = fun _ => t * (t - 1) * κ () := fun κ => by
    funext _; simp [square, mulVec, dotProduct]
  split_ifs with h
  · have : (LinearMap.ker (square.M.map (eval (0 + t • 1))).mulVecLin).map square.Θ.mulVecLin = ⊤ :=
      eq_top_iff.2 fun u _ => ⟨u, (e u).trans (by funext _; simp [h]), by funext _; simp [square, mulVec, dotProduct]⟩
    rw [Lock.gap, this]; simp
  · have : LinearMap.ker (square.M.map (eval (0 + t • 1))).mulVecLin = ⊥ := LinearMap.ker_eq_bot'.2 fun κ hκ =>
      funext fun _ => (mul_eq_zero.1 (congrFun ((e κ).symm.trans hκ) ())).resolve_left h
    rw [Lock.gap, this]; simp

/-- Control: one row of degree two releases at two points and hides at two, which is more than degree one allows. -/
theorem degree_needed : (∀ t ∈ ({2, 3} : Finset ℚ), square.gap (0 + t • 1) ≤ 0) ∧
    (∀ t ∈ ({0, 1} : Finset ℚ), 1 ≤ square.gap (0 + t • 1)) ∧
    ¬ (1 - 0) * min #({2, 3} : Finset ℚ) #({0, 1} : Finset ℚ) ≤ 1 * Fintype.card Unit := by
  refine ⟨?_, ?_, by simp⟩ <;> simp only [square_gap] <;> norm_num

end LowerBounds.Reductions.Witness
