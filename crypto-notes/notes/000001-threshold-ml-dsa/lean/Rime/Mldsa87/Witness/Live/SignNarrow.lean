import Rime.Mldsa87.Model.StampedRows
noncomputable section
namespace Rime.Mldsa87.Live.Sign
open Finset Real
variable {ρ : Row}
def calm (ρ : Row) : Digits ρ := fun a _ => ⟨ρ.bases[a] / 2, by omega⟩
def loud (ρ : Row) : Digits ρ := fun a p => if p.val < 64 then Fin.last _ else ⟨ρ.bases[a] / 2, by omega⟩
theorem calm_poly (a) : (calm ρ).poly a = 0 := by funext p; simp [Digits.poly, calm]
theorem loud_poly (a p) : (loud ρ).poly a p = if p.val < 64 then ((ρ.bases[a] / 2 : ℕ) : ℤ) else 0 := by
  unfold Digits.poly loud; split_ifs <;> simp; ring
theorem pivot_same {lam n : ℕ} (h : 0 < lam) (p : Fin n) : let T : Fin n → Fin n → ℤ × ℤ := fun i l => (if i = l then 2 ^ 11 * lam else 0, 0)
    pivot lam T p = some T := by
  intro T
  have l0 : (0 : ℤ) < 2 ^ 11 * lam := by positivity
  unfold pivot
  rw [if_neg]
  · refine congrArg some (funext fun i => funext fun l => ?_)
    by_cases c : p < i ∧ i ≤ l
    · rw [if_pos c]; simp [T, c.1.ne]
    · rw [if_neg c]
  · rintro (c | ⟨i, hi, c⟩)
    · simp only [T, if_true] at c; omega
    · simp only [T, if_true, if_neg hi.ne, abs_zero] at c
      rcases c with c | c | c | c <;> nlinarith
theorem narrowAt_zero {lam n k : ℕ} (h : 0 < lam) : narrowAt lam (fun (_ : Fin n) (_ : Fin k) => (0, 0)) = true := by
  have key (T : Fin n → Fin n → ℤ × ℤ) (e : T = fun i l => (if i = l then 2 ^ 11 * (lam : ℤ) else 0, 0)) (l : List (Fin n)) :
      (l.foldlM (pivot lam) T).isSome := by
    subst e
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.foldlM_cons, pivot_same h]; exact ih
  refine key _ (funext fun i => funext fun l => ?_) _
  simp only [mul_zero, add_zero, sub_zero, sum_const_zero, Int.zero_ediv]
  split_ifs
  · exact Prod.ext (by dsimp only; omega) rfl
  · rfl
theorem narrow_calm (h : 0 < ρ.lam) : narrow (fun _ => calm ρ) = true := by
  have z (s) : atRoot s 0 = (0, 0) := by simp [atRoot]
  simp only [narrow, calm_poly, z, narrowAt_zero h, ite_self, implies_true, decide_true]

theorem cs_ge {e : ℕ} (h : e < 64) : 11000 ≤ cs e := by
  have e1 : (e : ℝ) ≤ 64 := by exact_mod_cast h.le
  have x0 : 0 ≤ π * e / 256 := by positivity
  have x1 : π * e / 256 ≤ 0.8 := by rw [div_le_iff₀ (by norm_num)]; nlinarith [pi_lt_d2, pi_pos]
  have c := one_sub_sq_div_two_le_cos (x := π * e / 256)
  have r := (abs_le.1 (abs_sub_round (2 ^ 14 * cos (π * e / 256)))).2
  have : ((10999 : ℤ) : ℝ) < (cs e : ℝ) := by unfold cs; push_cast; nlinarith
  have := Int.cast_lt.1 this; omega
theorem loud_root (a) (h : 3 ≤ ρ.bases[a] / 2) : 2000000 ≤ (atRoot 0 ((loud ρ).poly a)).1 := by
  have b : (3 : ℤ) ≤ (ρ.bases[a] / 2 : ℕ) := by exact_mod_cast h
  have : ∑ p : Fin 256, (if p.val < 64 then (33000 : ℤ) else 0) ≤ (atRoot 0 ((loud ρ).poly a)).1 := by
    unfold atRoot
    dsimp only
    refine sum_le_sum fun p _ => ?_
    rw [loud_poly]; split_ifs with c
    · have := cs_ge c; simp only [Fin.val_zero, mul_zero, zero_add, mul_one]; nlinarith
    · simp
  exact le_trans (by decide +kernel) this
theorem narrowAt_loud {lam n k : ℕ} (w : Fin (n + 1) → Fin k → ℤ × ℤ) (h : ∀ j, 2000000 ≤ (w 0 j).1) (hk : 2 ^ 28 * lam ≤ 4 * 10 ^ 12 * k) :
    narrowAt lam w = false := by
  have s : (k : ℤ) * (4 * 10 ^ 12) ≤ ∑ j, ((w 0 j).1 * (w 0 j).1 + (w 0 j).2 * (w 0 j).2) := by
    have := card_nsmul_le_sum univ (fun j => (w 0 j).1 * (w 0 j).1 + (w 0 j).2 * (w 0 j).2) (4 * 10 ^ 12)
      fun j _ => by nlinarith [h j, mul_self_nonneg (w 0 j).2]
    simpa using this
  have hk' : (2 : ℤ) ^ 28 * lam ≤ 4 * 10 ^ 12 * k := by exact_mod_cast hk
  unfold narrowAt
  rw [List.finRange_succ, List.foldlM_cons, pivot, if_pos (.inl (by
    simp only [if_true]
    generalize ∑ j, ((w 0 j).1 * (w 0 j).1 + (w 0 j).2 * (w 0 j).2) = t at s
    omega))]
  rfl
theorem narrow_loud (hK : 0 < ρ.K) (hm : ρ.K ≤ ρ.m) (hb : ∀ b ∈ ρ.bases, 3 ≤ b / 2) (hl : 2 ^ 28 * ρ.lam ≤ 4 * 10 ^ 12 * ρ.m) :
    narrow (fun _ => loud ρ) = false := by
  have key : ∀ n, 0 < n → narrowAt ρ.lam (fun (_ : Fin n) a => atRoot 0 ((loud ρ).poly a)) = false := fun n hn => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact narrowAt_loud _ (fun a => loud_root a (hb _ (List.getElem_mem _))) hl
  refine decide_eq_false fun h => ?_
  have := h 0
  rw [if_pos hm, key _ hK] at this
  cases this
end Rime.Mldsa87.Live.Sign
