import Glaze.Vole.Statement.Chain
import Glaze.Vole.Proof.Tools
/-! # The keys of a chain: a proper check halves an affine set -/
noncomputable section
namespace Glaze.Vole.Chain
open Common Finset Function
open scoped Classical ENNReal
variable {W : Type} [AddCommGroup W] [Fintype W] {n : ℕ}

theorem halves {S A : Set W} (hS : Affine S) (hA : Affine A) (proper : ¬ S ⊆ A) : 2 * mean (unif W) (fun w => ind (w ∈ S ∩ A)) ≤ mean (unif W) fun w => ind (w ∈ S) := by
  obtain ⟨b, bS, bA⟩ := Set.not_subset.1 proper
  rcases (S ∩ A).eq_empty_or_nonempty with e | ⟨a, aS, aA⟩
  · simp [e]
  rw [two_mul]
  nth_rw 2 [← mean_unif_equiv (Equiv.addRight (a - b))]
  rw [← mean_add]
  refine mean_mono _ fun w _ => ?_
  by_cases h : w + (a - b) ∈ S ∩ A
  · have wS : w ∈ S := (show w + (a - b) - a + b = w by abel) ▸ hS _ h.1 a aS b bS
    have wA : w ∉ A := fun wA => bA ((show w - (w + (a - b)) + a = b by abel) ▸ hA w wA _ h.2 a aA)
    rw [ind_neg fun h => wA h.2, zero_add, ind_pos wS]; exact ind_le_one _
  · rw [show ind (Equiv.addRight (a - b) w ∈ S ∩ A) = 0 from ind_neg h, add_zero]; exact ind_mono And.left
theorem mean_prod (g : Fin n → W → ℝ≥0∞) : mean (unif (Fin n → W)) (fun k => ∏ r, g r (k r)) = ∏ r, mean (unif W) (g r) := by
  simp only [mean_unif, div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  rw [prod_univ_sum]; rfl

/-- The chance of a hit, for one choice of keys. -/
def value (k : Fin n → W) (p : Prog (Call (W := W) Affine n) (fun _ => Prop) Unit) (ended : Prop) (c : Fin n → ℕ) (hit : Prop) : ℝ≥0∞ :=
  mean (lawWith (host True k) p (ended, c, hit)) fun r => ind r.2.2.2
omit [Fintype W] in
theorem value_test (k : Fin n → W) (r w f e c) : value k (.ask (.test r w) f) e c False ≤ ind (k r = w) + value k (f False) e c False := by
  refine ((mean_bind ..).trans (mean_pure' ..)).trans_le ?_
  by_cases h : k r = w
  · exact (mean_ind_le_one ..).trans ((ind_pos h).ge.trans le_self_add)
  · simp only [h, or_self]; exact le_add_self
/-- After the end only tests read the keys. -/
theorem dead {E : (Fin n → W) → Prop} {a : ℝ≥0∞} (hE : ∀ r w, mean (unif (Fin n → W)) (fun k => ind (E k) * ind (k r = w)) ≤ a) (c) (p : Prog (Call (W := W) Affine n) (fun _ => Prop) Unit) :
    ∀ q, p.Calls tests q → mean (unif (Fin n → W)) (fun k => ind (E k) * value k p True c False) ≤ q * a := by
  induction p with
  | ret => intros; simp [value, lawWith]
  | draw p f ih =>
    intro q h
    simp only [value, lawWith, mean_bind, ← mean_mul]
    rw [mean_comm]; exact mean_le _ fun b _ => by simpa only [value, ← mean_mul] using ih b q (h b)
  | ask x f ih =>
    intro q h
    cases x with
    | check r A hA => simpa only [value, lawWith, host, true_or, if_true, mean_bind, mean_pure'] using ih False q (h.2 _)
    | test r w =>
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q from h.1)
      refine (mean_mono _ fun k _ => (mul_le_mul_right (value_test k r w f _ c) _).trans_eq (mul_add ..)).trans ?_
      rw [mean_add, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add (ih False q (h.2 _)) (hE r w)
/-- The weight of a failure after `m` proper passes, and of all later failures. -/
def once (m : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (m - 2)
def later (m : ℕ) : ℝ≥0∞ := (2 - m : ℕ) + 2 * 2⁻¹ ^ (m - 2)
theorem later_succ (m : ℕ) : later (m + 1) + once m = later m := by
  rcases m with _ | _ | m
  · norm_num [later, once]
  · norm_num [later, once]
  · simp only [later, once, show m + 1 + 1 + 1 - 2 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega, show 2 - (m + 1 + 1 + 1) = 0 by omega, show 2 - (m + 1 + 1) = 0 by omega,
      Nat.cast_zero, zero_add, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, two_mul]
theorem point {S : Fin n → Set W} {d : Fin n → ℕ} (hd : ∀ r, d r ≤ 2) (thin : ∀ r, mean (unif W) (fun w => ind (w ∈ S r)) ≤ 2⁻¹ ^ d r) (r w) :
    mean (unif (Fin n → W)) (fun k => ind (∀ r, k r ∈ S r) * ind (k r = w)) ≤ once (∑ r, d r) * (Fintype.card W : ℝ≥0∞)⁻¹ := by
  let g (t : Fin n) (x : W) : ℝ≥0∞ := if t = r then ind (x = w) else ind (x ∈ S t)
  refine (mean_mono (g' := fun k => ∏ t, g t (k t)) _ fun k _ => ?_).trans ?_
  · by_cases h : (∀ r, k r ∈ S r) ∧ k r = w
    · rw [ind_pos h.1, ind_pos h.2, one_mul]
      exact (prod_eq_one fun t _ => by simp only [g]; split_ifs with e; exacts [ind_pos (e ▸ h.2), ind_pos (h.1 t)]).ge
    · rw [← ind_and, ind_neg h]; exact zero_le
  · rw [mean_prod, ← prod_erase_mul _ _ (mem_univ r)]
    refine mul_le_mul' ((prod_le_prod' fun t ht => ?_).trans ((prod_pow_eq_pow_sum _ d _).trans_le (pow_le_pow_right_of_le_one' (by norm_num) ?_))) ?_
    · simpa only [g, if_neg (ne_of_mem_erase ht)] using thin t
    · have := sum_erase_add univ d (mem_univ r); have := hd r; omega
    · simp only [g, if_true]; exact ((mean_ind_eq _ w).trans (unif_apply w)).le
theorem alive (p : Prog (Call (W := W) Affine n) (fun _ => Prop) Unit) : ∀ q (S : Fin n → Set W) (c d : Fin n → ℕ), p.Calls tests q → (∀ r, Affine (S r)) → (∀ r, d r ≤ c r ∧ c r ≤ 2) →
    (∀ r, mean (unif W) (fun w => ind (w ∈ S r)) ≤ 2⁻¹ ^ d r) →
    mean (unif (Fin n → W)) (fun k => ind (∀ r, k r ∈ S r) * value k p False c False) ≤ q * (Fintype.card W : ℝ≥0∞)⁻¹ * (1 + later (∑ r, d r)) := by
  induction p with
  | ret => intros; simp [value, lawWith]
  | draw p f ih =>
    intro q S c d h hS hc thin
    simp only [value, lawWith, mean_bind, ← mean_mul]
    rw [mean_comm]; exact mean_le _ fun b _ => by simpa only [value, ← mean_mul] using ih b q S c d (h b) hS hc thin
  | ask x f ih =>
    intro q S c d h hS hc thin
    have d2 (r) : d r ≤ 2 := (hc r).1.trans (hc r).2
    cases x with
    | test r w =>
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q from h.1)
      refine (mean_mono _ fun k _ => (mul_le_mul_right (value_test k r w f _ c) _).trans_eq (mul_add ..)).trans ?_
      rw [mean_add, Nat.cast_succ, add_mul, add_mul, one_mul, add_comm]
      refine add_le_add (ih False q S c d (h.2 _) hS hc thin) ((point d2 thin r w).trans ?_)
      rw [mul_comm]
      exact mul_le_mul_right ((pow_le_one' (by norm_num) _).trans le_self_add) _
    | check r A hA =>
      by_cases full : 2 ≤ c r
      · simpa only [value, lawWith, host, full, or_true, if_true, mean_bind, mean_pure'] using ih False q S c d (h.2 _) hS hc thin
      have run (k : Fin n → W) : value k (.ask (.check r A hA) f) False c False = value k (f (k r ∈ A)) (k r ∉ A) (update c r (c r + 1)) False := by
        simp only [value, lawWith, host, full, or_self, if_false, mean_bind, mean_pure', true_and]
      have more {d' : Fin n → ℕ} (h : ∀ t, t ≠ r → d' t = d t) (h' : d' r ≤ d r + 1) (t) : d' t ≤ update c r (c r + 1) t ∧ update c r (c r + 1) t ≤ 2 := by
        by_cases e : t = r
        · subst e; rw [update_self]; have := hc t; omega
        · rw [update_of_ne e, h t e]; exact hc t
      by_cases sub : S r ⊆ A
      · refine (mean_mono _ fun k _ => ?_).trans (ih True q S _ d (h.2 _) hS (more (fun _ _ => rfl) (Nat.le_succ _)) thin)
        by_cases m : ∀ r, k r ∈ S r
        · rw [run, eq_true (sub (m r)), not_true]
        · rw [ind_neg m, zero_mul]; exact zero_le
      · have pass := ih True q (update S r (S r ∩ A)) _ (update d r (d r + 1)) (h.2 _)
          (fun t => by
            by_cases e : t = r
            · subst e; rw [update_self]; exact fun x hx y hy z hz => ⟨hS _ x hx.1 y hy.1 z hz.1, hA x hx.2 y hy.2 z hz.2⟩
            · rw [update_of_ne e]; exact hS t)
          (more (fun _ e => update_of_ne e ..) (update_self ..).le) fun t => by
            by_cases e : t = r
            · subst e
              rw [update_self, update_self, pow_succ', ← one_mul (mean _ _), ← ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_assoc]
              exact mul_le_mul_right ((halves (hS t) hA sub).trans (thin t)) _
            · rw [update_of_ne e, update_of_ne e]; exact thin t
        have fail := dead (point d2 thin) (update c r (c r + 1)) (f False) q (h.2 _)
        have s : ∑ t, update d r (d r + 1) t = ∑ t, d t + 1 := by
          rw [sum_update_of_mem (mem_univ r), ← sum_erase_add univ d (mem_univ r), sdiff_singleton_eq_erase]; omega
        rw [s] at pass
        rw [← later_succ, ← add_assoc, mul_add, mul_right_comm _ _ (once _), mul_assoc _ (once _)]
        refine le_trans ?_ (add_le_add pass fail)
        rw [← mean_add]
        refine mean_mono _ fun k _ => ?_
        rw [run]
        by_cases m : k r ∈ A
        · rw [eq_true m, not_true]
          refine le_add_right (mul_le_mul_left (ind_mono fun all t => ?_) _)
          by_cases e : t = r
          · subst e; rw [update_self]; exact ⟨all t, m⟩
          · rw [update_of_ne e]; exact all t
        · rw [eq_false m, not_false_eq_true]; exact le_add_self

theorem keys : Keys := by
  intro W _ _ n Q adv h
  have a := alive adv Q (fun _ => .univ) 0 0 h (fun _ _ _ _ _ _ _ => trivial) (fun _ => by simp) fun _ => by simp
  simp only [Set.mem_univ, implies_true, ind_true, one_mul, Pi.zero_apply, sum_const_zero] at a
  refine (chance_le (by simp [later]; finiteness) ((mean_bind ..).trans_le a)).trans_eq ?_
  norm_num [later]; ring

end Glaze.Vole.Chain
