import RimeCapped.Proof.Any.Rejection.Facts
/-! # What an aimed team will still cost -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Real
open Any.Core (Stage)
variable {ι : Type} {M R Γ : ℝ} {S : Finset ι} {f r : ι → ℝ} {st : ι → Stage} {l : ι}

/-- The chance that a member at this stage ends with its flag set. -/
def toSet (M : ℝ) : Stage → ℝ | .shown => 1 / M | .flagged | .answered => 1 | _ => 0
/-- The moment of the flags that are left, and of the release above the threshold. Each response so far has put the threshold Γ aside. -/
def owe (M R Γ : ℝ) (S : Finset ι) (f r : ι → ℝ) (st : ι → Stage) : ℝ :=
  if ∀ l ∈ S, st l = .answered then 1 else exp (R * ∑ l ∈ S, if st l = .shown then f l else 0) *
    (1 + (∏ l ∈ S, toSet M (st l)) * (exp (R * ∑ l ∈ S, (r l + if st l = .answered then Γ else 0)) - 1))
theorem owe_congr {st' : ι → Stage} (h : ∀ l ∈ S, st l = st' l) : owe M R Γ S f r st = owe M R Γ S f r st' := by
  unfold owe
  rw [sum_congr rfl fun l hl => by rw [h l hl], prod_congr rfl fun l hl => by rw [h l hl],
    sum_congr (f := fun l => r l + _) rfl fun l hl => by rw [h l hl]]
  exact if_congr (forall₂_congr fun l hl => by rw [h l hl]) rfl rfl
theorem owe_update [DecidableEq ι] (hl : l ∈ S) (s : Stage) : owe M R Γ S f r (update st l s) =
    if s = .answered ∧ ∀ k ∈ S.erase l, st k = .answered then 1 else
      exp (R * ((if s = .shown then f l else 0) + ∑ k ∈ S.erase l, if st k = .shown then f k else 0)) *
        (1 + toSet M s * (∏ k ∈ S.erase l, toSet M (st k)) *
          (exp (R * ((r l + if s = .answered then Γ else 0) + ∑ k ∈ S.erase l, (r k + if st k = .answered then Γ else 0))) - 1)) := by
  have e (k) (hk : k ∈ S.erase l) : update st l s k = st k := update_of_ne (ne_of_mem_erase hk) ..
  unfold owe
  rw [← add_sum_erase _ _ hl, ← mul_prod_erase _ _ hl, ← add_sum_erase _ (fun l => r l + _) hl, update_self,
    sum_congr rfl fun k hk => by rw [e k hk], prod_congr rfl fun k hk => by rw [e k hk],
    sum_congr (f := fun l => r l + _) rfl fun k hk => by rw [e k hk]]
  refine if_congr ⟨fun h => ⟨by simpa using h l hl, fun k hk => (e k hk).symm.trans (h k (mem_of_mem_erase hk))⟩, fun h k hk => ?_⟩ rfl rfl
  by_cases c : k = l
  · subst c; simpa using h.1
  · rw [update_of_ne c]; exact h.2 k (mem_erase.2 ⟨c, hk⟩)
/-- The numbers that the bounds below need. -/
structure Sound (M R Γ : ℝ) (f r : ι → ℝ) : Prop where (M : 1 < M) (R : 0 ≤ R) (Γ : 0 ≤ Γ) (f : ∀ l, 0 ≤ f l) (r : ∀ l, 0 ≤ r l)
variable (H : Sound M R Γ f r)
include H
theorem Sound.toSet_mem (s : Stage) : 0 ≤ toSet M s ∧ toSet M s ≤ 1 := by
  have := H.M
  cases s <;> simp only [toSet, le_refl, zero_le_one, and_self]
  exact ⟨by positivity, (div_le_one (by linarith)).2 this.le⟩
theorem Sound.prod_mem (S : Finset ι) (st : ι → Stage) : 0 ≤ ∏ l ∈ S, toSet M (st l) ∧ ∏ l ∈ S, toSet M (st l) ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (H.toSet_mem _).1, prod_le_one₀ (fun _ _ => (H.toSet_mem _).1) fun _ _ => (H.toSet_mem _).2⟩
theorem Sound.flags (S : Finset ι) (st : ι → Stage) : 0 ≤ ∑ l ∈ S, if st l = .shown then f l else 0 :=
  sum_nonneg fun l _ => by split_ifs; exacts [H.f l, le_rfl]
theorem Sound.aside (S : Finset ι) (st : ι → Stage) : 0 ≤ ∑ l ∈ S, (r l + if st l = .answered then Γ else 0) :=
  sum_nonneg fun l _ => add_nonneg (H.r l) (by split_ifs; exacts [H.Γ, le_rfl])
theorem Sound.one_le (S : Finset ι) (st : ι → Stage) : 1 ≤ owe M R Γ S f r st := by
  unfold owe
  split_ifs
  · exact le_rfl
  · exact one_le_mul_of_one_le_of_one_le (one_le_exp (mul_nonneg H.R (H.flags S st))) (le_add_of_nonneg_right
      (mul_nonneg (H.prod_mem S st).1 (sub_nonneg.2 (one_le_exp (mul_nonneg H.R (H.aside S st))))))
omit H in
theorem owe_flag [DecidableEq ι] (hl : l ∈ S) (h : st l = .shown) : exp (R * f l) *
    (1 / M * owe M R Γ S f r (update st l .flagged) + (1 - 1 / M) * owe M R Γ S f r (update st l .done)) ≤ owe M R Γ S f r st := by
  conv_rhs => rw [← update_eq_self l st, h]
  simp only [owe_update hl, toSet, reduceCtorEq, false_and, if_false, if_true, mul_add R (f l), exp_add, zero_add]
  exact le_of_eq (by ring)
theorem Sound.refuse [DecidableEq ι] (hl : l ∈ S) (h : st l = .shown) : owe M R Γ S f r (update st l .done) ≤ owe M R Γ S f r st := by
  conv_rhs => rw [← update_eq_self l st, h]
  simp only [owe_update hl, reduceCtorEq, false_and, if_false, if_true, zero_add, add_zero]
  have a := one_le_exp (mul_nonneg H.R (add_nonneg (H.r l) (H.aside (S.erase l) st)))
  refine mul_le_mul (exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (H.f l)) H.R)) ?_ (by simp [toSet]) (exp_pos _).le
  have := mul_nonneg (mul_nonneg (H.toSet_mem .shown).1 (H.prod_mem (S.erase l) st).1) (sub_nonneg.2 a)
  simpa [toSet] using this
theorem Sound.answer [DecidableEq ι] (hl : l ∈ S) (h : st l = .flagged) : owe M R Γ S f r (update st l .answered) ≤ exp (R * Γ) * owe M R Γ S f r st := by
  have a := one_le_exp (mul_nonneg H.R H.Γ)
  have b := H.one_le S st
  conv_rhs => rw [← update_eq_self l st, h]
  rw [← update_eq_self l st, h] at b
  simp only [owe_update hl, toSet, reduceCtorEq, false_and, if_false, if_true, true_and, zero_add, add_zero, one_mul] at b ⊢
  split_ifs
  · exact one_le_mul_of_one_le_of_one_le a b
  · rw [mul_left_comm, add_right_comm (r l) Γ, mul_add R _ Γ, exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have := (H.prod_mem (S.erase l) st).2
    simp only [toSet] at this
    nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 this)]
omit H in
theorem owe_release [DecidableEq ι] (hl : l ∈ S) (h : st l = .flagged) (o : ∀ k ∈ S.erase l, st k = .answered) :
    owe M R Γ S f r (update st l .answered) = 1 ∧ exp (R * Γ) * owe M R Γ S f r st = exp (R * ∑ k ∈ S, (r k + Γ)) := by
  refine ⟨by rw [owe_update hl, if_pos ⟨rfl, o⟩], ?_⟩
  conv_lhs => rw [← update_eq_self l st, h]
  rw [owe_update hl, sum_congr rfl fun k hk => by rw [o k hk], prod_congr rfl fun k hk => by rw [o k hk],
    sum_congr (f := fun l => r l + _) rfl fun k hk => by rw [o k hk], ← add_sum_erase _ _ hl]
  simp only [toSet, reduceCtorEq, false_and, if_false, if_true, add_zero, sum_const_zero, mul_zero, exp_zero, prod_const_one, one_mul,
    add_sub_cancel, ← exp_add]
  congr 1; ring
omit H in
theorem exp_sum_le (hS : S.Nonempty) (a : ι → ℝ) : exp (∑ l ∈ S, a l) ≤ 1 / #S * ∑ l ∈ S, exp (#S * a l) := by
  have h : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  have := convexOn_exp.map_sum_le (t := S) (w := fun _ => 1 / (#S : ℝ)) (p := fun l => #S * a l) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul, ← mul_assoc, one_div, inv_mul_cancel₀ h.ne', one_mul] at this
  rwa [mul_sum, one_div]
/-- At the aim, by convexity over the members. -/
theorem Sound.aim (hS : S.Nonempty) (h : ∀ l ∈ S, st l = .shown) : owe M R Γ S f r st ≤ 1 + 1 / #S * ∑ l ∈ S,
    ((1 - 1 / M ^ #S) * exp (#S * R * f l) + 1 / M ^ #S * exp (#S * R * f l + #S * R * r l) - 1) := by
  have c : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  obtain ⟨p0, p1⟩ := H.prod_mem S fun _ => .shown
  simp only [toSet, prod_const, one_div_pow] at p0 p1
  obtain ⟨l, hl⟩ := hS
  rw [owe_congr (st' := fun _ => .shown) h, owe, if_neg fun a => nomatch a l hl]
  simp only [toSet, reduceCtorEq, if_false, if_true, add_zero, prod_const, one_div_pow]
  have a := exp_sum_le ⟨l, hl⟩ fun l => R * f l
  have b := exp_sum_le ⟨l, hl⟩ fun l => R * f l + R * r l
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, exp_add] at b
  rw [← mul_sum] at a
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, mul_assoc, ← mul_add (#S : ℝ)]
  have e : 1 / (#S : ℝ) * #S = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 p1), mul_le_mul_of_nonneg_left b p0]
end RimeCapped.Any.Teams
