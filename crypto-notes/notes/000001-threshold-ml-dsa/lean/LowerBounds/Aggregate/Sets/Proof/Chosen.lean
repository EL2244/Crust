import LowerBounds.Aggregate.Sets.Statement.Chosen
import LowerBounds.Aggregate.Sets.Proof.Late
import LowerBounds.Aggregate.Proof.Hedged
/-! # Proof that a late choice fails -/
noncomputable section
namespace LowerBounds.Aggregate.Sets
open Classical Function Finset

theorem chosen_holds : Chosen := by
  intro S M D W C G F Ω₀ X _ _ _ _ _ _ _ _ _ _ _ _ A msg pick q₀ Q q n h ε p e chosen hm hp hP hx hh hi
  have : Nonempty S := ⟨chosen (e (Classical.arbitrary _))⟩
  have : Nonempty X := ⟨(e (Classical.arbitrary _)).2⟩
  have h1 := late_holds A msg pick q₀ Q q n ε hm hp hP
  have h2 : (Pr fun z : Coins A.Ω (S × M) D W C G F => ∃ s ∈ univ, ∃ s' ∈ univ,
      s ≠ s' ∧ z.μ (s, msg z.g) = z.μ (s', msg z.g)) ≤ Fintype.card S ^ 2 / Fintype.card D := by
    refine (Pr_exists _ _).trans ((sum_le_sum fun s _ => (Pr_exists _ _).trans (sum_le_sum fun s' _ =>
      (?_ : _ ≤ (1 : ℝ) / Fintype.card D))).trans_eq (by simp only [sum_const, card_univ, nsmul_eq_mul]; ring))
    let l : Lens (Coins A.Ω (S × M) D W C G F) D :=
      ⟨fun z => z.μ (s', msg z.g), fun z d => { z with μ := update z.μ (s', msg z.g) d }, by simp, by simp, by simp⟩
    exact l.Pr_le fun z => Pr_le_inv fun a b ha hb => by
      simp only [l, update_self] at ha hb
      rw [update_of_ne (by simpa using ha.1)] at ha hb
      rw [← ha.2, ← hb.2]
  let l : Lens (Coins A.Ω (S × M) D W C G F) X :=
    ⟨fun z => (e z.ω).2, fun z s => { z with ω := e.symm ((e z.ω).1, s) }, by simp, by simp, by simp⟩
  let T : Coins A.Ω (S × M) D W C G F → Finset S := fun z => ((A.honestCalls msg z).map fun c =>
    c.2.elim (fun x => invFun (fun s => z.μ (s, msg z.g)) x.1) Prod.fst).toFinset
  have h3 : (Pr fun z : Coins A.Ω (S × M) D W C G F => chosen (e z.ω) ∈ T z) ≤ h * p := l.Pr_le fun z => by
    have p0 : 0 ≤ p := (Pr_nonneg _).trans (hx (e z.ω).1 (Classical.arbitrary _))
    have c : ((T z).card : ℝ) ≤ h := by
      exact_mod_cast (List.toFinset_card_le _).trans ((List.length_map _).trans_le (hh z))
    refine (Pr_mono (F := fun x => ∃ s ∈ T z, chosen ((e z.ω).1, x) = s) fun x hx => ?_).trans ((Pr_exists _ _).trans
      ((sum_le_card_nsmul _ _ p fun s _ => hx _ s).trans ?_))
    · simp only [T, l, hi, Equiv.apply_symm_apply] at hx
      exact ⟨_, hx, rfl⟩
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right c p0
  refine (Pr_mono fun z ⟨w, hw⟩ => ?_).trans (((Pr_or _ _).trans (add_le_add h3 ((Pr_or _ _).trans
    (add_le_add h2 h1)))).trans_eq (add_assoc ..).symm)
  by_cases hs : A.Served msg z (chosen (e z.ω)) w
  swap
  · exact .inr (.inr (.inl ⟨_, w, hw, hs⟩))
  by_cases inj : Injective fun s => z.μ (s, msg z.g)
  swap
  · obtain ⟨s, s', a, b⟩ := not_injective_iff.1 inj
    exact .inr (.inl ⟨s, mem_univ _, s', mem_univ _, b, a⟩)
  refine .inl (List.mem_toFinset.2 (List.mem_map.2 ?_))
  rcases hs with hs | hs
  · exact ⟨_, List.mem_filter.2 ⟨hs, rfl⟩, leftInverse_invFun inj _⟩
  · exact ⟨_, List.mem_filter.2 ⟨hs, rfl⟩, rfl⟩

set_option exponentiation.threshold 600 in
theorem chosenNumbers_hold : ChosenNumbers := by
  intro h hh
  have e : (99 : ℕ).choose 66 = 197443926105102399225573693 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have : (h : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hh
  rw [e]
  refine (add_le_add_left (div_le_div_of_nonneg_right this (by positivity)) _).trans ?_
  norm_num
end LowerBounds.Aggregate.Sets
