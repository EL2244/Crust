import Mathlib
open Finset MvPolynomial
namespace Cut
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Classical in
/-- uniform probability on a finite type -/
noncomputable def pr {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ :=
  ((univ.filter E).card : ℝ) / Fintype.card Ω

section basic
variable {Ω : Type*} [Fintype Ω]
theorem pr_mono {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) : pr E ≤ pr E' := by
  unfold pr
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) (by positivity)
  simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact h _ hω

theorem pr_or (E E' : Ω → Prop) : pr (fun ω => E ω ∨ E' ω) ≤ pr E + pr E' := by
  classical
  unfold pr
  rw [← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
  refine le_trans (card_le_card fun ω hω => ?_) (card_union_le _ _)
  simpa using hω

theorem pr_ex {ι : Type*} (s : Finset ι) (E : ι → Ω → Prop) (b : ℝ) (h : ∀ i ∈ s, pr (E i) ≤ b) :
    pr (fun ω => ∃ i ∈ s, E i ω) ≤ s.card * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pr]
  | insert a s ha ih =>
    have h1 := ih fun i hi => h i (mem_insert_of_mem hi)
    have h2 := h a (mem_insert_self _ _)
    have h3 := pr_or (E a) (fun ω => ∃ i ∈ s, E i ω)
    rw [card_insert_of_notMem ha]; push_cast
    refine le_trans (pr_mono fun ω hω => by simpa using hω) (h3.trans (by linarith))

theorem pr_one (E : Ω → Prop) (h : ∀ a b, E a → E b → a = b) : pr E ≤ 1 / Fintype.card Ω := by
  classical
  unfold pr
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_one.2 fun a ha b hb => h a b (mem_filter.1 ha).2 (mem_filter.1 hb).2

theorem pr_prod {B : Type*} [Fintype B] [Nonempty B] (E : Ω × B → Prop) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ ω, pr (fun b => E (ω, b)) ≤ r) : pr E ≤ r := by
  classical
  unfold pr at *
  have hB : (0 : ℝ) < Fintype.card B := by positivity
  refine div_le_of_le_mul₀ (by positivity) hr ?_
  rw [card_filter, Fintype.sum_prod_type, Nat.cast_sum, Fintype.card_prod]
  calc _ ≤ ∑ _ω : Ω, r * Fintype.card B := sum_le_sum fun ω _ => by
        have := (div_le_iff₀ hB).1 (h ω)
        rw [card_filter] at this
        convert this
    _ = _ := by simp; ring

theorem pr_equiv {B : Type*} [Fintype B] (e : Ω ≃ B) (E : B → Prop) :
    pr (fun ω => E (e ω)) = pr E := by
  classical
  unfold pr
  rw [Fintype.card_congr e]
  congr 2
  exact card_equiv e (by simp)

theorem pr_fst {B : Type*} [Fintype B] [Nonempty B] (E : Ω → Prop) :
    pr (fun z : Ω × B => E z.1) = pr E := by
  classical
  unfold pr
  have hB : (Fintype.card B : ℝ) ≠ 0 := by positivity
  have : (univ.filter fun z : Ω × B => E z.1) = (univ.filter E) ×ˢ univ := by ext; simp
  rw [← mul_div_mul_right ((univ.filter E).card : ℝ) _ hB, Fintype.card_prod]
  have h2 := congrArg Finset.card this
  rw [card_product, card_univ] at h2
  push_cast
  congr 1
  exact_mod_cast h2

theorem pr_snd {B : Type*} [Fintype B] [Nonempty B] (E : Ω → Prop) :
    pr (fun z : B × Ω => E z.2) = pr E := by
  rw [← pr_fst (B := B) E, ← pr_equiv (Equiv.prodComm B Ω)]; rfl

/-- resampling answer k -/
theorem pr_fib {A : Type*} [Fintype A] [Nonempty A] {Q : ℕ} (k : Fin Q) (E : (Fin Q → A) → Prop)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ ω, pr (fun a => E (Function.update ω k a)) ≤ r) : pr E ≤ r := by
  let f : (Fin Q → A) × A → (Fin Q → A) × A := fun z => (Function.update z.1 k z.2, z.1 k)
  have hf : Function.Involutive f := fun z => by simp [f]
  rw [← pr_fst (B := A) E, ← pr_equiv hf.toPerm]
  exact pr_prod _ r hr h
end basic

variable {F : Type*} [Field F] [Fintype F] {n N : ℕ}

/-- the fingerprint: the sum over i of r i times the monomial mon i evaluated at xi -/
def fp (mon : Fin N → Fin n →₀ ℕ) (r : Fin N → F) (xi : Fin n → F) : F :=
  ∑ i, r i * ∏ v, xi v ^ mon i v

theorem sz (mon : Fin N → Fin n →₀ ℕ) (hm : Function.Injective mon) (D : ℕ)
    (hD : ∀ i, ∑ v, mon i v ≤ D) (r r' : Fin N → F) (h : r ≠ r') :
    pr (fun xi => fp mon r xi = fp mon r' xi) ≤ D / Fintype.card F := by
  classical
  let P : MvPolynomial (Fin n) F := ∑ i, monomial (mon i) (r i - r' i)
  have hP : P ≠ 0 := by
    intro h0
    apply h
    ext i
    have := congrArg (fun z => AddMonoidAlgebra.coeff z (mon i)) h0
    simp only [P, coeff_sum, coeff_monomial, hm.eq_iff, sum_ite_eq', mem_univ, ite_true] at this
    exact sub_eq_zero.1 this
  have hd : P.totalDegree ≤ D := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_monomial_le _ _).trans (by rw [Finsupp.sum_fintype _ _ (by simp)]; exact hD i)
  have s := schwartz_zippel_totalDegree hP univ
  have s' : ((#{f ∈ Fintype.piFinset fun _ : Fin n => (univ : Finset F) | eval f P = 0} : ℝ)
      / ((univ : Finset F).card : ℝ) ^ n) ≤ P.totalDegree / ((univ : Finset F).card : ℝ) := by
    have := (NNRat.cast_le (K := ℝ)).2 s
    push_cast at this
    exact this
  rw [card_univ] at s'
  refine le_trans (le_of_eq ?_) (s'.trans (by gcongr))
  unfold pr
  congr 1
  · congr 2
    ext xi
    simp only [mem_filter]
    simp [P, fp, eval_monomial, Finsupp.prod_fintype, sub_eq_zero]
  · simp

/-- early case: children with distinct u, coin (xi, la) -/
theorem early {C : Type*} (mon : Fin N → Fin n →₀ ℕ) (hm : Function.Injective mon) (D : ℕ)
    (hD : ∀ i, ∑ v, mon i v ≤ D) (s : Finset C) (rc : C → Fin N → F) (u : C → F)
    (hu : ∀ c ∈ s, ∀ c' ∈ s, u c = u c' → c = c') (r' : Fin N → F) (u' : F) :
    pr (fun z : (Fin n → F) × F => ∃ c ∈ s, (rc c, u c) ≠ (r', u') ∧
      fp mon (rc c) z.1 + z.2 * u c = fp mon r' z.1 + z.2 * u') ≤ (s.card + D) / Fintype.card F := by
  have h1 := pr_ex s (fun c (z : (Fin n → F) × F) => u c ≠ u' ∧
      fp mon (rc c) z.1 + z.2 * u c = fp mon r' z.1 + z.2 * u') (1 / Fintype.card F) fun c _ =>
    pr_prod _ _ (by positivity) fun xi => pr_one _ fun a b ha hb =>
      mul_right_cancel₀ (sub_ne_zero.2 ha.1) (by linear_combination ha.2 - hb.2)
  have h2 : pr (fun z : (Fin n → F) × F => ∃ c ∈ s, u c = u' ∧ rc c ≠ r' ∧
      fp mon (rc c) z.1 = fp mon r' z.1) ≤ D / Fintype.card F := by
    by_cases h : ∃ c ∈ s, u c = u' ∧ rc c ≠ r'
    · obtain ⟨c, hc, h, h'⟩ := h
      refine le_trans (pr_mono ?_) ((pr_fst (B := F) _).le.trans (sz mon hm D hD _ _ h'))
      rintro z ⟨c', hc', a, -, b⟩
      rwa [hu c hc c' hc' (h.trans a.symm)]
    · refine le_trans (pr_mono (E' := fun _ => False) ?_) (by simp [pr]; positivity)
      rintro z ⟨c', hc', a, b, -⟩
      exact h ⟨c', hc', a, b⟩
  refine le_trans (pr_mono ?_) ((pr_or _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring))))
  rintro z ⟨c, hc, h, e⟩
  by_cases hcu : u c = u'
  · refine Or.inr ⟨c, hc, hcu, fun hr => h (by rw [hr, hcu]), ?_⟩
    rw [hcu] at e; exact add_right_cancel e
  · exact Or.inl ⟨c, hc, hcu, e⟩

open Classical in
/-- tag load: at most 2Qp+2lam+1 queries carry any tag, except 2^-lam. -/
theorem load {A T : Type*} [Fintype A] [Nonempty A] (tg : A → T) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ τ, pr (fun a => tg a = τ) ≤ p) (Q lam : ℕ) (hQ : Q ≤ 2 ^ lam) :
    pr (fun ω : Fin Q → A => ∃ τ, 2 * Q * p + 2 * lam + 1 <
      ((univ.filter fun c => tg (ω c) = τ).card : ℝ)) ≤ 1 / 2 ^ lam := by
  have hA : (0 : ℝ) < Fintype.card A := by positivity
  have one : ∀ i : Fin Q, pr (fun ω : Fin Q → A => 2 * Q * p + 2 * lam <
      (((univ.erase i).filter fun c => tg (ω c) = tg (ω i)).card : ℝ)) ≤ 1 / 2 ^ (2 * lam) := by
    intro i
    let f : A → Fin Q → A → ℝ := fun a j s =>
      if j = i then (if s = a then 1 else 0) else if tg s = tg a then 2 else 1
    have f0 : ∀ a j s, 0 ≤ f a j s := fun a j s => by simp only [f]; split_ifs <;> norm_num
    have hexp : 1 + p ≤ (2 : ℝ) ^ (2 * p) := by
      rw [Real.rpow_def_of_pos two_pos]
      have := Real.add_one_le_exp (Real.log 2 * (2 * p))
      nlinarith [Real.log_two_gt_d9]
    have hE : ∑ ω : Fin Q → A, ∑ a, ∏ j, f a j (ω j)
        ≤ (Fintype.card A : ℝ) ^ Q * (2 : ℝ) ^ (2 * Q * p) := by
      rw [sum_comm]
      have : ∀ a, ∑ ω : Fin Q → A, ∏ j, f a j (ω j)
          ≤ (Fintype.card A * (2 : ℝ) ^ (2 * p)) ^ (Q - 1) := by
        intro a
        rw [← Fintype.prod_sum (f a), ← mul_prod_erase _ _ (mem_univ i)]
        have e1 : ∑ s, f a i s = 1 := by simp [f]
        have e2 : Q - 1 = (univ.erase i).card := by simp
        rw [e1, one_mul, e2, ← prod_const]
        refine prod_le_prod₀ (fun j _ => sum_nonneg fun s _ => f0 _ _ _) fun j hj => ?_
        have e3 : ∀ s, f a j s = 1 + if tg s = tg a then 1 else 0 := fun s => by
          simp only [f, (mem_erase.1 hj).1, ite_false]; split_ifs <;> norm_num
        have e4 := (div_le_iff₀ hA).1 (hp (tg a))
        simp only [e3, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_boole]
        nlinarith
      refine (sum_le_sum fun a _ => this a).trans ?_
      obtain ⟨k, rfl⟩ : ∃ k, Q = k + 1 := ⟨Q - 1, by have := i.2; omega⟩
      rw [sum_const, card_univ, nsmul_eq_mul, Nat.add_sub_cancel, mul_pow, ← mul_assoc, ← pow_succ',
        ← Real.rpow_mul_natCast two_pos.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        (by positivity)
      push_cast; nlinarith
    unfold pr
    set S := univ.filter (fun ω : Fin Q → A => 2 * Q * p + 2 * lam <
      (((univ.erase i).filter fun c => tg (ω c) = tg (ω i)).card : ℝ)) with hS
    have hM : (S.card : ℝ) * ((2 : ℝ) ^ (2 * Q * p) * 2 ^ (2 * lam))
        ≤ ∑ ω : Fin Q → A, ∑ a, ∏ j, f a j (ω j) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine le_trans (sum_le_sum fun ω hω => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        fun ω _ _ => sum_nonneg fun a _ => prod_nonneg fun j _ => f0 _ _ _)
      refine le_trans ?_ (single_le_sum (f := fun a => ∏ j, f a j (ω j))
        (fun a _ => prod_nonneg fun j _ => f0 _ _ _) (mem_univ (ω i)))
      have h := (mem_filter.1 hω).2
      have e : ∏ j, f (ω i) j (ω j) =
          2 ^ ((univ.erase i).filter fun c => tg (ω c) = tg (ω i)).card := by
        rw [← mul_prod_erase _ _ (mem_univ i), ← prod_const, prod_filter]
        have e1 : f (ω i) i (ω i) = 1 := by simp [f]
        rw [e1, one_mul]
        exact prod_congr rfl fun j hj => by simp only [f, (mem_erase.1 hj).1, ite_false]
      beta_reduce
      rw [e, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; exact h.le
    have h3 := hM.trans hE
    have h4 : (0 : ℝ) < (2 : ℝ) ^ (2 * Q * p) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, Fintype.card_fun, Fintype.card_fin]
    push_cast
    refine le_of_mul_le_mul_right ?_ h4
    convert h3 using 1
    rw [hS]; ring
  have h := pr_ex univ _ _ fun i _ => one i
  refine le_trans (pr_mono ?_) (h.trans ?_)
  · rintro ω ⟨τ, hτ⟩
    have hpos : 0 < (univ.filter fun c => tg (ω c) = τ).card := by
      have : (0 : ℝ) ≤ 2 * Q * p + 2 * lam + 1 := by positivity
      exact_mod_cast this.trans_lt hτ
    obtain ⟨i, hi⟩ := card_pos.1 hpos
    refine ⟨i, mem_univ _, ?_⟩
    rw [filter_erase, (mem_filter.1 hi).2]
    have := card_erase_add_one hi
    have h2 := congrArg (Nat.cast (R := ℝ)) this
    push_cast at h2
    linarith
  · have : (Q : ℝ) ≤ 2 ^ lam := by exact_mod_cast hQ
    rw [card_univ, Fintype.card_fin, two_mul, pow_add]
    calc _ ≤ (2 : ℝ) ^ lam * (1 / (2 ^ lam * 2 ^ lam)) := by gcongr
      _ = _ := by field_simp

theorem pairs (Q : ℕ) : ((univ.filter fun z : Fin Q × Fin Q => z.1 < z.2).card : ℝ) ≤ Q ^ 2 / 2 := by
  have h1 : (univ.filter fun z : Fin Q × Fin Q => z.1 < z.2).card
      ≤ (univ.filter fun z : Fin Q × Fin Q => ¬ z.1 < z.2).card :=
    card_le_card_of_injOn Prod.swap (fun z hz => by simp at hz ⊢; exact hz.le)
      Prod.swap_injective.injOn
  have h2 := card_filter_add_card_filter_not (s := univ) fun z : Fin Q × Fin Q => z.1 < z.2
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at h2
  have : 2 * (univ.filter fun z : Fin Q × Fin Q => z.1 < z.2).card ≤ Q * Q := by omega
  have : (2 : ℝ) * (univ.filter fun z : Fin Q × Fin Q => z.1 < z.2).card ≤ Q * Q := by
    exact_mod_cast this
  linarith

/-- f is uniform -/
def Unif {A B : Type*} [Fintype A] [Fintype B] (f : A → B) : Prop :=
  ∀ E : B → Prop, pr (fun a => E (f a)) = pr E

/-- g does not read answer k or later answers -/
def Before {A β : Type*} {Q : ℕ} (k : Fin Q) (g : (Fin Q → A) → β) : Prop :=
  ∀ ω j a, k ≤ j → g (Function.update ω j a) = g ω

theorem collision {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] (cl : A → B) (h : Unif cl)
    (Q : ℕ) : pr (fun ω : Fin Q → A => ∃ c c', c ≠ c' ∧ cl (ω c) = cl (ω c'))
      ≤ Q ^ 2 / 2 * (1 / Fintype.card B) := by
  have := pr_ex (univ.filter fun z : Fin Q × Fin Q => z.1 < z.2)
    (fun z (ω : Fin Q → A) => cl (ω z.1) = cl (ω z.2)) (1 / Fintype.card B) fun z hz =>
      pr_fib z.2 _ _ (by positivity) fun ω => by
        simp only [Function.update_self, Function.update_of_ne (mem_filter.1 hz).2.ne]
        rw [h (fun b => cl (ω z.1) = b)]
        exact pr_one _ fun a b ha hb => ha.symm.trans hb
  refine le_trans (pr_mono ?_) (this.trans (by gcongr; exact pairs Q))
  rintro ω ⟨c, c', hne, e⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(c, c'), by simpa using h, e⟩
  · exact ⟨(c', c), by simpa using h, e.symm⟩

/-- The event Relabel. ω k is the answer to the k-th distinct query; cl reads it as (tag, μ) and co as (ξ, α).
rc c is the record of query c. L indexes pairs (message on the list, slot), and tr y l is the tag and the copy
(rec', μ') of entry l at query y. -/
def Relabel {A T L : Type*} {Q : ℕ} (cl : A → T × F) (co : A → (Fin n → F) × F)
    (mon : L → Fin N → Fin n →₀ ℕ) (rc : Fin Q → (Fin Q → A) → Fin N → F)
    (tr : Fin Q → L → (Fin Q → A) → T × (Fin N → F) × F) (ω : Fin Q → A) : Prop :=
  ∃ y l c, c ≠ y ∧ (cl (ω c)).1 = (tr y l ω).1 ∧
    fp (mon l) (rc c ω) (co (ω y)).1 + (co (ω y)).2 * (cl (ω c)).2
      = fp (mon l) (tr y l ω).2.1 (co (ω y)).1 + (co (ω y)).2 * (tr y l ω).2.2 ∧
    ((rc c ω, (cl (ω c)).2) ≠ (tr y l ω).2 ∨ y < c)

/-- Theorem 14 under lazy sampling. hrec is (H1): record c reads neither answer c nor a later one.
htr is (H2): the same for the list at query y. -/
theorem relabel_le {A T L : Type*} [Fintype A] [Nonempty A] [Fintype T] [Nonempty T] [Fintype L]
    [Nonempty L] (cl : A → T × F) (co : A → (Fin n → F) × F) (hcl : Unif cl) (hco : Unif co)
    (mon : L → Fin N → Fin n →₀ ℕ) (hm : ∀ l, Function.Injective (mon l)) (D : ℕ)
    (hD : ∀ l i, ∑ v, mon l i v ≤ D) (Q lam : ℕ) (hQ : Q ≤ 2 ^ lam)
    (rc : Fin Q → (Fin Q → A) → Fin N → F) (hrec : ∀ c, Before c (rc c))
    (tr : Fin Q → L → (Fin Q → A) → T × (Fin N → F) × F) (htr : ∀ y l, Before y (tr y l)) :
    pr (Relabel cl co mon rc tr)
    ≤ Fintype.card L * (3.5 * Q ^ 2 / Fintype.card T + Q * (2 * lam + D + 2)) / Fintype.card F
      + 1 / 2 ^ lam := by
  classical
  set p : ℝ := 1 / Fintype.card T with hp
  set q : ℝ := 1 / Fintype.card F with hq
  have p0 : 0 ≤ p := by positivity
  have q0 : 0 ≤ q := by positivity
  have hpq : (1 : ℝ) / Fintype.card (T × F) = p * q := by
    rw [Fintype.card_prod, hp, hq]; push_cast; ring
  have e1 := load (fun a => (cl a).1) p p0 (fun τ => by
    rw [hcl (fun z => z.1 = τ), pr_fst (fun t : T => t = τ)]
    exact pr_one _ fun a b ha hb => ha.trans hb.symm) Q lam hQ
  have e2 := collision cl hcl Q
  rw [hpq] at e2
  have e3 : ∀ y : Fin Q, pr (fun ω : Fin Q → A => (co (ω y)).2 = 0) ≤ q := fun y =>
    pr_fib y _ _ q0 fun ω => by
      simp only [Function.update_self]
      rw [hco (fun z => z.2 = 0), pr_snd (fun t : F => t = 0)]
      exact pr_one _ fun a b ha hb => ha.trans hb.symm
  have e4 : ∀ (y : Fin Q) (l : L), pr (fun ω : Fin Q → A => ∃ c ∈ univ, y < c ∧
      (co (ω y)).2 ≠ 0 ∧ (cl (ω c)).1 = (tr y l ω).1 ∧
      fp (mon l) (rc c ω) (co (ω y)).1 + (co (ω y)).2 * (cl (ω c)).2
        = fp (mon l) (tr y l ω).2.1 (co (ω y)).1 + (co (ω y)).2 * (tr y l ω).2.2)
      ≤ (univ : Finset (Fin Q)).card * (p * q) := fun y l =>
    pr_ex _ _ _ fun c _ => pr_fib c _ _ (by positivity) fun ω => by
      rw [← hpq]
      refine le_trans (pr_mono ?_) ((hcl (fun z => (co (ω y)).2 ≠ 0 ∧ z.1 = (tr y l ω).1 ∧
        fp (mon l) (rc c ω) (co (ω y)).1 + (co (ω y)).2 * z.2
        = fp (mon l) (tr y l ω).2.1 (co (ω y)).1 + (co (ω y)).2 * (tr y l ω).2.2)).le.trans
        (pr_one _ fun a b ha hb => Prod.ext (ha.2.1.trans hb.2.1.symm)
          (mul_left_cancel₀ ha.1 (add_left_cancel (ha.2.2.trans hb.2.2.symm)))))
      rintro a ⟨h, h'⟩
      rwa [Function.update_self, Function.update_of_ne h.ne, hrec c ω c a le_rfl,
        htr y l ω c a h.le] at h'
  let s : Fin Q → L → (Fin Q → A) → Finset (Fin Q) := fun y l ω =>
    univ.filter fun c => c < y ∧ (cl (ω c)).1 = (tr y l ω).1
  have e5 : ∀ (y : Fin Q) (l : L), pr (fun ω : Fin Q → A =>
      (((s y l ω).card : ℝ) ≤ 2 * Q * p + 2 * lam + 1 ∧
        ∀ c ∈ s y l ω, ∀ c' ∈ s y l ω, (cl (ω c)).2 = (cl (ω c')).2 → c = c') ∧
      ∃ c ∈ s y l ω, (rc c ω, (cl (ω c)).2) ≠ ((tr y l ω).2.1, (tr y l ω).2.2) ∧
      fp (mon l) (rc c ω) (co (ω y)).1 + (co (ω y)).2 * (cl (ω c)).2
        = fp (mon l) (tr y l ω).2.1 (co (ω y)).1 + (co (ω y)).2 * (tr y l ω).2.2)
      ≤ (2 * Q * p + 2 * lam + 1 + D) * q := fun y l =>
    pr_fib y _ _ (by positivity) fun ω => by
      have hs : ∀ a, s y l (Function.update ω y a) = s y l ω := fun a =>
        filter_congr fun c _ => and_congr_right fun h => by
          rw [Function.update_of_ne h.ne, htr y l ω y a le_rfl]
      have hlt : ∀ c ∈ s y l ω, c < y := fun c hc => (mem_filter.1 hc).2.1
      by_cases hg : ((s y l ω).card : ℝ) ≤ 2 * Q * p + 2 * lam + 1 ∧
        ∀ c ∈ s y l ω, ∀ c' ∈ s y l ω, (cl (ω c)).2 = (cl (ω c')).2 → c = c'
      · have := early (mon l) (hm l) D (hD l) (s y l ω) (fun c => rc c ω)
          (fun c => (cl (ω c)).2) hg.2 (tr y l ω).2.1 (tr y l ω).2.2
        rw [← hco] at this
        refine le_trans (pr_mono ?_) (this.trans ?_)
        · rintro a ⟨-, c, hc, h⟩
          rw [hs] at hc
          rw [Function.update_self, Function.update_of_ne (hlt c hc).ne,
            hrec c ω y a (hlt c hc).le, htr y l ω y a le_rfl] at h
          exact ⟨c, hc, h⟩
        · rw [div_eq_mul_one_div]; gcongr; exact hg.1
      · refine le_trans (pr_mono (E' := fun _ => False) ?_) (by simp [pr]; positivity)
        rintro a ⟨h, -⟩
        rw [hs] at h
        refine hg ⟨h.1, fun c hc c' hc' e => h.2 c hc c' hc' ?_⟩
        rwa [Function.update_of_ne (hlt c hc).ne, Function.update_of_ne (hlt c' hc').ne]
  have e6 := pr_ex (univ : Finset (Fin Q × L)) _ _ fun z _ =>
    (pr_or _ _).trans (add_le_add (e3 z.1) ((pr_or _ _).trans (add_le_add (e4 z.1 z.2) (e5 z.1 z.2))))
  refine le_trans (pr_mono ?_)
    (((pr_or _ _).trans (add_le_add e1 ((pr_or _ _).trans (add_le_add e2 e6)))).trans ?_)
  · rintro ω ⟨y, l, c, hne, ht, he, hx⟩
    rw [or_iff_not_imp_left, or_iff_not_imp_left]
    intro n1 n2
    refine ⟨(y, l), mem_univ _, ?_⟩
    rw [or_iff_not_imp_left]
    intro hla
    rcases lt_or_gt_of_ne hne with h | h
    · refine Or.inr ⟨⟨?_, fun a ha b hb e => ?_⟩, c, mem_filter.2 ⟨mem_univ _, h, ht⟩,
        hx.resolve_right h.not_gt, he⟩
      · refine le_trans (Nat.cast_le.2 (card_le_card fun a ha => ?_))
          (not_lt.1 fun hh => n1 ⟨(tr y l ω).1, hh⟩)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.2⟩
      · by_contra hab
        exact n2 ⟨a, b, hab, Prod.ext ((mem_filter.1 ha).2.2.trans (mem_filter.1 hb).2.2.symm) e⟩
    · exact Or.inl ⟨c, mem_univ _, h, hla, ht, he⟩
  · have hL : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [div_eq_mul_one_div _ (Fintype.card T : ℝ), div_eq_mul_one_div _ (Fintype.card F : ℝ),
      ← hp, ← hq]
    have : (0 : ℝ) ≤ (Fintype.card L - 1) * (Q ^ 2 / 2 * (p * q)) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith

/-! The 32-byte token: t = 95, b = 156, K f = 31 * 11, Δ = 512 in two variables, λ = 128. -/

/-- two variables and degree 512 give 131,841 monomials -/
theorem monomials : ∃ mon : Fin 131841 → Fin 2 →₀ ℕ, Function.Injective mon ∧ ∀ i, ∑ v, mon i v ≤ 512 := by
  obtain ⟨S, hS, hm⟩ : ∃ S : Finset (Σ _ : ℕ, ℕ), S.card = 131841 ∧ ∀ x ∈ S, x.1 + x.2 ≤ 512 := by
    refine ⟨(range 513).sigma fun a => range (513 - a), ?_, fun x hx => ?_⟩
    · rw [card_sigma]; simp only [card_range]; decide +kernel
    · simp only [mem_sigma, mem_range] at hx; omega
  let e := (S.equivFinOfCardEq hS).symm
  refine ⟨fun i => Finsupp.equivFunOnFinite.symm ![(e i).1.1, (e i).1.2], fun i j h => ?_, fun i => ?_⟩
  · have h := Finsupp.equivFunOnFinite.symm.injective h
    exact e.injective (Subtype.ext (Sigma.ext (congrFun h 0) (heq_of_eq (congrFun h 1))))
  · have := hm _ (e i).2
    simp only [Fin.sum_univ_two, Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

example : Nat.card (GaloisField 2 156) = 2 ^ 156 := GaloisField.card 2 156 (by norm_num)

/-- an answer with independent parts is uniform under both readings -/
theorem unif_prod {B C : Type*} [Fintype B] [Fintype C] [Nonempty B] [Nonempty C] :
    Unif (Prod.fst : B × C → B) ∧ Unif (Prod.snd : B × C → C) := ⟨pr_fst, pr_snd⟩

/-- at these sizes, 2^120 queries relabel with probability below 0.6 -/
theorem token_32 {A T L : Type*} [Fintype A] [Nonempty A] [Fintype T] [Nonempty T] [Fintype L] [Nonempty L]
    (hT : Fintype.card T = 2 ^ 95) (hF : Fintype.card F = 2 ^ 156) (hL : Fintype.card L = 31 * 11)
    (cl : A → T × F) (co : A → (Fin n → F) × F) (hcl : Unif cl) (hco : Unif co)
    (mon : L → Fin N → Fin n →₀ ℕ) (hm : ∀ l, Function.Injective (mon l))
    (hD : ∀ l i, ∑ v, mon l i v ≤ 512) (Q : ℕ) (hQ : Q ≤ 2 ^ 120)
    (rc : Fin Q → (Fin Q → A) → Fin N → F) (hrec : ∀ c, Before c (rc c))
    (tr : Fin Q → L → (Fin Q → A) → T × (Fin N → F) × F) (htr : ∀ y l, Before y (tr y l)) :
    pr (Relabel cl co mon rc tr) < 0.6 := by
  refine (relabel_le cl co hcl hco mon hm 512 hD Q 128 (hQ.trans (by norm_num)) rc hrec tr htr).trans_lt ?_
  have : (Q : ℝ) ≤ 2 ^ 120 := by exact_mod_cast hQ
  rw [hT, hF, hL]
  push_cast
  calc _ ≤ (31 * 11 : ℝ) * (3.5 * (2 ^ 120) ^ 2 / 2 ^ 95 + 2 ^ 120 * (2 * 128 + 512 + 2)) / 2 ^ 156
        + 1 / 2 ^ 128 := by gcongr <;> norm_num
    _ < _ := by norm_num

/-! What the game rests on, with two queries, one slot and a record of one value under the monomial 1. -/
section pins
variable {A T : Type*} [Fintype A] [Nonempty A] (cl : A → T × F) (co : A → (Fin n → F) × F)

lemma pr_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop} (h : ∀ ω, E ω) : pr E = 1 := by
  simp [pr, h]

/-- An attacker within (H1) and (H2): fix a tag and a copy, and hope that a later child matches.
It wins with probability at least 1 / (|T| |F|). -/
theorem late_match [Fintype T] (hcl : Unif cl) (τ : T) :
    1 / (Fintype.card T * Fintype.card F : ℝ) ≤
      pr (Relabel (Q := 2) (L := Unit) (N := 1) cl co (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => (τ, 0, 0))) := by
  classical
  have h1 : pr (fun ω : Fin 2 → A => cl (ω 1) = (τ, 0)) = 1 / (Fintype.card T * Fintype.card F : ℝ) := by
    have := pr_equiv (finTwoArrowEquiv A) (fun z => cl z.2 = (τ, 0))
    rw [pr_snd (B := A) (fun a => cl a = (τ, 0)), hcl (fun z => z = (τ, 0))] at this
    refine this.trans ?_
    unfold pr
    rw [card_eq_one.2 ⟨(τ, 0), by ext; simp⟩]; simp
  rw [← h1]
  exact pr_mono fun ω h => ⟨0, (), 1, by decide, by rw [h], by rw [h]; rfl, Or.inr (by decide)⟩

/-- Without (H1): the record of the child (query 0) is chosen after the parent's challenges (query 1).
The list obeys (H2), and Relabel is certain. -/
theorem without_H1 :
    (∀ y, Before y fun ω : Fin 2 → A => if y = 1 then ((cl (ω 0)).1, (0 : Fin 1 → F), (cl (ω 0)).2 + 1)
      else ((cl (Classical.arbitrary A)).1, 0, 0)) ∧
    pr (Relabel (Q := 2) (L := Unit) (N := 1) cl co (fun _ _ => 0) (fun _ ω _ => (co (ω 1)).2)
      (fun y _ ω => if y = 1 then ((cl (ω 0)).1, 0, (cl (ω 0)).2 + 1)
        else ((cl (Classical.arbitrary A)).1, 0, 0))) = 1 := by
  refine ⟨fun y ω j a h => ?_, pr_true fun ω => ⟨1, (), 0, by decide, by simp, ?_, Or.inl ?_⟩⟩
  · by_cases hy : y = 1
    · subst hy
      have : (0 : Fin 2) ≠ j := by rintro rfl; exact absurd h (by decide)
      simp [Function.update_of_ne this]
    · simp [hy]
  · simp [fp]; ring
  · simp

/-- Without (H2): the list of the parent (query 0) reads the later answer of the child (query 1).
The records are constant, and Relabel is certain. -/
theorem without_H2 :
    pr (Relabel (Q := 2) (L := Unit) (N := 1) cl co (fun _ _ => 0) (fun _ _ _ => 0)
      (fun _ _ ω => ((cl (ω 1)).1, 0, (cl (ω 1)).2))) = 1 :=
  pr_true fun ω => ⟨0, (), 1, by decide, rfl, rfl, Or.inr (by decide)⟩
end pins
end Cut
#print axioms Cut.relabel_le
#print axioms Cut.monomials
#print axioms Cut.token_32
#print axioms Cut.late_match
#print axioms Cut.without_H1
#print axioms Cut.without_H2
