import OneRound.Model
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Probability.UniformOn
import Mathlib.Tactic

/-! Finite probability: conditioning on a fibre, union bounds, tests. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {A B T : Type} [Fintype A] [Fintype B]

/-- The fibre of `σ` over `t`. -/
noncomputable def fibre (σ : A → T) (t : T) : Finset A := univ.filter fun a => σ a = t

/-- A nonnegative bound on the terms bounds the mean, over the empty set too. -/
theorem expect_le_of_nonneg {s : Finset T} {f : T → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ t ∈ s, f t ≤ c) :
    𝔼 t ∈ s, f t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · exact expect_le hs h

theorem expect_indicator (p : A → Prop) [DecidablePred p] :
    𝔼 a, (if p a then (1 : ℝ) else 0) = Pr p := by
  unfold Pr; congr!

theorem le_indicator {p : Prop} [Decidable p] {a : ℝ} (h1 : a ≤ 1) (h0 : ¬ p → a = 0) : a ≤ if p then 1 else 0 := by
  split_ifs with h
  exacts [h1, (h0 h).le]

theorem Pr_eq_card (p : A → Prop) : Pr p = #(univ.filter p) / Fintype.card A := by
  simp only [Pr, expect_eq_sum_div_card, sum_boole, card_univ]

/-- `Pr` is the uniform measure of Mathlib. -/
theorem Pr_eq_uniformOn [MeasurableSpace A] [MeasurableSingletonClass A] (p : A → Prop) :
    Pr p = (ProbabilityTheory.uniformOn Set.univ).real {a | p a} := by
  rw [Pr_eq_card, MeasureTheory.Measure.real, ProbabilityTheory.uniformOn_univ, ← coe_filter_univ,
    MeasureTheory.Measure.count_apply_finset]
  simp

theorem Pr_nonneg (p : A → Prop) : 0 ≤ Pr p :=
  expect_nonneg fun a _ => by positivity

theorem Pr_le_one (p : A → Prop) : Pr p ≤ 1 :=
  expect_le_of_nonneg zero_le_one fun a _ => by split_ifs <;> norm_num

theorem Pr_mono {p p' : A → Prop} (h : ∀ a, p a → p' a) : Pr p ≤ Pr p' :=
  expect_le_expect fun a _ => by
    by_cases hp : p a
    · simp [hp, h a hp]
    · simp only [hp, ite_false]; positivity

theorem Pr_or (p p' : A → Prop) : Pr (fun a => p a ∨ p' a) ≤ Pr p + Pr p' := by
  rw [Pr, Pr, Pr, ← expect_add_distrib]
  exact expect_le_expect fun a _ => by by_cases hp : p a <;> by_cases hp' : p' a <;> simp [hp, hp']

/-- A union bound in which two of the four events do not depend on the outcome. -/
theorem Pr_le_add {p p₁ p₂ : A → Prop} {a b : Prop} [Decidable a] [Decidable b]
    (h : ¬ a → ¬ b → ∀ w, p w → p₁ w ∨ p₂ w) :
    Pr p ≤ ((if a then 1 else 0) + if b then 1 else 0) + (Pr p₁ + Pr p₂) := by
  have := Pr_le_one p
  have := Pr_nonneg p₁
  have := Pr_nonneg p₂
  split_ifs with ha hb hb <;> try linarith
  simpa using (Pr_mono (h ha hb)).trans (Pr_or p₁ p₂)

theorem Pr_not [Nonempty A] (p : A → Prop) : Pr (fun a => ¬ p a) = 1 - Pr p := by
  rw [Pr, Pr, ← expect_const (univ_nonempty (α := A)) (1 : ℝ), ← expect_sub_distrib]
  exact expect_congr rfl fun a _ => by by_cases hp : p a <;> simp [hp]

theorem expect_prod (f : A × B → ℝ) : 𝔼 x, f x = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← univ_product_univ, expect_product]

theorem Pr_prod (p : A × B → Prop) : Pr p = 𝔼 a, Pr fun b => p (a, b) :=
  expect_prod _

theorem Pr_and_mem (s : Finset A) (p : A × B → Prop) :
    Pr (fun x => x.1 ∈ s ∧ p x) = (∑ a ∈ s, Pr fun b => p (a, b)) / Fintype.card A := by
  rw [Pr_prod, Fintype.expect_eq_sum_div_card, ← sum_subset (subset_univ s) fun a _ ha => by simp [Pr, ha]]
  exact congr($(sum_congr rfl fun a ha => by simp [ha]) / _)

theorem Pr_equiv (e : A ≃ B) (p : B → Prop) : Pr (fun a => p (e a)) = Pr p :=
  expect_equiv e (by simp) fun _ _ => rfl

/-- An event that reads one factor of a product has the probability that it has on the factor. -/
theorem Pr_marginal {C : Type} [Fintype C] [Nonempty C] (e : A ≃ B × C) (p : B → Prop) :
    Pr (fun a => p (e a).1) = Pr p := by
  rw [Pr_equiv e fun x => p x.1, Pr_prod]
  exact expect_congr rfl fun b _ => Fintype.expect_const (if p b then 1 else 0 : ℝ)

/-- Drawing `a` again, given `σ a`, does not change its law. -/
theorem expect_resample (σ : A → T) (f : A → T → ℝ) :
    𝔼 a, f a (σ a) = 𝔼 a, 𝔼 a' ∈ fibre σ (σ a), f a' (σ a) := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
  congr 1
  simp only [expect_eq_sum_div_card, sum_div]
  rw [sum_comm' (t' := univ) (s' := fun a => fibre σ (σ a)) (by simp [fibre, eq_comm])]
  refine sum_congr rfl fun a _ => ?_
  have hcard : ((fibre σ (σ a)).card : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero.2 ⟨a, by simp [fibre]⟩
  rw [sum_congr rfl (g := fun _ => f a (σ a) / (fibre σ (σ a)).card) fun a' ha' => by
    rw [(mem_filter.1 ha').2], sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]

/-- If no point is likely to lie in `Q a` given `σ a`, then `Q a` is likely to miss a small set chosen from `σ a`. -/
theorem Pr_meets {X : Type} (σ : A → T) (Q : A → Finset X) (good : T → Prop) (Z : T → Finset X) (k : ℕ) (η : ℝ)
    (hη : 0 ≤ η) (hZ : ∀ t, (Z t).card ≤ k)
    (light : ∀ a, good (σ a) → ∀ x ∈ Z (σ a), (𝔼 a' ∈ fibre σ (σ a), if x ∈ Q a' then (1 : ℝ) else 0) ≤ η) :
    Pr (fun a => good (σ a) ∧ ¬ Disjoint (Z (σ a)) (Q a)) ≤ k * η := by
  let count (a : A) (t : T) : ℝ := if good t then ∑ x ∈ Z t, if x ∈ Q a then 1 else 0 else 0
  calc Pr (fun a => good (σ a) ∧ ¬ Disjoint (Z (σ a)) (Q a))
      ≤ 𝔼 a, count a (σ a) := by
        refine expect_le_expect fun a _ => ?_
        split_ifs with h
        · obtain ⟨x, hxZ, hxQ⟩ := not_disjoint_iff.1 h.2
          simpa [count, h.1] using ⟨x, mem_inter.2 ⟨hxZ, hxQ⟩⟩
        · simp only [count]; positivity
    _ = 𝔼 a, 𝔼 a' ∈ fibre σ (σ a), count a' (σ a) := expect_resample σ count
    _ ≤ k * η := by
        refine expect_le_of_nonneg (by positivity) fun a _ => ?_
        by_cases hg : good (σ a)
        · simp only [count, hg, ite_true, expect_sum_comm]
          refine (sum_le_card_nsmul _ _ η (light a hg)).trans ?_
          rw [nsmul_eq_mul]
          gcongr
          exact hZ _
        · simp only [count, hg, ite_false, expect_const_zero]; positivity

/-- The mean of a function of `σ a`, as a sum over the values of `σ`. -/
theorem expect_eq_sum_values (σ : A → T) {S : Finset T} (hS : ∀ a, σ a ∈ S) (g : T → ℝ) :
    𝔼 a, g (σ a) = ∑ t ∈ S, g t * Pr fun a => σ a = t := by
  simp only [Pr, mul_expect, ← expect_sum_comm]
  exact expect_congr rfl fun a _ => by simp [hS a]

theorem Pr_eq_sum_values (σ : A → T) {S : Finset T} (hS : ∀ a, σ a ∈ S) (p : T → Prop) :
    Pr (fun a => p (σ a)) = ∑ t ∈ S, (if p t then 1 else 0) * Pr fun a => σ a = t :=
  expect_eq_sum_values σ hS fun t => if p t then 1 else 0

/-- A gap between two means of a function with values in `[0, 1]` is reached by a test. -/
theorem exists_test (σ : A → T) (ρ : B → T) (g : T → ℝ) (h0 : ∀ t, 0 ≤ g t) (h1 : ∀ t, g t ≤ 1) :
    ∃ test : T → Bool, (𝔼 a, g (σ a)) - 𝔼 b, g (ρ b) ≤ Pr (fun a => test (σ a) = true) - Pr fun b => test (ρ b) = true := by
  let test (t : T) : Bool := decide (Pr (fun b => ρ b = t) ≤ Pr fun a => σ a = t)
  let S := univ.image σ ∪ univ.image ρ
  have hσ : ∀ a, σ a ∈ S := by simp [S]
  have hρ : ∀ b, ρ b ∈ S := by simp [S]
  refine ⟨test, ?_⟩
  rw [expect_eq_sum_values σ hσ, expect_eq_sum_values ρ hρ,
    Pr_eq_sum_values σ hσ (test · = true), Pr_eq_sum_values ρ hρ (test · = true),
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  simp only [test, decide_eq_true_eq]
  split_ifs with h <;> nlinarith [h0 t, h1 t]

/-- A random choice that depends on `σ a` can be replaced by a fixed choice. -/
theorem exists_choice [Nonempty B] (σ : A → T) (F : T → Finset B) (f : A → B → ℝ) (h0 : ∀ a b, 0 ≤ f a b) :
    ∃ s : T → B, (𝔼 a, 𝔼 b ∈ F (σ a), f a b) ≤ 𝔼 a, f a (s (σ a)) := by
  choose s hs using fun t => Finite.exists_max fun b => 𝔼 a ∈ fibre σ t, f a b
  refine ⟨s, ?_⟩
  rw [expect_resample σ fun a t => 𝔼 b ∈ F t, f a b, expect_resample σ fun a t => f a (s t)]
  refine expect_le_expect fun a _ => ?_
  rw [expect_comm]
  exact expect_le_of_nonneg (expect_nonneg fun a' _ => h0 a' _) fun b _ => hs _ b

theorem exists_ge_expect [Nonempty A] (f : A → ℝ) : ∃ a, (𝔼 a, f a) ≤ f a :=
  (Finite.exists_max f).imp fun _ h => expect_le univ_nonempty fun a _ => h a

/-- An event is at most twice as likely given the value of a fair bit. -/
theorem Pr_bit_le (p : Bool × A → Prop) (β : Bool) : Pr (fun a => p (β, a)) ≤ 2 * Pr p := by
  have h0 := Pr_nonneg fun a => p (false, a)
  have h1 := Pr_nonneg fun a => p (true, a)
  rw [Pr_prod p, expect_eq_sum_div_card, Fintype.sum_bool, card_univ, Fintype.card_bool]
  cases β <;> push_cast <;> linarith

/-- A list of keys rarely holds an independent key. -/
theorem Pr_mem_le (l : A → Option B) :
    Pr (fun k => ∃ d, l d = some k) ≤ Fintype.card A / Fintype.card B := by
  rw [Pr_eq_card]
  gcongr
  refine (card_le_card_of_injOn some (fun k => ?_) (Option.some_injective B).injOn).trans (card_image_le (f := l))
  simp

/-- A set of at most `n` points that does not depend on `a` holds `a` with probability at most `n / |A|`. -/
theorem Pr_mem_set_le [Nonempty B] (S : B → Finset A) {n : ℕ}
    (h : ∀ b, (S b).card ≤ n) : Pr (fun x : A × B => x.1 ∈ S x.2) ≤ n / Fintype.card A := by
  rw [Pr_prod]
  refine (expect_comm _ _ _).trans_le (expect_le univ_nonempty fun b _ => ?_)
  refine (Pr_eq_card (· ∈ S b)).trans_le ?_
  gcongr
  simpa using h b

theorem Pr_le_of_injOn {p p' : A → Prop} (f : A → A) (inj : Set.InjOn f {a | p a}) (h : ∀ a, p a → p' (f a)) :
    Pr p ≤ Pr p' := by
  have count : #(univ.filter p) ≤ #(univ.filter p') :=
    card_le_card_of_injOn f (fun a ha => by simpa using h a (by simpa using ha)) (by simpa using inj)
  rw [Pr_eq_card, Pr_eq_card]
  gcongr

/-- Two events that an injection matches on `good` differ in probability by at most that of `¬ good`. -/
theorem abs_Pr_sub_le [Nonempty A] {p p' good : A → Prop} (f : A → A) (inj : Set.InjOn f {a | good a})
    (h : ∀ a, good a → (p (f a) ↔ p' a)) : |Pr p - Pr p'| ≤ Pr fun a => ¬ good a := by
  have side (q q' : A → Prop) (hq : ∀ a, good a → q' a → q (f a)) : Pr q' ≤ Pr q + Pr fun a => ¬ good a :=
    calc Pr q' ≤ Pr fun a => (good a ∧ q' a) ∨ ¬ good a := Pr_mono fun a _ => by tauto
      _ ≤ (Pr fun a => good a ∧ q' a) + Pr fun a => ¬ good a := Pr_or _ _
      _ ≤ _ := by gcongr; exact Pr_le_of_injOn f (inj.mono fun a ha => ha.1) fun a ha => hq a ha.1 ha.2
  have yes := side p p' fun a ha => (h a ha).2
  have no := side (fun a => ¬ p a) (fun a => ¬ p' a) fun a ha => mt (h a ha).1
  rw [Pr_not p, Pr_not p'] at no
  rw [abs_le]
  constructor <;> linarith

theorem Pr_eq_le {F : Type} (encode : A ↪ F) (y : F) : Pr (fun a => y = encode a) ≤ 1 / Fintype.card A := by
  have count : #(univ.filter fun a => y = encode a) ≤ 1 :=
    card_le_one.2 fun a ha b hb => encode.injective ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)
  rw [Pr_eq_card]
  gcongr
  exact_mod_cast count

/-- A guess at `a` that, up to a permutation of `b`, does not depend on `a` is right with probability `1 / |A|`. -/
theorem Pr_guess_le [Nonempty B] {F : Type} (encode : A ↪ F) (g : A × B → F) (e : A → B ≃ B) (g₀ : B → F)
    (h : ∀ a b, g (a, e a b) = g₀ b) : Pr (fun x => g x = encode x.1) ≤ 1 / Fintype.card A :=
  calc Pr (fun x => g x = encode x.1) = 𝔼 a, Pr fun b => g₀ b = encode a := by
        rw [Pr_prod]
        exact expect_congr rfl fun a _ => by rw [← Pr_equiv (e a)]; simp only [h]
    _ = 𝔼 b, Pr fun a => g₀ b = encode a := expect_comm _ _ _
    _ ≤ _ := expect_le univ_nonempty fun b _ => Pr_eq_le encode _

end OneRound
