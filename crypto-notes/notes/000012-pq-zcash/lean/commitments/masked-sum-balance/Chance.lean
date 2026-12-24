import Mathlib
/-! Probabilities over finite uniform choices, and algorithms that query an oracle. -/
namespace MaskedSum
open Finset BigOperators

open Classical in
/-- The fraction of the elements of a finite type that satisfy p. -/
noncomputable def pr {α : Type*} [Fintype α] (p : α → Prop) : ℝ :=
  (univ.filter p).card / Fintype.card α

/-- A deterministic adaptive algorithm: it outputs a value, or asks a query and continues with the answer. -/
inductive Alg (Q R Out : Type*) where
  | out : Out → Alg Q R Out
  | ask : Q → (R → Alg Q R Out) → Alg Q R Out

namespace Alg
variable {Q R Out Out' : Type*}

/-- The output under the oracle O. -/
def run (O : Q → R) : Alg Q R Out → Out
  | out o => o
  | ask x k => (k (O x)).run O

/-- The queries under the oracle O, in order. -/
def asked (O : Q → R) : Alg Q R Out → List Q
  | out _ => []
  | ask x k => x :: (k (O x)).asked O

/-- At most q queries, whatever the answers. -/
def AtMost : Alg Q R Out → ℕ → Prop
  | out _, _ => True
  | ask _ _, 0 => False
  | ask _ k, q + 1 => ∀ r, (k r).AtMost q

/-- Run the algorithm, then apply f to its output. -/
def map (f : Out → Out') : Alg Q R Out → Alg Q R Out'
  | out o => out (f o)
  | ask x k => ask x fun r => (k r).map f

@[simp] theorem run_map (f : Out → Out') (O : Q → R) (t : Alg Q R Out) : (t.map f).run O = f (t.run O) := by
  induction t with
  | out o => rfl
  | ask x k ih => exact ih _

@[simp] theorem asked_map (f : Out → Out') (O : Q → R) (t : Alg Q R Out) : (t.map f).asked O = t.asked O := by
  induction t with
  | out o => rfl
  | ask x k ih => simp [map, asked, ih]

/-- The queries when the answers are rs 0, rs 1, and so on. -/
def path : Alg Q R Out → (ℕ → R) → List Q
  | out _, _ => []
  | ask x k, rs => x :: (k (rs 0)).path fun n => rs (n + 1)

/-- AtMost q holds exactly when no sequence of answers leads to more than q queries. -/
theorem atMost_iff [Nonempty R] (t : Alg Q R Out) : ∀ q, t.AtMost q ↔ ∀ rs, (t.path rs).length ≤ q := by
  induction t with
  | out o => simp [AtMost, path]
  | ask x k ih => intro q; cases q with
    | zero => simp [AtMost, path]
    | succ q =>
      simp only [AtMost, ih, path, List.length_cons, Nat.add_le_add_iff_right]
      exact ⟨fun h rs => h _ _, fun h r rs => h fun n => n.casesOn r rs⟩

theorem atMost_map (f : Out → Out') (t : Alg Q R Out) : ∀ q, t.AtMost q → (t.map f).AtMost q := by
  induction t with
  | out o => intro q _; simp [map, AtMost]
  | ask x k ih => intro q h; cases q with
    | zero => exact h
    | succ q => exact fun r => ih r q (h r)
end Alg

/-! ### Working forms -/
section
variable {α β : Type*} [Fintype α] [Fintype β]

open Classical in
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; by_cases p <;> by_cases q <;> simp_all
theorem ind_or_le {p q r : Prop} (h : p → q ∨ r) : ind p ≤ ind q + ind r := by
  unfold ind; by_cases p <;> by_cases q <;> by_cases r <;> simp_all
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; by_cases p <;> by_cases q <;> simp_all
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

theorem pr_eq (p : α → Prop) : pr p = 𝔼 a, ind (p a) := by
  classical
  rw [pr, expect_eq_sum_div_card, card_univ]
  congr 1
  simp only [ind]
  rw [sum_boole]

theorem pr_nonneg (p : α → Prop) : 0 ≤ pr p := by unfold pr; positivity

theorem ex_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : 𝔼 a, f a ≤ 𝔼 a, g a :=
  expect_le_expect fun a _ => h a

theorem ex_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ 𝔼 a, f a := expect_nonneg fun a _ => h a

theorem ex_const [Nonempty α] (c : ℝ) : 𝔼 _a : α, c = c := expect_const univ_nonempty c

theorem ex_le [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : 𝔼 a, f a ≤ c :=
  (ex_mono h).trans (ex_const c).le

theorem pr_mono {p q : α → Prop} (h : ∀ a, p a → q a) : pr p ≤ pr q := by
  rw [pr_eq, pr_eq]; exact ex_mono fun a => ind_mono (h a)

theorem pr_or_le {p q r : α → Prop} (h : ∀ a, p a → q a ∨ r a) : pr p ≤ pr q + pr r := by
  rw [pr_eq, pr_eq, pr_eq, ← expect_add_distrib]; exact ex_mono fun a => ind_or_le (h a)

theorem ex_prod (f : α × β → ℝ) : 𝔼 x, f x = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← univ_product_univ, expect_product]

theorem ex_comm (f : α → β → ℝ) : 𝔼 a, 𝔼 b, f a b = 𝔼 b, 𝔼 a, f a b := expect_comm _ _ _

theorem ex_equiv (e : α ≃ β) (f : β → ℝ) : 𝔼 a, f (e a) = 𝔼 b, f b :=
  Fintype.expect_equiv e _ _ fun _ => rfl

theorem pr_le_of_card {p : α → Prop} (S : Finset α) (h : ∀ a, p a → a ∈ S) {c : ℝ} (hc : (S.card : ℝ) ≤ c) :
    pr p ≤ c / Fintype.card α := by
  classical
  unfold pr
  refine div_le_div_of_nonneg_right (le_trans (Nat.cast_le.mpr (card_le_card fun a ha => h a ?_)) hc) (by positivity)
  simpa using ha

theorem ex_sq_le (f : α → ℝ) : (𝔼 a, f a) ^ 2 ≤ 𝔼 a, f a ^ 2 := by
  rcases isEmpty_or_nonempty α with h | h
  · simp
  simpa [ex_const] using expect_mul_sq_le_sq_mul_sq univ f fun _ => 1

/-- Drawing a function is drawing it and then redrawing one value. -/
theorem ex_resample [DecidableEq α] [Nonempty β] (x : α) (f : (α → β) → ℝ) :
    𝔼 O, f O = 𝔼 r, 𝔼 O, f (Function.update O x r) := by
  let e : β × (α → β) ≃ β × (α → β) :=
    ⟨fun p => (p.2 x, Function.update p.2 x p.1), fun p => (p.2 x, Function.update p.2 x p.1),
      fun p => by simp, fun p => by simp⟩
  have h := ex_equiv e fun p => f p.2
  rw [ex_prod, ex_prod] at h
  simp only [ex_const] at h
  exact h.symm
end

section
variable {Z Z' W : Type*} [AddCommGroup Z] [AddCommGroup Z'] [AddCommGroup W] [Fintype Z] [Fintype Z']

theorem ex_shift (a : Z) (F : Z → ℝ) : 𝔼 z, F (a + z) = 𝔼 z, F z := ex_equiv (Equiv.addLeft a) F

open Classical in
theorem ex_hom_range (f : Z →+ W) (S : AddSubgroup W) [Fintype S] (h : f.range = S) (F : W → ℝ) :
    𝔼 z, F (f z) = 𝔼 w : S, F w := by
  subst h
  let s : f.range → Z := fun w => w.2.choose
  have hs : ∀ w, f (s w) = w := fun w => w.2.choose_spec
  calc 𝔼 z, F (f z) = 𝔼 w : f.range, 𝔼 z, F (f (s w + z)) := by
        simp only [ex_shift _ fun z => F (f z), ex_const]
    _ = 𝔼 z, 𝔼 w : f.range, F ((f.rangeRestrict z + w : f.range) : W) := by
        rw [ex_comm]; simp [hs, add_comm]
    _ = _ := by simp only [ex_shift _ fun w : f.range => F w, ex_const]

/-- A homomorphism sends a uniform element to a uniform element of its image. So two homomorphisms with one image,
shifted into one coset of it, give one distribution. -/
theorem ex_hom (f : Z →+ W) (g : Z' →+ W) (h : f.range = g.range) (a b : W) (hab : a - b ∈ g.range)
    (F : W → ℝ) : 𝔼 z, F (a + f z) = 𝔼 z, F (b + g z) := by
  classical
  obtain ⟨c, hc⟩ := hab
  rw [ex_hom_range f _ h fun w => F (a + w), ← ex_hom_range g _ rfl fun w => F (a + w),
    ← ex_shift c fun z => F (b + g z)]
  simp [hc, ← add_assoc]
end

#print axioms Alg.atMost_iff
end MaskedSum
