import HashSignerSecurity.Base
/-! Means over product spaces; binomial counts and their negative correlation. -/
open Finset BigOperators
namespace HashSigs
theorem ex_pi {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (g : ι → α → ℝ) :
    𝔼 c : ι → α, ∏ j, g j (c j) = ∏ j, 𝔼 y, g j y := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib]
  rw [Fintype.prod_sum]; simp

theorem ex_eval {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (u : ι) (g : α → ℝ) :
    𝔼 c : ι → α, g (c u) = 𝔼 y, g y := by
  have := ex_pi (fun (j : ι) (y : α) => if j = u then g y else 1)
  simp only [Finset.prod_ite_eq', mem_univ, if_true] at this
  rw [this, Finset.prod_eq_single u] <;> simp
  intro b hb; simp [hb]

theorem ex_prod {α β : Type} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    𝔼 x, g x = 𝔼 a, 𝔼 b, g (a, b) := by
  rw [← Finset.expect_product, univ_product_univ]

theorem ex_ind {α : Type} [Fintype α] [DecidableEq α] (x : α) (r : ℝ) :
    𝔼 y, (if y = x then r else 0) = r / crd α := by
  rw [Fintype.expect_eq_sum_div_card]; simp

/-- A map that sends the uniform law to the uniform law. -/
def Bal {α β : Type} [Fintype α] [Fintype β] (π : α → β) : Prop :=
  ∀ g : β → ℝ, 𝔼 a, g (π a) = 𝔼 b, g b

theorem Bal.of_equiv {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty γ]
    (e : α ≃ β × γ) : Bal fun a => (e a).1 := by
  intro g
  rw [Fintype.expect_equiv e _ (fun x => g x.1) (fun _ => rfl), ex_prod]
  simp

theorem Bal.pi {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι] {π : α → β}
    (h : Bal π) : Bal fun (L : ι → α) j => π (L j) := by
  classical
  intro g
  have key : ∀ c : ι → β, g c = ∑ z : ι → β, g z * ∏ j, if c j = z j then (1 : ℝ) else 0 := by
    intro c
    rw [Finset.sum_eq_single c]
    · simp
    · intro z _ hz
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
      rw [Finset.prod_eq_zero (mem_univ j)] <;> simp [hj.symm]
    · simp
  rw [Finset.expect_congr rfl (fun a _ => key _), Finset.expect_congr rfl (fun a _ => key a),
    Finset.expect_sum_comm, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_expect, ← Finset.mul_expect,
    ex_pi (fun j (y : α) => if π y = z j then (1 : ℝ) else 0),
    ex_pi (fun j (y : β) => if y = z j then (1 : ℝ) else 0)]
  congr 1
  exact Finset.prod_congr rfl fun j _ => h (fun y => if y = z j then 1 else 0)

namespace Cover
variable {I : Type} [Fintype I] [DecidableEq I]
/-- Number of draws on index i. -/
def cnt {Q : ℕ} (a : Fin Q → I) (i : I) : ℕ := (univ.filter fun j => a j = i).card
/-- Binomial mean of φ. -/
noncomputable def bin (Q : ℕ) (p : ℝ) (φ : ℕ → ℝ) : ℝ :=
  ∑ g ∈ range (Q + 1), (Q.choose g : ℝ) * p ^ g * (1 - p) ^ (Q - g) * φ g

theorem ex_succ {Q : ℕ} (F : (Fin (Q + 1) → I) → ℝ) :
    𝔼 a, F a = 𝔼 y : I, 𝔼 a : Fin Q → I, F (Fin.cons y a) := by
  rw [← ex_prod (fun x : I × (Fin Q → I) => F (Fin.cons x.1 x.2))]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => I) _ _ (fun _ => rfl)).symm

omit [Fintype I] in
theorem cnt_cons {Q : ℕ} (y : I) (a : Fin Q → I) (i : I) :
    cnt (Fin.cons y a : Fin (Q + 1) → I) i = cnt a i + if y = i then 1 else 0 := by
  simp only [cnt, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; omega

theorem bin_succ (Q : ℕ) (p : ℝ) (φ : ℕ → ℝ) :
    bin (Q + 1) p φ = bin Q p φ + p * (bin Q p (fun g => φ (g + 1)) - bin Q p φ) := by
  have := Finset.sum_choose_succ_mul (R := ℝ) (fun i j => p ^ i * (1 - p) ^ j * φ i) Q
  simp only [bin, mul_assoc] at this ⊢
  rw [this, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  have : Q + 1 - g = Q - g + 1 := by have := mem_range.1 hg; omega
  rw [this]; ring

theorem ex_step [Nonempty I] (i : I) (A B : ℝ) :
    𝔼 y : I, (A + if y = i then B else 0) = A + 1 / crd I * B := by
  rw [Finset.expect_add_distrib, ex_ind]; simp; ring

theorem ex_cnt (Q : ℕ) (i : I) (φ : ℕ → ℝ) :
    𝔼 a : Fin Q → I, φ (cnt a i) = bin Q (1 / crd I) φ := by
  haveI : Nonempty I := ⟨i⟩
  induction Q generalizing φ with
  | zero => simp [bin, cnt]
  | succ Q ih =>
    rw [ex_succ, bin_succ, ← ex_step i]
    refine Finset.expect_congr rfl fun y _ => ?_
    simp only [cnt_cons]
    split_ifs
    · rw [ih (fun g => φ (g + 1))]; ring
    · simp [ih]

theorem bin_mono (Q : ℕ) (i : I) {φ ψ : ℕ → ℝ} (h : ∀ g, φ g ≤ ψ g) :
    bin Q (1 / crd I) φ ≤ bin Q (1 / crd I) ψ := by
  rw [← ex_cnt Q i, ← ex_cnt Q i]; exact Finset.expect_le_expect fun _ _ => h _

/-- Rising functions of the counts on two indices have covariance at most 0. -/
theorem neg_corr (Q : ℕ) {i i' : I} (hi : i ≠ i') (φ ψ : ℕ → ℝ) (hφ : Monotone φ) (hψ : Monotone ψ) :
    𝔼 a : Fin Q → I, φ (cnt a i) * ψ (cnt a i') ≤ bin Q (1 / crd I) φ * bin Q (1 / crd I) ψ := by
  haveI : Nonempty I := ⟨i⟩
  induction Q generalizing φ ψ with
  | zero => simp [bin, cnt]
  | succ Q ih =>
    rw [ex_succ, bin_succ, bin_succ]
    have m1 : Monotone fun g => φ (g + 1) := fun a b h => hφ (by omega)
    have m2 : Monotone fun g => ψ (g + 1) := fun a b h => hψ (by omega)
    have d1 := sub_nonneg.2 (bin_mono Q i (fun g => hφ (Nat.le_succ g)))
    have d2 := sub_nonneg.2 (bin_mono Q i (fun g => hψ (Nat.le_succ g)))
    have i0 := ih φ ψ hφ hψ
    have i1 := ih _ ψ m1 hψ
    have i2 := ih φ _ hφ m2
    simp only [Nat.succ_eq_add_one] at d1 d2
    generalize bin Q (1 / crd I) φ = A at *
    generalize bin Q (1 / crd I) ψ = B at *
    generalize bin Q (1 / crd I) (fun g => φ (g + 1)) = A' at *
    generalize bin Q (1 / crd I) (fun g => ψ (g + 1)) = B' at *
    calc _ ≤ 𝔼 y : I, ((A * B + if y = i then (A' - A) * B else 0) + if y = i' then A * (B' - B) else 0) := by
          refine Finset.expect_le_expect fun y _ => ?_
          simp only [cnt_cons]
          by_cases h1 : y = i
          · have h2 : ¬ y = i' := fun h => hi (h1.symm.trans h)
            simp only [h2, if_false, if_pos h1, add_zero]; linarith
          · by_cases h2 : y = i'
            · simp only [h1, if_false, if_pos h2, add_zero]; linarith
            · simp only [h1, h2, if_false, add_zero]; exact i0
      _ = A * B + 1 / crd I * ((A' - A) * B) + A * (B' - B) / crd I := by
          rw [Finset.expect_add_distrib, ex_step, ex_ind]
      _ ≤ _ := by
          have : 0 ≤ (1 / crd I) ^ 2 * ((A' - A) * (B' - B)) := by positivity
          have e : A * (B' - B) / crd I = 1 / crd I * (A * (B' - B)) := by ring
          rw [e]; nlinarith
end Cover
end HashSigs
