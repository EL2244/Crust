import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The general forking lemma

After Bellare and Neven, "Multi-signatures in the plain public-key model and a general forking
lemma" (CCS 2006), which abstracts Pointcheval and Stern (J. Cryptology 2000). All probabilities
are over uniform choices from finite sets. One generalisation: the answers of the oracle are mapped
to challenges by a function `φ`, such as the reduction of a long string modulo `n`, and the two runs
must differ in the challenge, not only in the answer. Earlier mechanised forking lemmas
are in VCVio, in Lean (Tuma and Hopper, ePrint 2024/1819; Tuma, Dao, Waters, Hicks and Hopper, ePrint
2026/899), and in EasyCrypt (Firsov and Janků, ePrint 2025/573); the present proof does not use them.
-/
namespace NistP
open Finset
open scoped BigOperators

open Classical in
/-- One if `p` holds, else zero. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

/-- The probability of `p` for a uniform element of a finite type. -/
noncomputable def pr {α : Type*} [Fintype α] (p : α → Prop) : ℝ := 𝔼 x, ind (p x)

theorem ind_of {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_of hp, ind_of (h hp)]
  · rw [ind_of_not hp]; exact ind_nonneg q

section
variable {α β : Type*} [Fintype α] [Fintype β]

/-- `pr` is the number of favourable cases over the number of all cases. -/
theorem pr_eq_card (p : α → Prop) [DecidablePred p] : pr p = (#{x | p x} : ℝ) / Fintype.card α := by
  rw [pr, Fintype.expect_eq_sum_div_card, ← sum_boole]
  congr 2; funext x; unfold ind; congr

theorem pr_nonneg (p : α → Prop) : 0 ≤ pr p := expect_nonneg fun _ _ => ind_nonneg _

theorem pr_le_one [Nonempty α] (p : α → Prop) : pr p ≤ 1 :=
  expect_le univ_nonempty fun _ _ => ind_le_one _

theorem pr_mono {p q : α → Prop} (h : ∀ x, p x → q x) : pr p ≤ pr q :=
  expect_le_expect fun x _ => ind_mono (h x)

theorem expect_prod (f : α × β → ℝ) : 𝔼 x, f x = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← univ_product_univ, expect_product]

theorem pr_prod (p : α × β → Prop) : pr p = 𝔼 a, pr fun b => p (a, b) := expect_prod _

theorem pr_equiv (e : α ≃ β) (p : β → Prop) : pr (fun x => p (e x)) = pr p :=
  Fintype.expect_equiv e _ _ fun _ => rfl

theorem sq_expect_le [Nonempty α] (f : α → ℝ) : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ f fun _ => 1

/-- One coordinate of a uniform function is uniform. -/
theorem expect_apply_coord [DecidableEq α] [Nonempty β] (i : α) (f : β → ℝ) :
    𝔼 h : α → β, f (h i) = 𝔼 t, f t := by
  rw [Fintype.expect_equiv (Equiv.funSplitAt i β) (fun h => f (h i)) (fun x => f x.1) fun _ => rfl,
    expect_prod]
  simp

/-- A uniform tape is a uniform first cell and a uniform rest. -/
theorem expect_tape_succ {q : ℕ} (f : (Fin (q + 1) → β) → ℝ) :
    𝔼 h, f h = 𝔼 t, 𝔼 h : Fin q → β, f (Fin.cons t h) := by
  rw [← expect_prod fun x : β × (Fin q → β) => f (Fin.cons x.1 x.2)]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => β) _ _ fun _ => rfl).symm

end

/-- The losses of two independent draws add up. -/
theorem pr_prod_le {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Nonempty α]
    [Nonempty δ] {g : α → β} {g' : γ → δ} {ε ε' : ℝ}
    (h : ∀ p : β → Prop, pr (fun a => p (g a)) ≤ pr p + ε)
    (h' : ∀ p : δ → Prop, pr (fun c => p (g' c)) ≤ pr p + ε') (p : β × δ → Prop) :
    pr (fun x : α × γ => p (g x.1, g' x.2)) ≤ pr p + (ε + ε') := by
  rw [pr, pr, expect_prod, expect_prod]
  refine (expect_le_expect fun a _ => h' fun d => p (g a, d)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← add_assoc]
  refine add_le_add_left ?_ _
  simp only [pr]
  rw [expect_comm, expect_comm (f := fun b d => ind (p (b, d)))]
  refine (expect_le_expect fun d _ => h fun b => p (b, d)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]; rfl

/-- If one draw through `g` raises no probability by more than `ε`, then `k` independent draws raise
none by more than `k ε`. -/
theorem pr_draws_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (g : α → β) {ε : ℝ}
    (h : ∀ p : β → Prop, pr (fun a => p (g a)) ≤ pr p + ε) (k : ℕ) (p : (Fin k → β) → Prop) :
    pr (fun a : Fin k → α => p fun i => g (a i)) ≤ pr p + k * ε := by
  induction k with
  | zero =>
    have e (x : Fin 0 → β) : ind (p x) = ind (p default) := by rw [Subsingleton.elim x default]
    simp only [pr, e, Fintype.expect_const, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ k ih =>
    have hc (a : α) (t : Fin k → α) : (fun i => g ((Fin.cons a t : Fin (k + 1) → α) i)) =
        Fin.cons (g a) fun i => g (t i) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [pr, pr, expect_tape_succ, expect_tape_succ]
    simp only [hc]
    calc 𝔼 a, 𝔼 t : Fin k → α, ind (p (Fin.cons (g a) fun i => g (t i)))
        ≤ 𝔼 a, (𝔼 t : Fin k → β, ind (p (Fin.cons (g a) t)) + k * ε) :=
          expect_le_expect fun a _ => ih fun t => p (Fin.cons (g a) t)
      _ = 𝔼 t : Fin k → β, 𝔼 a, ind (p (Fin.cons (g a) t)) + k * ε := by
          rw [expect_add_distrib, Fintype.expect_const, expect_comm]
      _ ≤ 𝔼 t : Fin k → β, (𝔼 b, ind (p (Fin.cons b t)) + ε) + k * ε := by
          gcongr with t
          exact h fun b => p (Fin.cons b t)
      _ = _ := by
          rw [expect_add_distrib, Fintype.expect_const, expect_comm]; push_cast; ring

variable {q : ℕ} {Ω T K : Type*}

/-- The tape of the second run: the cells of `h` before place `i`, those of `h'` from `i` on. -/
def splice (i : Fin q) (h h' : Fin q → T) : Fin q → T := fun j => if j < i then h j else h' j

@[simp] theorem splice_self (i : Fin q) (h h' : Fin q → T) : splice i h h' i = h' i := by
  simp [splice]

variable [Fintype Ω] [Fintype T] [Nonempty Ω] [Nonempty T]

theorem sq_expect_le_splice (i : Fin q) (f : (Fin q → T) → ℝ) :
    (𝔼 h, f h) ^ 2 ≤ 𝔼 h, 𝔼 h', f h * f (splice i h h') := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j : Fin q => j < i) fun _ => T).symm
  have hs : ∀ u v u' v', splice i (e (u, v)) (e (u', v')) = e (u, v') := by
    intro u v u' v'
    funext j
    by_cases hj : j < i <;> simp [splice, e, Equiv.piEquivPiSubtypeProd, hj]
  have he : ∀ g : (Fin q → T) → ℝ, 𝔼 h, g h = 𝔼 u, 𝔼 v, g (e (u, v)) := fun g => by
    rw [← expect_prod fun x => g (e x)]
    exact (Fintype.expect_equiv e _ _ fun _ => rfl).symm
  rw [he, he]
  refine (sq_expect_le _).trans (le_of_eq (expect_congr rfl fun u _ => ?_))
  rw [sq, expect_mul]
  refine expect_congr rfl fun v _ => ?_
  rw [he, mul_expect]
  simp only [hs, Fintype.expect_const]

/-- The event that both runs stop at the same place `i` with different challenges there. -/
def Forks (idx : Ω → (Fin q → T) → Option (Fin q)) (φ : T → K) (ω : Ω) (h h' : Fin q → T) : Prop :=
  ∃ i, idx ω h = some i ∧ idx ω (splice i h h') = some i ∧ φ (h i) ≠ φ (h' i)

/-- STATUS: General forking lemma. An algorithm with coins `ω` and a tape of `q` uniform answers names
a place of the tape with probability `acc`. If no challenge has probability above `δ`, then a second
run with fresh answers from that place on names the same place with another challenge with
probability at least `acc (acc / q - δ)`. -/
theorem forking (idx : Ω → (Fin q → T) → Option (Fin q)) (φ : T → K) {δ : ℝ}
    (hδ : ∀ k, pr (fun t => φ t = k) ≤ δ) :
    let acc := pr fun x : Ω × (Fin q → T) => idx x.1 x.2 ≠ none
    acc * (acc / q - δ) ≤
      pr fun x : Ω × (Fin q → T) × (Fin q → T) => Forks idx φ x.1 x.2.1 x.2.2 := by
  intro acc
  let I : Ω → (Fin q → T) → Fin q → ℝ := fun ω h i => ind (idx ω h = some i)
  have hI : ∀ ω h, ∑ i, I ω h i = ind (idx ω h ≠ none) := by
    intro ω h
    cases e : idx ω h with
    | none => simp [I, e, ind]
    | some j => simp [I, e, ind]
  have hacc : acc = 𝔼 ω, ∑ i, 𝔼 h, I ω h i := by
    simp only [acc, pr, expect_prod, ← hI, expect_sum_comm]
  -- the event, bounded from below case by case
  have h1 : ∀ ω h h', ∑ i, I ω h i * I ω (splice i h h') i -
      ∑ i, I ω h i * ind (φ (h' i) = φ (h i)) ≤ ind (Forks idx φ ω h h') := by
    intro ω h h'
    cases e : idx ω h with
    | none => simpa [I, e, ind_of_not] using ind_nonneg _
    | some j =>
      have : ∀ g : Fin q → ℝ, ∑ i, I ω h i * g i = g j := fun g => by simp [I, e, ind]
      rw [this, this]
      by_cases c : φ (h' j) = φ (h j)
      · rw [ind_of c]; linarith [ind_le_one (idx ω (splice j h h') = some j),
          ind_nonneg (Forks idx φ ω h h')]
      · rw [ind_of_not c, sub_zero]
        exact ind_mono fun e' => ⟨j, e, e', fun e => c e.symm⟩
  have h2 : acc * (acc / q) ≤ 𝔼 ω, 𝔼 h, 𝔼 h', ∑ i, I ω h i * I ω (splice i h h') i := by
    have h3 : acc ^ 2 ≤ q * 𝔼 ω, 𝔼 h, 𝔼 h', ∑ i, I ω h i * I ω (splice i h h') i := by
      rw [hacc, mul_expect]
      refine (sq_expect_le _).trans (expect_le_expect fun ω _ => ?_)
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      simp only [card_univ, Fintype.card_fin, expect_sum_comm]
      gcongr with i
      exact sq_expect_le_splice i fun h => I ω h i
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hq)]; linarith
  have h4 : 𝔼 ω, 𝔼 h, 𝔼 h' : Fin q → T, ∑ i, I ω h i * ind (φ (h' i) = φ (h i)) ≤ acc * δ := by
    rw [hacc, expect_mul]
    refine expect_le_expect fun ω _ => ?_
    simp only [expect_sum_comm, sum_mul, expect_mul]
    refine sum_le_sum fun i _ => expect_le_expect fun h _ => ?_
    rw [← mul_expect, expect_apply_coord i fun t => ind (φ t = φ (h i))]
    exact mul_le_mul_of_nonneg_left (hδ _) (ind_nonneg _)
  rw [mul_sub]
  refine (sub_le_sub h2 h4).trans ?_
  simp only [pr, expect_prod, ← expect_sub_distrib]
  exact expect_le_expect fun ω _ => expect_le_expect fun h _ => expect_le_expect fun h' _ =>
    h1 ω h h'

/-- The forking bound solved for `acc`. -/
theorem le_of_forking {acc frk δ : ℝ} {q : ℕ} (hq : 0 < q) (hδ : 0 ≤ δ)
    (h : acc * (acc / q - δ) ≤ frk) : acc ≤ q * δ + √(q * frk) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : acc * (acc - q * δ) ≤ q * frk := by
    have : acc * (acc - q * δ) = q * (acc * (acc / q - δ)) := by field_simp
    rw [this]; gcongr
  rw [← sub_le_iff_le_add']
  rcases le_total (acc - q * δ) 0 with h0 | h0
  · exact h0.trans (Real.sqrt_nonneg _)
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ h1)
    nlinarith [mul_nonneg h0 (mul_nonneg hq'.le hδ)]

/-- The bound is attained: one cell, two answers, an algorithm that always names
the cell. -/
example : pr (fun x : Unit × (Fin 1 → Bool) × (Fin 1 → Bool) =>
    Forks (fun _ _ => some 0) id x.1 x.2.1 x.2.2) = 1 * (1 / 1 - 1 / 2) := by
  simp only [Forks, Option.some.injEq, exists_eq_left', true_and, id]
  rw [pr_eq_card, show #{x : Unit × (Fin 1 → Bool) × (Fin 1 → Bool) | x.2.1 0 ≠ x.2.2 0} = 2 by
    decide]
  norm_num

end NistP
