import OneRound.Honest
import OneRound.Attack
import OneRound.Servers

/-! Either an attack needs no honest recovery, or any two passwords can be told apart from one honest recovery. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

namespace Split

variable {X : Type} {Y : X → Type} {D K Pub C C₁ C₂ T : Type} (P : Split Y D K Pub C C₁ C₂)
variable {blind : Prop} {n q e : ℕ} {a b c : D} {γ δ κ π : ℝ}

/-- The result of `A` on the public string and on the messages of an honest client to the first part. -/
def observe (A : Pub → P.M₁ → Alg Y T) (pw : D) : Oracle Y × C × C → T
  | (O, cu, cv) =>
    let pub := P.pub ((P.setup pw cu).run O)
    (A pub (P.msg₁ ((P.first pw pub cv).run O))).run O

/-- `A` makes at most `n` queries, and ignores the messages if `blind`. -/
def Observer (blind : Prop) (n : ℕ) (A : Pub → P.M₁ → Alg Y T) : Prop :=
  (∀ pub m, (A pub m).Queries n) ∧ (blind → ∀ pub m m', A pub m = A pub m')

variable {P}

theorem Observer.map {T' : Type} {A : Pub → P.M₁ → Alg Y T} (hA : P.Observer blind n A) (f : T → T') :
    P.Observer blind n fun pub m => (A pub m).bind fun t => .ret (f t) :=
  ⟨fun _ _ => (hA.1 _ _).map f, fun h pub m m' => by simp only [hA.2 h pub m m']⟩

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype C]

variable (P) in
/-- A test accepts on the password `a` more often than on `b`, by `δ`. -/
def Tells (blind : Prop) (n : ℕ) (a b : D) (δ : ℝ) : Prop :=
  ∃ t, P.Observer blind n t ∧ δ ≤ Pr (fun w => P.observe t a w = true) - Pr fun w => P.observe t b w = true

theorem tells_of_gap {A : Pub → P.M₁ → Alg Y T} (hA : P.Observer blind n A) {g : T → ℝ} (h0 : ∀ t, 0 ≤ g t)
    (h1 : ∀ t, g t ≤ 1) (gap : δ ≤ (𝔼 w, g (P.observe A a w)) - 𝔼 w, g (P.observe A b w)) : P.Tells blind n a b δ := by
  obtain ⟨test, h⟩ := exists_test (P.observe A a) (P.observe A b) g h0 h1
  refine ⟨_, hA.map test, gap.trans (h.trans_eq ?_)⟩
  simp only [observe, Alg.run_bind, Alg.run]

section
variable [Fintype D]

variable (P) in
/-- A uniform password is guessed with probability `p`. -/
def Guessable (blind : Prop) (n : ℕ) (p : ℝ) : Prop :=
  ∃ A, P.Observer blind n A ∧ p ≤ Pr fun w : D × _ => P.observe A w.1 w.2 = w.1

theorem guessable_of_sum {A : Pub → P.M₁ → Alg Y D} (hA : P.Observer blind n A) (s : Finset D) {x : ℝ}
    (h : x ≤ ∑ pw ∈ s, Pr fun w => P.observe A pw w = pw) : P.Guessable blind n (x / Fintype.card D) := by
  refine ⟨A, hA, le_trans ?_ (Pr_mono fun w => And.right (a := w.1 ∈ s))⟩
  rw [Pr_and_mem]
  gcongr

variable [∀ x, Nonempty (Y x)] [Nonempty C]

theorem Tells.guessable (h : P.Tells blind n a b δ) (hab : a ≠ b) :
    P.Guessable blind n ((1 + δ) / Fintype.card D) := by
  obtain ⟨t, ht, gap⟩ := h
  refine guessable_of_sum (ht.map fun x => if x then a else b) {a, b} ?_
  have run pw w : P.observe (fun pub m => (t pub m).bind fun x => .ret (if x then a else b)) pw w =
      if P.observe t pw w then a else b := Alg.run_bind ..
  have := Pr_not fun w => P.observe t b w = true
  simp only [sum_pair hab, run, ite_eq_left_iff, ite_eq_right_iff, hab, hab.symm, imp_false, not_not]
  linarith

/-- Three tests choose among three passwords, and each test errs on two of them with total probability `κ`. -/
theorem guessable_of_three (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h₁ : P.Tells False n a b (1 - κ))
    (h₂ : P.Tells False n a c (1 - κ)) (h₃ : P.Tells False n b c (1 - κ)) :
    P.Guessable False (n + (n + n)) ((3 - 3 * κ) / Fintype.card D) := by
  obtain ⟨t₁, ht₁, gap₁⟩ := h₁
  obtain ⟨t₂, ht₂, gap₂⟩ := h₂
  obtain ⟨t₃, ht₃, gap₃⟩ := h₃
  let A pub m := (t₁ pub m).bind fun x => (t₂ pub m).bind fun y => (t₃ pub m).bind fun z =>
    Alg.ret (if x ∧ y then a else if z then b else c)
  have run pw w : P.observe A pw w =
      if P.observe t₁ pw w ∧ P.observe t₂ pw w then a else if P.observe t₃ pw w then b else c := by
    simp only [observe, A, Alg.run_bind]
    rfl
  have wrong (pw) (p p' : Oracle Y × C × C → Prop) (h : ∀ w, ¬ p w → ¬ p' w → P.observe A pw w = pw) :
      1 - Pr p - Pr p' ≤ Pr fun w => P.observe A pw w = pw := by
    have := Pr_mono (p := fun w => ¬ P.observe A pw w = pw) (p' := fun w => p w ∨ p' w) fun w => by grind
    linarith [Pr_not fun w => P.observe A pw w = pw, Pr_or p p']
  refine guessable_of_sum (A := A)
    ⟨fun _ _ => (ht₁.1 _ _).bind fun _ => (ht₂.1 _ _).bind fun _ => (ht₃.1 _ _).map _, False.elim⟩ {a, b, c} ?_
  have ha := wrong a (fun w => ¬ P.observe t₁ a w = true) (fun w => ¬ P.observe t₂ a w = true) (by simp +contextual [run])
  have hb := wrong b (fun w => P.observe t₁ b w = true) (fun w => ¬ P.observe t₃ b w = true) (by simp +contextual [run])
  have hc := wrong c (fun w => P.observe t₂ c w = true) (fun w => P.observe t₃ c w = true) (by simp +contextual [run])
  rw [Pr_not] at hb
  rw [Pr_not, Pr_not] at ha
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc]
  linarith

end

/-- The coins of the first move can be drawn apart from the rest. -/
theorem expect_redraw_coins [Nonempty C] (f : Oracle Y × C × C → ℝ) :
    𝔼 w, f w = 𝔼 c, 𝔼 w : Oracle Y × C × C, f (w.1, w.2.1, c) := by
  simp only [expect_prod, Fintype.expect_const]
  exact (expect_congr rfl fun _ _ => expect_comm ..).trans (expect_comm ..)

variable [Fintype C₁] [Fintype C₂]

/-- The learner runs on the messages of the honest client. -/
theorem tells_of_honest (gap : δ ≤ (𝔼 w, P.g q e a b (P.W q e a b a a w)) - 𝔼 w, P.g q e a b (P.W q e a b b b w)) :
    P.Tells False (μ q e + ν q e) a b δ :=
  tells_of_gap ⟨P.learner_queries q e a b, False.elim⟩ (P.g_nonneg q e a b) (P.g_le_one q e a b) gap

/-- The learner runs on its own first move on `b`. -/
theorem tells_of_own [Nonempty C] (hq : P.Queries q)
    (gap : δ ≤ (𝔼 w, P.g q e a b (P.W q e a b b b w)) - 𝔼 w, P.g q e a b (P.W q e a b a b w)) :
    P.Tells True (q + (μ q e + ν q e)) b a δ := by
  rw [expect_redraw_coins, expect_redraw_coins fun w => P.g q e a b (P.W q e a b a b w), ← expect_sub_distrib] at gap
  obtain ⟨c, hc⟩ := (exists_ge_expect _).imp fun _ => gap.trans
  refine tells_of_gap (A := fun pub _ => (P.first b pub c).bind fun v => P.learner q e a b pub (P.msg₁ v))
    ⟨fun _ _ => (hq.first ..).bind fun _ => P.learner_queries .., fun _ _ _ _ => rfl⟩
    (P.g_nonneg q e a b) (P.g_le_one q e a b) ?_
  simp only [observe, Alg.run_bind]
  exact hc

variable [Fintype D]

variable (P) in
/-- After one first move on a password `b`, testing `b` and one other password finds the key with probability `p`. -/
def Testable (n : ℕ) (p : ℝ) : Prop :=
  ∃ a b, a ≠ b ∧ ∃ cand : D → _, (∀ x pub st c₀ r F c₂, (cand x pub st c₀ r F c₂).Queries n) ∧
    p ≤ (Pr (P.Finds (cand a) a b) + Pr (P.Finds (cand b) b b)) / Fintype.card D

variable [∀ x, Nonempty (Y x)] [Nonempty C] [Nonempty C₁] [Nonempty C₂]
variable (hq : P.Queries q) (q1 : 1 ≤ q) (e1 : 1 ≤ e) (hπ : ∀ pw, π ≤ Pr (P.Recovers pw))
include hq q1 e1 hπ

/-- If testing two passwords fails, then `g` tells a first move on the right password from one on another. -/
theorem gap_of_not_testable (hab : a ≠ b)
    (h : ¬ P.Testable (μ q e + ν q e + 2 * q) ((1 + γ) / Fintype.card D - (1 - π))) :
    1 - 16 / e - γ < (𝔼 w, P.g q e a b (P.W q e a b a a w)) - 𝔼 w, P.g q e a b (P.W q e a b a b w) := by
  choose cand hcand finds using fun a => attack hq q1 e1 a b
  have two : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩
  have fails := lt_of_not_ge fun hp => h ⟨a, b, hab, cand, hcand, hp⟩
  rw [lt_sub_iff_add_lt, div_add' _ _ _ (by positivity), div_lt_div_iff_of_pos_right (by positivity)] at fails
  have loss := mul_le_mul_of_nonneg_left two (sub_nonneg.2 ((hπ a).trans (Pr_le_one _)))
  have : (16 : ℝ) / e = 2 * (5 / e + 3 / e) := by ring
  linarith [finds a, finds b, honest hq q1 e1 a b, honest hq q1 e1 b b, hπ a, hπ b]

theorem dichotomy :
    (P.Guessable True (q + (μ q e + ν q e)) ((1 + γ) / Fintype.card D) ∨
      P.Testable (μ q e + ν q e + 2 * q) ((1 + γ) / Fintype.card D - (1 - π))) ∨
    ∀ a b, a ≠ b → P.Tells False (μ q e + ν q e) a b (1 - (16 / e + 2 * γ)) := by
  refine or_iff_not_imp_left.2 fun h a b hab => tells_of_honest ?_
  have := lt_of_not_ge fun gap => h (.inl ((tells_of_own hq gap).guessable hab.symm))
  linarith [gap_of_not_testable hq q1 e1 hπ hab fun h' => h (.inr h')]

end Split
end OneRound
