import RerandomisableKeys.RandomOracleGame
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Finite probability: averages, the marking lemma, identical-until-bad on a lazy table, the point bound. -/
namespace EitherOrderSigning
open DecisionTreeGames Classical Finset Function
section
variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
theorem avg_comm (f : Ω → Λ → ℝ) : avg (fun a => avg fun b => f a b) = avg fun b => avg fun a => f a b := by
  simp only [avg, ← sum_div]; rw [sum_comm, div_right_comm]
theorem avg_prod (f : Ω × Λ → ℝ) : avg f = avg fun a => avg fun b => f (a, b) := by
  simp only [avg, ← sum_div, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_div, mul_comm]
theorem avg_equiv (e : Ω ≃ Ω) (f : Ω → ℝ) : avg (fun a => f (e a)) = avg f := by simp only [avg, Equiv.sum_comp e f]
theorem avg_sub (f g : Ω → ℝ) : avg (fun a => f a - g a) = avg f - avg g := by simp only [avg, sum_sub_distrib, sub_div]
theorem mul_avg (c : ℝ) (f : Ω → ℝ) : c * avg f = avg fun a => c * f a := by simp only [mul_comm c, avg_mul]
theorem avg_nonneg {f : Ω → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f := div_nonneg (sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)
theorem avg_le [Nonempty Ω] {f : Ω → ℝ} {c} (h : ∀ a, f a ≤ c) : avg f ≤ c := (avg_mono h).trans_eq (avg_const c)
theorem avg_le_add [Nonempty Ω] {f g : Ω → ℝ} {c} (h : ∀ a, f a ≤ g a + c) : avg f ≤ avg g + c :=
  (avg_mono h).trans_eq (by rw [avg_add, avg_const])
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem avg_upd [DecidableEq Ω] [Nonempty Λ] (j : Ω) (g : (Ω → Λ) → ℝ) : avg g = avg fun μ => avg fun a => g (update μ j a) :=
  avg_resample (· j) (update · j) (by simp) (by simp) g
theorem avg_eq (a : Ω) : avg (fun b => ind (b = a)) = 1 / Fintype.card Ω := by simp [avg, ind]
theorem Pr_mem {P} (g : Ω → P) {p : ℝ} (h : ∀ x, Pr (fun y => g y = x) ≤ p) (D : List P) : Pr (fun y => g y ∈ D) ≤ D.length * p := by
  induction D with
  | nil => simp [Pr, avg, ind]
  | cons x D ih => simp only [List.mem_cons, List.length_cons]; push_cast; linarith [Pr_or (fun y => g y = x) fun y => g y ∈ D, h x]
end

/-- MARKING LEMMA: i is marked and no slot of U is -/
theorem mark {I : Type} [Fintype I] [DecidableEq I] (q : ℕ) (i : I) (U : List I) (h : i ∉ U) :
    1 / (q + 2) * (1 - 1 / (q + 2)) ^ U.length ≤ Pr fun μ : I → Fin (q + 2) => μ i = 0 ∧ ∀ j ∈ U, μ j ≠ 0 := by
  have p0 : (0 : ℝ) ≤ 1 / (q + 2) := by positivity
  have p1 : (1 : ℝ) / (q + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) q]
  have e : avg (fun a : Fin (q + 2) => ind (a = 0)) = 1 / (q + 2) := by rw [avg_eq]; simp
  induction U with
  | nil => rw [Pr, avg_upd i]; simp [e, avg_const]
  | cons j U ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.length_cons, pow_succ, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (ih h.2) (by linarith)).trans ?_
    by_cases m : j ∈ U
    · exact (mul_le_of_le_one_right (avg_nonneg fun _ => ind_nonneg _) (by linarith)).trans
        (Pr_mono fun μ a => ⟨a.1, List.forall_mem_cons.2 ⟨a.2 j m, a.2⟩⟩)
    · rw [Pr, Pr, ← avg_mul, avg_upd j (fun μ => ind (_ ∧ ∀ k ∈ j :: U, _))]
      refine avg_mono fun μ => ?_
      rw [← e, ← avg_const (Ω := Fin (q + 2)) 1, ← avg_sub, mul_avg]
      refine avg_mono fun a => ?_
      by_cases b : μ i = 0 ∧ ∀ j ∈ U, μ j ≠ 0
      · by_cases c : a = 0
        · rw [ind_pos c, sub_self, mul_zero]; exact ind_nonneg _
        · rw [ind_pos b, ind_neg c, ind_pos ⟨by rw [update_of_ne h.1]; exact b.1, List.forall_mem_cons.2 ⟨by simpa using c,
            fun k mk => by rw [update_of_ne (fun e : k = j => m (e ▸ mk))]; exact b.2 k mk⟩⟩]; norm_num
      · rw [ind_neg b, zero_mul]; exact ind_nonneg _
/-- p (1 - p)^(q + 1) >= p / e at p = 1 / (q + 2); 1/4 at q = 0 -/
theorem mark_const (q : ℕ) : 1 ≤ Real.exp 1 * (1 - 1 / (q + 2)) ^ (q + 1) := by
  have a : (1 + 1 / (q + 1) : ℝ) ^ (q + 1) ≤ Real.exp 1 := by
    have := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (q + 1))) (q + 1)
    rwa [← Real.exp_nat_mul, Nat.cast_succ, mul_one_div_cancel (by positivity), add_comm] at this
  have b : (1 + 1 / (q + 1) : ℝ) * (1 - 1 / (q + 2)) = 1 := by field_simp; ring
  have c : (0 : ℝ) ≤ 1 - 1 / (q + 2) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) q]
  calc (1 : ℝ) = (1 + 1 / (q + 1)) ^ (q + 1) * (1 - 1 / (q + 2)) ^ (q + 1) := by rw [← mul_pow, b, one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right a (pow_nonneg c _)

/-- the point event: over a uniform table F, two distinct points meet under some pair of readings -/
theorem point {D B J V : Type} [Fintype D] [DecidableEq D] [Fintype B] [Nonempty B] [Fintype J] (v : J → B → V) (p : ℝ)
    (h : ∀ j x, Pr (fun b => v j b = x) ≤ p) :
    Pr (fun F : D → B => ∃ y : D × D × J × J, y.1 ≠ y.2.1 ∧ v y.2.2.1 (F y.1) = v y.2.2.2 (F y.2.1)) ≤
      Fintype.card D ^ 2 * Fintype.card J ^ 2 * p := by
  refine (Pr_exists _).trans ((sum_le_card_nsmul _ _ p fun y _ => ?_).trans_eq (by simp only [card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring))
  rw [Pr, avg_upd y.1]
  refine avg_le fun F => (avg_mono fun b => ind_mono fun e => ?_).trans (h y.2.2.1 (v y.2.2.2 (F y.2.1)))
  simpa [update_of_ne e.1.symm] using e.2

section
variable {P T C Ω : Type} [DecidableEq P] [Fintype C] [Nonempty C] [Fintype Ω] {τ : P → Option T} {x : P} {mk : C → T}
theorem look_le {k k' : T → (P → Option T) → ℝ} {e} (h : ∀ v, τ x = some v → k v τ ≤ k' v τ + e)
    (h' : τ x = none → ∀ c, k (mk c) (update τ x (some (mk c))) ≤ k' (mk c) (update τ x (some (mk c))) + e) :
    look τ x mk k ≤ look τ x mk k' + e := by
  unfold look; cases q : τ x with
  | some v => exact h v q
  | none => exact avg_le_add (h' q)
theorem look_const (e : ℝ) : look τ x mk (fun _ _ => e) = e := by unfold look; split; rfl; exact avg_const e
theorem look_bd {k : T → (P → Option T) → ℝ} {a b} (h : ∀ v τ, a ≤ k v τ ∧ k v τ ≤ b) : a ≤ look τ x mk k ∧ look τ x mk k ≤ b := by
  unfold look; split
  · exact h _ _
  · exact ⟨(avg_const a).symm.trans_le (avg_mono fun _ => (h _ _).1), avg_le fun _ => (h _ _).2⟩
omit [Nonempty C] in
theorem look_avg (k : Ω → T → (P → Option T) → ℝ) : avg (fun a => look τ x mk (k a)) = look τ x mk fun v τ => avg fun a => k a v τ := by
  unfold look; split; rfl; exact avg_comm _
omit [Nonempty C] in
theorem mul_look (c : ℝ) (k) : c * look τ x mk k = look τ x mk fun v τ => c * k v τ := by unfold look; split; rfl; exact mul_avg _ _
end

variable {Sg : Sig} {α : Type} {φ : Sg.Pt → α → Sg.Ct → Prop}
theorem avg_bd {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : 0 ≤ avg f ∧ avg f ≤ 1 :=
  ⟨avg_nonneg fun a => (h a).1, avg_le fun a => (h a).2⟩
theorem val_bd (B : Prog Sg α) : ∀ τ, 0 ≤ B.val φ τ ∧ B.val φ τ ≤ 1 := by
  induction B with
  | ask x k ih => exact fun τ => look_bd ih
  | coin k ih => exact fun τ => avg_bd fun c => avg_bd fun y => ih y c τ
  | out x a => exact fun τ => look_bd fun _ _ => ⟨ind_nonneg _, ind_le _⟩
  | stop => exact fun τ => ⟨le_rfl, zero_le_one⟩
/-- expected number of reads at x -/
noncomputable def Prog.hit (x : Sg.Pt) : Prog Sg α → (Sg.Pt → Option Sg.Ct) → ℝ
  | ask y k, τ => ind (x = y) + look τ y id fun c τ => (k c).hit x τ
  | coin k, τ => avg fun c => avg fun y => (k y c).hit x τ
  | out y _, _ => ind (x = y)
  | stop, _ => 0
theorem hit_nonneg (x) (B : Prog Sg α) : ∀ τ, 0 ≤ B.hit x τ := by
  induction B with
  | ask y k ih => exact fun τ => add_nonneg (ind_nonneg _) (by unfold look; split; exact ih _ _; exact avg_nonneg fun _ => ih _ _)
  | coin k ih => exact fun τ => avg_nonneg fun c => avg_nonneg fun y => ih y c τ
  | out => exact fun _ => ind_nonneg _
  | stop => exact fun _ => le_rfl
/-- IDENTICAL UNTIL BAD: a changed entry matters only if it is read -/
theorem until_bad (x c) (B : Prog Sg α) : ∀ τ, B.val φ (update τ x c) ≤ B.val φ τ + B.hit x τ := by
  induction B with
  | ask y k ih =>
    intro τ
    by_cases e : x = y
    · have := hit_nonneg x (.ask y k) τ
      have h : 0 ≤ look τ y id fun c τ => (k c).hit x τ := by
        unfold look; split; exact hit_nonneg ..; exact avg_nonneg fun _ => hit_nonneg ..
      simp only [Prog.hit, ind_pos e]
      linarith [(val_bd (φ := φ) (.ask y k) (update τ x c)).2, (val_bd (φ := φ) (.ask y k) τ).1]
    · simp only [Prog.val, Prog.hit, ind_neg e, zero_add, look, update_of_ne (Ne.symm e)]
      split
      · exact ih _ _
      · rw [← avg_add]; exact avg_mono fun d => by rw [update_comm e]; exact ih _ _
  | coin k ih => intro τ; simp only [Prog.val, Prog.hit, ← avg_add]; exact avg_mono fun _ => avg_mono fun _ => ih _ _ _
  | out y a =>
    intro τ
    by_cases e : x = y
    · simp only [Prog.hit, ind_pos e]
      linarith [(val_bd (φ := φ) (.out y a) (update τ x c)).2, (val_bd (φ := φ) (.out y a) τ).1]
    · simp only [Prog.val, Prog.hit, ind_neg e, add_zero, look, update_of_ne (Ne.symm e)]; exact le_rfl
  | stop => intro τ; simp [Prog.val, Prog.hit]
/-- a hidden point of mass at most p is read at most M p times -/
theorem hit_avg {Ω : Type} [Fintype Ω] [Nonempty Ω] (g : Ω → Sg.Pt) {p : ℝ} (p0 : 0 ≤ p) (h : ∀ x, Pr (fun y => g y = x) ≤ p) (B : Prog Sg α) :
    ∀ M τ, B.Le M → avg (fun y => B.hit (g y) τ) ≤ M * p := by
  induction B with
  | ask y k ih =>
    rintro (_ | M) τ ⟨a, b⟩; cases a
    simp only [Prog.hit, avg_add, look_avg]
    have := (look_bd (τ := τ) (x := y) (mk := id) fun c τ => ⟨avg_nonneg fun y => hit_nonneg (g y) (k c) τ, ih c M τ (b c)⟩).2
    push_cast; linarith [show avg (fun a => ind (g a = y)) ≤ p from h y]
  | coin k ih =>
    intro M τ b
    simp only [Prog.hit]; rw [avg_comm]
    exact avg_le fun c => by rw [avg_comm]; exact avg_le fun y => ih y c M τ (b y c)
  | out y a =>
    rintro (_ | M) τ b; cases b
    push_cast; nlinarith [show avg (fun a => ind (g a = y)) ≤ p from h y, Nat.cast_nonneg (α := ℝ) M,
      show avg (fun b => Prog.hit (g b) (.out y a) τ) = avg (fun a => ind (g a = y)) from rfl]
  | stop => intro M τ _; exact avg_le fun _ => by show (0 : ℝ) ≤ _; positivity
theorem Prog.Le.mono (B : Prog Sg α) : ∀ {M M'}, M ≤ M' → B.Le M → B.Le M' := by
  induction B with
  | ask y k ih => exact fun l h => ⟨h.1.trans_le l, fun c => ih c (by omega) (h.2 c)⟩
  | coin k ih => exact fun l h y c => ih y c l (h y c)
  | out => exact fun l h => Nat.lt_of_lt_of_le h l
  | stop => exact fun _ h => h
end EitherOrderSigning
#print axioms EitherOrderSigning.mark
#print axioms EitherOrderSigning.mark_const
#print axioms EitherOrderSigning.point
#print axioms EitherOrderSigning.until_bad
#print axioms EitherOrderSigning.hit_avg
