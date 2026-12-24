import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Lemmas.Math.Quantum.Wp
/-! Uniform tables: replacing a row, planting second preimages, and the probability that a point is lone. -/
open ENNReal Sylvanite Sylvanite.Quantum Sylvanite.Hidden Classical
namespace Upgrade.Plant

noncomputable def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := ite_eq_right h
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> simp
theorem ind_add (p : Prop) : ind p + ind (¬ p) = 1 := by by_cases h : p <;> simp [ind, h]

/-- The mean over a finite type. -/
noncomputable abbrev avg {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) : ℝ≥0∞ := Ex (PMF.uniformOfFintype α) f

theorem avg_eq {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) : avg f = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a, f a := by
  simp [avg, Ex, tsum_fintype, Finset.mul_sum]

theorem apply_eq {α : Type} (p : PMF α) (a : α) : p a = Ex p fun x => ind (x = a) := by
  rw [Ex, tsum_eq_single a] <;> simp +contextual [ind]

theorem avg_pair {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α × β → α × β)
    (h : Function.Involutive e) (f : α → β → ℝ≥0∞) :
    (avg fun a => avg fun b => f (e (a, b)).1 (e (a, b)).2) = avg fun a => avg fun b => f a b := by
  simp only [avg_eq, ← Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact congrArg _ (congrArg _ (Equiv.sum_comp h.toPerm fun x => f x.1 x.2))

theorem avg_eq_le {α : Type} [Fintype α] [Nonempty α] (a : α) :
    (avg fun b => ind (a = b)) = (Fintype.card α : ℝ≥0∞)⁻¹ := by simp [avg_eq, ind]

theorem avg_apply {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty Y] (i : I) (f : Y → ℝ≥0∞) :
    (avg fun G : I → Y => f (G i)) = avg f := by
  rw [avg, ex_update i]; simp [ex_const]

section
variable {S X Y : Type}
/-- `H` with `F` under the seed `P`. -/
noncomputable def row (H : S × X → Y) (P : S) (F : X → Y) (x : S × X) : Y := if x.1 = P then F x.2 else H x
@[simp] theorem row_at (H : S × X → Y) (P : S) (F : X → Y) (x : X) : row H P F (P, x) = F x := ite_eq_left rfl

theorem avg_row [Fintype S] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (P : S) (f : (S × X → Y) → ℝ≥0∞) :
    (avg fun H => avg fun F => f (row H P F)) = avg f := by
  have := avg_pair (fun a : (S × X → Y) × (X → Y) => (row a.1 P a.2, fun x => a.1 (P, x))) (by
    rintro ⟨H, F⟩; refine Prod.ext (funext ?_) (by simp)
    rintro ⟨p, x⟩; by_cases h : p = P <;> simp [row, h]) fun H _ => f H
  simpa [ex_const] using this
end

variable {T M Y : Type} (D : Finset M) (j : T × M)

/-- `G` takes the value `y` at no other message under the tweak of `j`. -/
def Miss (y : Y) (G : T × M → Y) : Prop := ∀ m ∈ D, m ≠ j.2 → G (j.1, m) ≠ y
/-- The points at which `F` and `G` are exchanged. -/
def Swaps (F G : T × M → Y) (x : T × M) : Prop := x.1 = j.1 ∧ x.2 ∈ D ∧ x.2 ≠ j.2 ∧ (F x = F j ∨ G x = F j)
noncomputable def plant (F G : T × M → Y) (x : T × M) : Y := if Swaps D j F G x then G x else F x
noncomputable def rest (F G : T × M → Y) (x : T × M) : Y := if Swaps D j F G x then F x else G x

@[simp] theorem plant_self (F G : T × M → Y) : plant D j F G j = F j := ite_eq_right fun h => h.2.2.1 rfl
theorem plant_ne {F G : T × M → Y} {x : T × M} (h : plant D j F G x ≠ F x) :
    x.1 = j.1 ∧ x.2 ≠ j.2 ∧ (Miss D j (F j) F → G x = F j) := by
  have c : Swaps D j F G x := by_contra fun c => h (ite_eq_right c)
  exact ⟨c.1, c.2.2.1, fun m => c.2.2.2.resolve_left (by have := m _ c.2.1 c.2.2.1; rwa [← c.1] at this)⟩
theorem swaps_iff (F G : T × M → Y) (x) : Swaps D j (plant D j F G) (rest D j F G) x ↔ Swaps D j F G x := by
  by_cases c : Swaps D j F G x
  · refine iff_of_true ⟨c.1, c.2.1, c.2.2.1, ?_⟩ c
    rw [plant_self, plant, rest, ite_eq_left c, ite_eq_left c]; exact c.2.2.2.symm
  · refine iff_of_false (fun h => c ?_) c
    have := h.2.2.2
    rw [plant_self, plant, rest, ite_eq_right c, ite_eq_right c] at this
    exact ⟨h.1, h.2.1, h.2.2.1, this⟩
theorem miss_plant (F G : T × M → Y) : Miss D j (F j) (plant D j F G) ↔ Miss D j (F j) G :=
  forall₃_congr fun m a b => by
    unfold plant; split_ifs with c
    · rfl
    · exact iff_of_true (fun e => c ⟨rfl, a, b, .inl e⟩) fun e => c ⟨rfl, a, b, .inr e⟩
theorem miss_rest (F G : T × M → Y) : Miss D j (F j) (rest D j F G) ↔ Miss D j (F j) F :=
  forall₃_congr fun m a b => by
    unfold rest; split_ifs with c
    · rfl
    · exact iff_of_true (fun e => c ⟨rfl, a, b, .inr e⟩) fun e => c ⟨rfl, a, b, .inl e⟩

variable [Fintype T] [Fintype M] [Fintype Y] [Nonempty Y]

/-- Planting in a table where `j` is lone gives a table where it is not. -/
theorem avg_plant (b : (T × M → Y) → ℝ≥0∞) :
    (avg fun F => avg fun G => ind (Miss D j (F j) F) * ind (¬ Miss D j (F j) G) * b (plant D j F G))
      = avg fun F => avg fun G => ind (Miss D j (F j) G) * ind (¬ Miss D j (F j) F) * b F := by
  rw [← avg_pair (fun a : (T × M → Y) × (T × M → Y) => (plant D j a.1 a.2, rest D j a.1 a.2)) (by
    rintro ⟨F, G⟩
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · show (if _ then _ else _) = _
      simp only [swaps_iff]; unfold plant rest; split_ifs <;> rfl
    · show (if _ then _ else _) = _
      simp only [swaps_iff]; unfold plant rest; split_ifs <;> rfl)
    fun F G => ind (Miss D j (F j) G) * ind (¬ Miss D j (F j) F) * b F]
  simp only [plant_self, miss_plant, miss_rest]

theorem pow_le {N k : ℕ} (h : 32 ≤ N) (hk : N ≤ k + 1) : (1 - (N : ℝ)⁻¹) ^ k ≤ 3 / 8 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have n31 : (31 : ℝ) ≤ n := by exact_mod_cast (by omega : 31 ≤ n)
  have e : 1 - ((n + 1 : ℕ) : ℝ)⁻¹ = (1 + (n : ℝ)⁻¹)⁻¹ := by push_cast; field_simp; ring
  have p : (0 : ℝ) < 1 + (n : ℝ)⁻¹ := by positivity
  have l := Real.le_log_one_add_of_nonneg (x := (n : ℝ)⁻¹) (by positivity)
  have a : (62 : ℝ) / 63 ≤ k * Real.log (1 + (n : ℝ)⁻¹) := by
    have : (n : ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
    refine le_trans ?_ (mul_le_mul this l (by positivity) (by positivity))
    field_simp; linarith
  have b : (8 : ℝ) / 3 ≤ Real.exp (62 / 63) := by
    have := Real.add_one_le_exp (-(1 / 63) : ℝ)
    have e1 := Real.exp_one_gt_d9
    rw [show (62 / 63 : ℝ) = 1 + -(1 / 63) by norm_num, Real.exp_add]; nlinarith
  rw [e, inv_pow, inv_le_comm₀ (by positivity) (by norm_num), ← Real.exp_log p, ← Real.exp_nat_mul]
  exact le_trans (by norm_num) (b.trans (Real.exp_le_exp.2 a))

theorem avg_miss (hN : 32 ≤ Fintype.card Y) (hD : Fintype.card Y ≤ D.card) (y : Y) :
    8 * (avg fun G => ind (Miss D j y G)) ≤ 3 ∧ 5 ≤ 8 * avg fun G => ind (¬ Miss D j y G) := by
  have key : ∀ E : Finset M, (avg fun G : T × M → Y => ind (∀ m ∈ E, G (j.1, m) ≠ y))
      = ENNReal.ofReal ((1 - (Fintype.card Y : ℝ)⁻¹) ^ E.card) := fun E => by
    have N1 : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast le_trans (by norm_num) hN
    have p : 0 ≤ 1 - (Fintype.card Y : ℝ)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ N1)
    have one : (avg fun v : Y => ind (v ≠ y)) = ENNReal.ofReal (1 - (Fintype.card Y : ℝ)⁻¹) := by
      have := ex_add (PMF.uniformOfFintype Y) (fun v => ind (y = v)) fun v => ind (¬ y = v)
      simp only [ind_add, ex_const, avg_eq_le] at this
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), ofReal_one, ofReal_natCast]
      simp only [ne_comm (b := y)]
      exact ENNReal.eq_sub_of_add_eq (by simp) ((add_comm _ _).trans this.symm)
    induction E using Finset.induction with
    | empty => simp [ind, ex_const]
    | insert m E hm ih =>
      rw [Finset.card_insert_of_notMem hm, pow_succ, ENNReal.ofReal_mul (by positivity), ← ih, ← one, avg,
        ex_update (j.1, m), ← ex_mul_const]
      refine ex_congr _ fun G _ => ?_
      rw [← ex_const_mul]
      refine ex_congr _ fun v _ => ?_
      have : ∀ m' ∈ E, Function.update G (j.1, m) v (j.1, m') = G (j.1, m') := fun m' h =>
        Function.update_of_ne (by rintro ⟨⟩; exact hm h) ..
      simp +contextual only [Finset.forall_mem_insert, Function.update_self, this]
      by_cases a : v = y <;> by_cases b : ∀ m' ∈ E, G (j.1, m') ≠ y <;> simp [ind, a, b]
  have a : 8 * (avg fun G => ind (Miss D j y G)) ≤ 3 := by
    have e : (fun G : T × M → Y => ind (Miss D j y G)) = fun G => ind (∀ m ∈ D.erase j.2, G (j.1, m) ≠ y) := by
      funext G; congr 1; simp only [Miss, Finset.mem_erase, eq_iff_iff]; tauto
    rw [e, key]
    have := ENNReal.ofReal_le_ofReal (pow_le hN (k := (D.erase j.2).card) (by have := Finset.pred_card_le_card_erase (s := D) (a := j.2); omega))
    refine (mul_le_mul_right this _).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  refine ⟨a, ?_⟩
  have := ex_add (PMF.uniformOfFintype (T × M → Y)) (fun G => ind (Miss D j y G)) fun G => ind (¬ Miss D j y G)
  simp only [ind_add, ex_const] at this
  refine ENNReal.le_of_add_le_add_left (a := 3) (by simp) (le_trans ?_ (add_le_add_left a _))
  rw [← mul_add, ← this]; norm_num

/-- An inequality between a table and its planted form compares right claims with wrong ones. -/
theorem odds (hN : 32 ≤ Fintype.card Y) (hD : Fintype.card Y ≤ D.card) {A B C : ℝ≥0∞} (a : (T × M → Y) → ℝ≥0∞)
    (z : (T × M → Y) → (T × M → Y) → ℝ≥0∞)
    (h : ∀ F G, Miss D j (F j) F → A * a F ≤ B * a (plant D j F G) + C * z F G) :
    5 * A * (avg fun F => ind (Miss D j (F j) F) * a F) ≤
      3 * B * (avg fun F => ind (¬ Miss D j (F j) F) * a F) + 8 * C * avg fun F => avg (z F) := by
  calc _ = avg fun F => 5 * (A * (ind (Miss D j (F j) F) * a F)) := by simp only [ex_const_mul, mul_assoc]
    _ ≤ avg fun F => (8 * avg fun G => ind (¬ Miss D j (F j) G)) * (A * (ind (Miss D j (F j) F) * a F)) :=
      ex_mono _ fun F _ => mul_le_mul_left (avg_miss D j hN hD _).2 _
    _ = 8 * avg fun F => avg fun G => ind (¬ Miss D j (F j) G) * (A * (ind (Miss D j (F j) F) * a F)) := by
      simp only [ex_mul_const, mul_assoc, ex_const_mul]
    _ ≤ 8 * avg fun F => avg fun G =>
        B * (ind (Miss D j (F j) F) * ind (¬ Miss D j (F j) G) * a (plant D j F G)) + C * z F G := by
      refine mul_le_mul_right (ex_mono _ fun F _ => ex_mono _ fun G _ => ?_) _
      by_cases l : Miss D j (F j) F
      · by_cases m : Miss D j (F j) G
        · simp [ind, m]
        · simpa [ind, l, m] using h F G l
      · simp [ind, l]
    _ = B * (avg fun F => (8 * avg fun G => ind (Miss D j (F j) G)) * (ind (¬ Miss D j (F j) F) * a F))
        + 8 * C * avg fun F => avg (z F) := by
      simp only [ex_add, ex_const_mul, avg_plant]
      simp only [mul_assoc, ex_mul_const, ex_const_mul]; ring
    _ ≤ B * (avg fun F => 3 * (ind (¬ Miss D j (F j) F) * a F)) + 8 * C * avg fun F => avg (z F) := by
      gcongr; exact ex_mono _ fun F _ => mul_le_mul_left (avg_miss D j hN hD _).1 _
    _ = _ := by simp only [ex_const_mul]; ring

theorem weighted (A B C : ℕ) (h : A * (B + C) ≤ B * C) (p : 0 < B + C) (x y : ℂ) :
    A * ‖x‖ₑ ^ 2 ≤ B * ‖y‖ₑ ^ 2 + C * ‖x - y‖ₑ ^ 2 := by
  have t : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa using norm_add_le y (x - y)
  have h' : (A : ℝ) * (B + C) ≤ B * C := by exact_mod_cast h
  have p' : (0 : ℝ) < B + C := by exact_mod_cast p
  have : A * ‖x‖ ^ 2 ≤ B * ‖y‖ ^ 2 + C * ‖x - y‖ ^ 2 := le_of_mul_le_mul_left (by
    have := mul_le_mul h' (pow_le_pow_left₀ (norm_nonneg _) t 2) (by positivity) (by positivity)
    nlinarith [sq_nonneg (B * ‖y‖ - C * ‖x - y‖)]) p'
  simp only [enorm_eq_nnnorm]
  exact_mod_cast this

end Upgrade.Plant
