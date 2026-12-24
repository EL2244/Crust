import MoulinHelped.Proof.Findings.Law
open Common Moulin Moulin.Base MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof
open scoped ENNReal
open Moulin.Engine (nth)

theorem unif_each (n : ℕ) : unif (Fin n → Fp) = each n fun _ => unif Fp := PMF.ext fun v => by
  rw [Engine.Base.each_apply, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    ZMod.card, Nat.cast_pow, ENNReal.inv_pow]

theorem mean_fix (n : ℕ) (I : Finset (Fin n)) (v : Fin n → Fp) :
    mean (unif (Fin n → Fp)) (fun x => if ∀ i ∈ I, x i = v i then 1 else 0) = (Moulin.P : ℝ≥0∞)⁻¹ ^ #I := by
  have ind (x : Fin n → Fp) : (if ∀ i ∈ I, x i = v i then (1 : ℝ≥0∞) else 0) =
      ∏ i, if ¬ (i ∈ I ∧ x i ≠ v i) then (1 : ℝ≥0∞) else 0 := by
    by_cases h : ∀ i ∈ I, x i = v i
    · rw [if_pos h]
      exact (Finset.prod_eq_one fun i _ => if_pos fun h' => h'.2 (h i h'.1)).symm
    · rw [if_neg h]
      obtain ⟨i, hi, hx⟩ := not_forall₂.1 h
      exact (Finset.prod_eq_zero (mem_univ i) (if_neg fun h' => h' ⟨hi, hx⟩)).symm
  simp only [ind]
  rw [unif_each]
  have e := Engine.Base.mean_each_prod (fun _ : Fin n => unif Fp)
    (fun i y => if ¬ (i ∈ I ∧ y ≠ v i) then (1 : ℝ≥0∞) else 0)
  refine e.trans ?_
  have one (i : Fin n) : mean (unif Fp) (fun y => if ¬ (i ∈ I ∧ y ≠ v i) then (1 : ℝ≥0∞) else 0) =
      if i ∈ I then (Moulin.P : ℝ≥0∞)⁻¹ else 1 := by
    unfold mean
    by_cases hi : i ∈ I
    · rw [if_pos hi, tsum_eq_single (v i) fun y hy => by simp [hi, hy]]
      simp [hi, PMF.uniformOfFintype_apply, ZMod.card]
    · simp only [hi, false_and, not_false_eq_true, if_true, mul_one, if_false]
      exact PMF.tsum_coe _
  simp only [one]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem batch_places {G : Setup} (t : Task G) (ht : t.Ok) (h0 : 0 < t.attempts) :
    t.plan.signs + t.plan.masks + 24 ≤ 2 ^ 22 := by
  cases t with
  | keygen ρ => exact absurd h0 (lt_irrefl 0)
  | reshare S key ρ => exact absurd h0 (lt_irrefl 0)
  | batch S key K =>
    obtain ⟨K, k, w⟩ := K
    obtain ⟨_, _, _, _, hK, _⟩ := ht
    show 62716 * K + 3981 * K + 24 ≤ 2 ^ 22
    omega

def at22 (n : ℕ) : Fin (2 ^ 22) := ⟨n % 2 ^ 22, Nat.mod_lt _ (by norm_num)⟩
theorem at22_val {n : ℕ} (h : n < 2 ^ 22) : (at22 n).val = n := by
  exact Nat.mod_eq_of_lt h
theorem nth_at {x : Fin (2 ^ 22) → Fp} {n : ℕ} (h : n < 2 ^ 22) : nth x n = x (at22 n) := by
  simp only [nth, dif_pos h]; exact congrArg x (Fin.ext (at22_val h).symm)

def coinPlaces (p : ℕ) : Finset (Fin (2 ^ 22)) := univ.image fun c : Fin 8 => at22 (p + c)
theorem coinPlaces_card {p : ℕ} (h : p + 8 ≤ 2 ^ 22) : #(coinPlaces p) = 8 := by
  rw [coinPlaces, card_image_of_injective _ fun c c' e => ?_, card_univ, Fintype.card_fin]
  have := congrArg Fin.val e
  rw [at22_val (by omega), at22_val (by omega)] at this
  exact Fin.ext (by omega)
def coinValues (d : Dealt) (p : ℕ) (e : Kp) (i : Fin (2 ^ 22)) : Fp :=
  MoulinMajority.Check.coords e ⟨(i.val - p) % 8, Nat.mod_lt _ (by norm_num)⟩ - d false i.val

theorem uniform : Uniform := by
  intro G t d ht h0
  have hp := batch_places t ht h0
  set p := t.plan.signs + t.plan.masks + 16 with hpdef
  let f (n : ℕ) (x : Fin (2 ^ 22) → Fp) : ℝ≥0∞ :=
    if ∀ i ∈ ({at22 n} : Finset (Fin (2 ^ 22))), x i = (fun _ => -d false n) i then 1 else 0
  let g (e : ℕ) (x : Fin (2 ^ 22) → Fp) : ℝ≥0∞ := if ∀ i ∈ coinPlaces p, x i = coinValues d p (e : Kp) i then 1 else 0
  have point (x : Fin (2 ^ 22) → Fp) :
      (if Bad t (fun b n => if b = false then d b n + nth x n else d b n) then (1 : ℝ≥0∞) else 0) ≤
      (∑ n ∈ range t.plan.signs, f n x) + ∑ e ∈ Icc 1 t.plan.k2, g e x := by
    split_ifs with hb
    · unfold Bad at hb
      rcases hb with ⟨n, hn, h⟩ | ⟨e, he, h⟩
      · have one : f n x = 1 := if_pos fun i hi => by
          rw [Finset.mem_singleton] at hi; subst hi
          dsimp only at h
          rw [if_pos rfl, nth_at (by omega)] at h
          exact eq_neg_of_add_eq_zero_right h
        calc (1 : ℝ≥0∞) = f n x := one.symm
          _ ≤ ∑ n ∈ range t.plan.signs, f n x := Finset.single_le_sum (f := fun n => f n x) (fun _ _ => zero_le) (mem_range.2 hn)
          _ ≤ _ := le_self_add
      · have one : g e x = 1 := if_pos fun i hi => by
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hi
          have hc := congrArg (fun z => MoulinMajority.Check.coords z c) h
          simp at hc
          rw [← hpdef, nth_at (by omega)] at hc
          have hv : (at22 (p + c)).val = p + c := at22_val (by omega)
          have hc4 : (⟨(p + c.val - p) % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = c := Fin.ext (by simp only; omega)
          simp only [coinValues, hv, hc4]
          linear_combination hc
        calc (1 : ℝ≥0∞) = g e x := one.symm
          _ ≤ ∑ e ∈ Icc 1 t.plan.k2, g e x := Finset.single_le_sum (f := fun e => g e x) (fun _ _ => zero_le) he
          _ ≤ _ := le_add_self
    · exact zero_le
  calc _ ≤ mean (unif (Fin (2 ^ 22) → Fp)) (fun x => (∑ n ∈ range t.plan.signs, f n x) + ∑ e ∈ Icc 1 t.plan.k2, g e x) :=
        mean_mono' _ point
    _ = (∑ n ∈ range t.plan.signs, mean (unif (Fin (2 ^ 22) → Fp)) (f n)) +
          ∑ e ∈ Icc 1 t.plan.k2, mean (unif (Fin (2 ^ 22) → Fp)) (g e) := by
        unfold mean
        simp only [mul_add, Finset.mul_sum]
        rw [ENNReal.tsum_add, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
          Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ = (∑ _n ∈ range t.plan.signs, (Moulin.P : ℝ≥0∞)⁻¹ ^ 1) + ∑ _e ∈ Icc 1 t.plan.k2, (Moulin.P : ℝ≥0∞)⁻¹ ^ 8 := by
        refine congrArg₂ _ (Finset.sum_congr rfl fun n _ => ?_) (Finset.sum_congr rfl fun e _ => ?_)
        · rw [mean_fix, Finset.card_singleton]
        · rw [mean_fix, coinPlaces_card (by omega)]
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          nsmul_eq_mul, pow_one, div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.inv_pow]
