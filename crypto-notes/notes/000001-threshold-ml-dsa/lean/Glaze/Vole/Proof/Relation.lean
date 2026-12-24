import Glaze.Vole.Statement.Relation
import Glaze.Samples.Proof.Polynomial
/-! # The laws lift to the integers -/
noncomputable section
namespace Glaze.Vole.Relation
open Finset MvPolynomial
open Glaze.Samples (P)

theorem map_law {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Public) (w : Place → R) (l : Law) : φ (law x w l) = law x (φ ∘ w) l := by
  have hl {n} (p : Fin n → Late) : φ (late w p) = late (φ ∘ w) p := by simp [late, map_ofNat]
  have ha (t) : φ (a w t) = a (φ ∘ w) t := by simp [a, map_ofNat]
  have hκ (n) : φ (kappa w n) = kappa (φ ∘ w) n := by simp only [kappa]; split_ifs <;> simp [map_ofNat]
  have hk (i) : φ (key x w i) = key x (φ ∘ w) i := by
    refine Fin.lastCases ?_ (fun m => ?_) i <;> simp only [key, Fin.snoc_last, Fin.snoc_castSucc, hl, map_sum, map_mul, map_intCast, apply_ite φ, map_neg, hκ]
  have hr (T) : φ (read w T) = read (φ ∘ w) T := by simp [read, apply_ite φ]
  have hϱ : φ (radius x w) = radius x (φ ∘ w) := by simp [radius, hr, hl]
  cases l with
  | range p => simp only [law]; cases radix p <;> simp
  | _ => simp [law, hl, ha, hk, hr, hϱ, inner, slack, apply_ite φ, map_ofNat]
theorem eval_form (x : Public) (w : Place → ZMod P) (l : Law) : eval w (form x l) = law x w l :=
  (map_law (eval w) x X l).trans (congrArg (law x · l) (funext fun _ => eval_X _))

/-- Each digit lies in its range. -/
def Digits (z : Place → ℤ) : Prop := ∀ p r, radix p = some r → r.1 ≤ z p ∧ z p < r.1 + r.2
theorem lift {x : Public} {w : Place → ZMod P} (h : ∀ p, law x w (.range p) = 0) : ∃ z : Place → ℤ, (∀ p, (z p : ZMod P) = w p) ∧ Digits z := by
  have one (p) : ∃ n : ℤ, (n : ZMod P) = w p ∧ ∀ r, radix p = some r → r.1 ≤ n ∧ n < r.1 + r.2 := by
    have := h p
    rcases e : radix p with _ | r
    · exact ⟨(w p).valMinAbs, ZMod.coe_valMinAbs _, nofun⟩
    · simp only [law, e, Option.elim_some, prod_eq_zero_iff, mem_range, sub_eq_zero] at this
      obtain ⟨i, hi, e'⟩ := this
      exact ⟨_, e'.symm, by rintro _ ⟨⟩; omega⟩
  choose z h1 h2 using one
  exact ⟨z, h1, h2⟩
theorem zero_of {n : ℤ} (h : (n : ZMod P) = 0) (s : |n| < 16476570255361) : n = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n P).1 h) s

variable {x : Public} {z : Place → ℤ} (d : Digits z)
include d
theorem a_le (t) : |a z t| ≤ 3429 := by
  have h (i) := d (.inl (.a t i)) _ rfl
  have := h 0; have := h 1; have := h 2
  simp only [a, Fin.sum_univ_three, abs_le] at *; norm_num at *; omega
theorem head_le : 0 ≤ kappa z 0 ∧ kappa z 0 ≤ 13717 := by
  have h (i) := d (.inr (.inl (.head i))) _ rfl
  have := h 0; have := h 1; have := h 2; have := h 3
  simp [kappa, Fin.sum_univ_four] at *; omega
theorem tail_le (n : ℕ) (hn : n ≠ 0) : |kappa z n| ≤ 544 := by
  have one (t) : |∑ i : Fin 3, 11 ^ i.val * z (.inr (.inl (.tail t i)))| ≤ 544 := by
    have h (i) := d (.inr (.inl (.tail t i))) _ rfl
    have := h 0; have := h 1; have := h 2
    simp [Fin.sum_univ_three, abs_le] at *; omega
  simp only [kappa, if_neg hn]
  split_ifs
  exacts [one _, by norm_num, (abs_neg _).trans_le (one _)]
theorem four {p : Fin 4 → Late} (hp : ∀ i, radix (.inr (.inr (p i))) = some (0, 19)) : 0 ≤ late z p ∧ late z p ≤ 130320 := by
  have h (i) := d _ _ (hp i)
  have := h 0; have := h 1; have := h 2; have := h 3
  simp [late, Fin.sum_univ_four] at *; omega
theorem three {p : Fin 3 → Late} (hp : ∀ i, radix (.inr (.inr (p i))) = some (0, 19)) : 0 ≤ late z p ∧ late z p ≤ 6858 := by
  have h (i) := d _ _ (hp i)
  have := h 0; have := h 1; have := h 2
  simp [late, Fin.sum_univ_three] at *; omega
theorem five {p : Fin 5 → Late} (hp : ∀ i, radix (.inr (.inr (p i))) = some (-9, 19)) : |late z p| ≤ 1238049 := by
  have h (i) := d _ _ (hp i)
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
  simp [late, Fin.sum_univ_five, abs_le] at *; omega
theorem slack_le : |slack z| ≤ 2141450959 := by
  have h (i) := d (.inr (.inr (.slack i))) _ rfl
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7
  simp [slack, Fin.sum_univ_eight, abs_le] at *; omega
theorem key_le (r : x.Ranged) (m : Fin 256) : |key x z m.castSucc| ≤ 13717 + 60 * 544 := by
  simp only [key, Fin.snoc_castSucc, Int.cast_id]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun t => (if t = m then 13717 else 0) + |x.c t| * 544) fun t _ => ?_).trans ?_)
  · have c := r.c.1 t; have c0 := abs_nonneg (x.c t)
    rw [abs_mul]
    by_cases e : t = m
    · subst e
      have := head_le d
      rw [if_pos le_rfl, Nat.sub_self, if_pos rfl, abs_of_nonneg this.1]; nlinarith
    · rw [if_neg e, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ c0
      have : t.val ≠ m.val := Fin.val_ne_of_ne e
      split_ifs with h
      · exact tail_le d _ (by have : t.val ≤ m.val := h; omega)
      · exact (abs_neg _).trans_le (tail_le d _ (by omega))
  · rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), ← sum_mul]; linarith [r.c.2]
theorem indices : ∃ j : Fin 2 → Fin 32, (∀ s (i : Fin 5), z (.inl (.index s i)) = ((j s).val.testBit i).toNat) ∧ ∀ T, read z T = T (j 0) (j 1) := by
  have one (s : Fin 2) : ∃ j : Fin 32, ∀ i : Fin 5, z (.inl (.index s i)) = (j.val.testBit i).toNat := by
    obtain ⟨j, hj⟩ := (show ∀ b : Fin 5 → Bool, ∃ j : Fin 32, ∀ i : Fin 5, j.val.testBit i = b i by decide +kernel) fun i => decide (z (.inl (.index s i)) = 1)
    refine ⟨j, fun i => ?_⟩
    have := d (.inl (.index s i)) _ rfl
    rw [hj]; by_cases e : z (.inl (.index s i)) = 1 <;> simp [e] at this ⊢; omega
  choose j hj using one
  refine ⟨j, hj, fun T => ?_⟩
  have is : ∀ k k' : Fin 32, (∏ i : Fin 5, if k'.val.testBit i then ((k.val.testBit i).toNat : ℤ) else 1 - (k.val.testBit i).toNat) = if k' = k then 1 else 0 := by decide +kernel
  simp [read, hj, is]
omit d

theorem noWrap : NoWrap := by
  intro x w r h
  simp only [eval_form] at h
  obtain ⟨z, hz, d⟩ := lift fun p => h (.range p)
  have m (l) : ((law x z l : ℤ) : ZMod P) = 0 := (map_law (Int.castRingHom (ZMod P)) x z l).trans ((congrArg (law x · l) (funext hz)).trans (h l))
  obtain ⟨j, hj, hT⟩ := indices d
  obtain ⟨b0, b1⟩ := r.b
  obtain ⟨m0, m1⟩ := r.m₀
  obtain ⟨l0, l1, h0, h1⟩ := r.ends (j 0) (j 1)
  have N := four d (p := .norm) fun _ => rfl
  have Lo := three d (p := .low) fun _ => rfl
  have Hi := three d (p := .high) fun _ => rfl
  have Pad := four d (p := .pad) fun _ => rfl
  have Re := four d (p := .rest) fun _ => rfl
  have Ro := four d (p := .room) fun _ => rfl
  have n0 := abs_le.1 (five d (p := .n₀) fun _ => rfl)
  have n1 := five d (p := .n₁) fun _ => rfl
  have A0 : 0 ≤ ∑ t, a z t ^ 2 := by positivity
  have A1 : ∑ t, a z t ^ 2 ≤ 257 * 3429 ^ 2 := (sum_le_card_nsmul _ _ _ fun t _ => sq_le_sq' (abs_le.1 (a_le d t)).1 (abs_le.1 (a_le d t)).2).trans_eq (by simp)
  have K0 : 0 ≤ ∑ m : Fin 256, key x z m.castSucc ^ 2 := by positivity
  have K1 : ∑ m : Fin 256, key x z m.castSucc ^ 2 ≤ 256 * (13717 + 60 * 544) ^ 2 :=
    (sum_le_card_nsmul _ _ _ fun t _ => sq_le_sq' (abs_le.1 (key_le d r t)).1 (abs_le.1 (key_le d r t)).2).trans_eq (by simp)
  have split : ∑ i, key x z i ^ 2 = ∑ m : Fin 256, key x z m.castSucc ^ 2 + late z .pad ^ 2 := by rw [Fin.sum_univ_castSucc]; simp only [key, Fin.snoc_last]
  have e1 := zero_of (m .norm) (by simp only [law, abs_lt]; constructor <;> linarith)
  have e2 := zero_of (m .high) (by simp only [law, radius, hT, abs_lt]; constructor <;> linarith)
  have e3 := zero_of (m .rest) (by simp only [law, split, Int.cast_id, abs_lt]; constructor <;> nlinarith)
  have e4 := zero_of (m .room) (by simp only [law, abs_lt]; constructor <;> linarith)
  simp only [law, hT, Int.cast_id] at e1 e2 e3 e4
  have norm : ∑ t, a z t ^ 2 ≤ 4101 ^ 2 := by linarith
  have len : ∑ i, key x z i ^ 2 ≤ x.b ^ 2 := by linarith
  have ϱ : radius x z = x.lo (j 0) (j 1) + late z .low := by rw [radius, hT]
  have I : |inner x z| ≤ 56000 * (16647 * 4101) := by
    refine abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_) (by norm_num)
    have o := r.O (a z)
    rw [mul_pow]
    exact mul_le_mul (len.trans (by nlinarith)) (by simp only [Int.cast_id]; nlinarith) (by positivity) (by norm_num)
  have e5 := zero_of (m .cut) (by have := abs_le.1 I; have := abs_le.1 n1; simp only [law, abs_lt]; constructor <;> linarith)
  simp only [law] at e5
  have ϱ0 : 0 ≤ radius x z := by linarith
  have ϱ1 : radius x z ≤ 24200 := by linarith
  have mr : |x.m₀ * radius x z| ≤ 62 * 24200 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  refine ⟨z, hz, ⟨a_le d, head_le d, tail_le d⟩, norm, ⟨j 0, j 1, fun i => ⟨hj 0 i, hj 1 i⟩, by linarith, by linarith⟩, ⟨len, ?_⟩, ⟨by linarith, ?_⟩,
    ⟨slack z - x.half - x.m₀ * radius x z * late z .n₁, ?_, ?_⟩, fun k => ?_⟩
  · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le Pad.1
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le Re.1
    rw [show x.b ^ 2 - ∑ m : Fin 256, key x z m.castSucc ^ 2 = (s * s + u : ℕ) by push_cast; rw [← hs, ← hu]; linarith, hs, Int.sqrt_natCast, Nat.sqrt_add_eq _ (by omega)]
  · have : |x.m₀ * radius x z * late z .n₁| ≤ 62 * 24200 * 1238049 := by rw [abs_mul]; exact mul_le_mul mr n1 (abs_nonneg _) (by norm_num)
    have : ((|x.m₀ * radius x z * late z .n₁| : ℤ) : ℝ) ≤ 62 * 24200 * 1238049 := by exact_mod_cast this
    push_cast at this ⊢
    exact this.trans_lt (by norm_num [P])
  · refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ P).1 ?_ |> Int.modEq_iff_dvd.2
    have := m .score
    simp only [law, Int.cast_id] at this
    push_cast at this ⊢
    linear_combination -this
  · have l2 := Real.log_two_lt_d9
    have l0 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have mp : (0 : ℝ) < x.m₀ := by exact_mod_cast (by omega : 0 < x.m₀)
    have e : (((slack z - x.half - x.m₀ * radius x z * late z .n₁ : ℤ) : ℝ) + x.half) * unit + radius x z * inner x z / (2 ^ 36 * scale x) =
        ((slack z : ℤ) + (x.m₀ * radius x z : ℤ) * (late z .n₀ : ℤ) / 19 ^ 5) * unit := by
      rw [show inner x z = 19 ^ 5 * late z .n₁ + late z .n₀ by linarith, unit, scale]; push_cast; field_simp; ring
    have s : |((slack z : ℤ) : ℝ)| ≤ 2141450959 := by exact_mod_cast slack_le d
    have t : |((x.m₀ * radius x z : ℤ) : ℝ) * (late z .n₀ : ℤ)| ≤ 62 * 24200 * 1238049 := by
      rw [abs_mul]; exact mul_le_mul (by exact_mod_cast mr) (by exact_mod_cast abs_le.2 n0) (abs_nonneg _) (by norm_num)
    have u0 : 0 < unit := by unfold unit; positivity
    have u1 : unit ≤ 0.6931471808 / (3 * 2 ^ 37) := by unfold unit; gcongr
    have main : |((slack z : ℤ) + (x.m₀ * radius x z : ℤ) * (late z .n₀ : ℤ) / 19 ^ 5) * unit| ≤ (2141450959 + 62 * 24200 * 1238049 / 19 ^ 5) * (0.6931471808 / (3 * 2 ^ 37)) := by
      rw [abs_mul, abs_of_pos u0]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add s (by rw [abs_div, abs_of_pos (show (0 : ℝ) < 19 ^ 5 by norm_num)]; gcongr))) u1 u0.le (by norm_num)
    have := abs_le.1 r.half
    rw [← e, add_mul, abs_le] at main
    rw [abs_le]; norm_num at main u1 ⊢; constructor <;> linarith
  · refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ P).1 ?_ |> Int.modEq_iff_dvd.2
    have := m (.link k)
    simp only [law, Int.cast_id] at this
    push_cast at this ⊢
    linear_combination this

end Glaze.Vole.Relation
