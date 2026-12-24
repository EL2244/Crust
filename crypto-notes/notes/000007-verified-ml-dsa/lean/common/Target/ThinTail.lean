import Target.ShuffleDef
import Target.Crowd
/-! The sizes stay in a narrow band. -/
namespace MlDsa.Target
open Skel Skel.Dist Classical
open Problems (unifT)
open FinSum (FinT univ card)
variable {C : Type} [FinT C] {L a S K : Nat}

namespace Tl
theorem coin (hL : 0 < L) (ha : a ≤ L) (x : Rat) :
    ((unif (List.range L)).map fun i => decide (i < a)).E (fun b => if b = true then 1 + x else 1) = 1 + a * (x * (L : Rat)⁻¹) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  have l : ((a + d : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 hL)
  have i := Rat.inv_mul_cancel _ l
  rw [E_map, E_unif, List.length_range, List.range_add, lsum_append, lsum_map,
    lsum_congr (g := fun _ => 1 + x) (fun j hj => if_pos (decide_eq_true (List.mem_range.1 hj))),
    lsum_congr (u := List.range d) (g := fun _ => 1) (fun j _ => if_neg (by simp)), lsum_const, lsum_const,
    List.length_range, List.length_range]
  generalize ((a + d : Nat) : Rat)⁻¹ = v at i ⊢
  rw [Rat.natCast_add] at i
  grind
theorem moment {d : Dist Bool} {x y : Rat} (h : d.E (fun b => if b = true then 1 + x else 1) = 1 + y) (k : Nat) :
    (iid d k).E (fun l => (1 + x) ^ l.count true) = (1 + y) ^ k := by
  induction k with
  | zero => simp [iid, Rat.pow_zero]
  | succ k ih =>
    have e : ∀ (b : Bool) (l : List Bool), (1 + x) ^ (b :: l).count true = (if b = true then 1 + x else 1) * (1 + x) ^ l.count true :=
      fun b l => by cases b <;> simp [Rat.pow_succ, Rat.mul_comm]
    simp only [iid, E_bind, E_map, e, E_mul_left, ih, E_mul_right, h]
    rw [Rat.pow_succ, Rat.mul_comm]
theorem markov {α : Type} (d : Dist α) (p : α → Prop) [DecidablePred p] {φ : α → Rat} {A c : Rat} (hA : 0 < A) (hc : 0 < c) (h0 : ∀ v, 0 ≤ φ v)
    (h : ∀ v, p v → A ≤ φ v) (hB : d.E φ * c ≤ A) : d.E (fun v => ind (decide (p v))) ≤ 1 / c := by
  have s : A * d.E (fun v => ind (decide (p v))) ≤ d.E φ := by
    rw [← E_mul_left]
    refine E_mono _ fun v => ?_
    by_cases z : p v
    · rw [decide_eq_true z, ind_true, Rat.mul_one]; exact h v z
    · rw [decide_eq_false z, ind_false, Rat.mul_zero]; exact h0 v
  have t := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right s (Rat.le_of_lt hc)) hB
  generalize d.E (fun v => ind (decide (p v))) = e at t
  have u : e * c ≤ 1 := Rat.not_lt.1 fun z => by
    have := Rat.mul_lt_mul_of_pos_left z hA
    grind
  have := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt (Rat.inv_pos.2 hc))
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hc), Rat.mul_one, ← Rat.div_def] at this
theorem pow_anti {v : Rat} (h0 : 0 ≤ v) (h1 : v ≤ 1) {m n : Nat} (h : m ≤ n) : v ^ n ≤ v ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have a := pow_le_pow_left h0 h1 k
  rw [one_pow'] at a
  have := Rat.mul_le_mul_of_nonneg_left a (Rat.pow_nonneg (n := m) h0)
  rwa [Rat.mul_one, ← pow_add'] at this
theorem gap_low {x z : Rat} {t j S M K : Nat} (x0 : 0 ≤ x) (x1 : x < 1) (z0 : 0 ≤ z) (hz : 1 ≤ M * z)
    (hS : 1 + z ≤ (1 + x) * (1 - S * (x * x))) (ht : t ≤ S * (j + 1)) (hj : M * K ≤ j + 1) :
    2 ^ K ≤ (1 + x) ^ (t + (j + 1)) * (1 + -x) ^ t := by
  have xx := Rat.mul_nonneg x0 x0
  have x2 : x * x ≤ x := by have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt x1) x0; grind
  have b2 : (2 : Rat) ^ K ≤ (1 + z) ^ (j + 1) := by
    have := Cr.bern (y := z) (by grind) M
    refine Rat.le_trans (pow_le_pow_left (b := (1 + z) ^ M) (by decide) (by grind) K) ?_
    rw [← pow_mul']
    exact pow_le_pow_right (by grind) hj
  have c := Cr.bern (y := -(x * x)) (by grind) S
  have b3 : 1 + z ≤ (1 + x) * (1 + -(x * x)) ^ S := by
    have := Rat.mul_le_mul_of_nonneg_left c (show 0 ≤ 1 + x by grind)
    generalize (1 + -(x * x)) ^ S = u at this
    grind
  have b4 := pow_le_pow_left (show 0 ≤ 1 + z by grind) b3 (j + 1)
  rw [mul_pow', ← pow_mul'] at b4
  have b5 := Rat.mul_le_mul_of_nonneg_left (pow_anti (v := 1 + -(x * x)) (by grind) (by grind) ht)
    (Rat.pow_nonneg (n := j + 1) (show 0 ≤ 1 + x by grind))
  refine Rat.le_trans b2 (Rat.le_trans b4 (Rat.le_trans b5 (le_of_eq' ?_)))
  rw [show 1 + -(x * x) = (1 + x) * (1 + -x) by grind, mul_pow', pow_add' _ t]
  grind
theorem pars (hS : 8 ≤ S) : ∃ x z : Rat, 0 < x ∧ x < 1 ∧ 0 ≤ z ∧ 1 ≤ ((5 * S : Nat) : Rat) * z ∧ 1 + z ≤ (1 + x) * (1 - S * (x * x)) := by
  have s8 : (8 : Rat) ≤ S := Rat.natCast_le_natCast.2 hS
  have s0 : (0 : Rat) < S := by grind
  have i := Rat.inv_mul_cancel _ (Rat.ne_of_gt s0)
  have p := Rat.inv_pos.2 s0
  rw [Rat.natCast_mul]
  simp only [Rat.natCast_ofNat]
  generalize (S : Rat) = s at *
  generalize s⁻¹ = u at i p
  have a := Rat.mul_le_mul_of_nonneg_left s8 (Rat.le_of_lt p)
  have u8 : u * 8 ≤ 1 := by grind
  have b := Rat.mul_le_mul_of_nonneg_left u8 (Rat.le_of_lt p)
  have e : s * (u / 2 * (u / 2)) = u / 4 := by grind
  refine ⟨u / 2, u / 5, by grind, by grind, by grind, by grind, ?_⟩
  rw [e]
  grind
theorem signs {x u : Rat} (x0 : 0 < x) (x1 : x < 1) (u0 : 0 ≤ u) :
    1 ≤ 1 + x ∧ 0 < 1 + x ∧ 0 < 1 + -x ∧ 1 + -x ≤ 1 ∧ -1 ≤ u ∧ 0 ≤ 1 + u := by grind
theorem low_pow {x u : Rat} (x0 : 0 ≤ x) (u0 : 0 ≤ u) (lu : L * u = x) (n0 : 0 ≤ 1 - a * u) {U Z : Rat} (t0 : 0 ≤ U)
    (g : Z ≤ (1 + x) ^ a * U) : (1 - a * u) ^ L * Z ≤ U := by
  have b2 := Cr.bern (y := u) (by grind) L
  rw [lu] at b2
  have b3 := pow_le_pow_left (show 0 ≤ 1 + x by grind) b2 a
  have b4 := pow_le_pow_left (Rat.mul_nonneg (Rat.pow_nonneg (n := a) (show 0 ≤ 1 + u by grind)) n0) (Cr.bern_up u0 a) L
  rw [one_pow', mul_pow', ← pow_mul', Nat.mul_comm a L, pow_mul'] at b4
  have p0 := Rat.pow_nonneg (n := L) n0
  have c1 := Rat.mul_le_mul_of_nonneg_left g p0
  have c2 := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left b3 p0) t0
  have c3 := Rat.mul_le_mul_of_nonneg_right b4 t0
  rw [Rat.mul_comm _ ((1 - a * u) ^ L), Rat.one_mul] at c3
  rw [← Rat.mul_assoc] at c1
  exact Rat.le_trans c1 (Rat.le_trans c2 c3)
theorem neg_form (a x v : Rat) : 1 + a * (-x * v) = 1 - a * (x * v) := by grind
theorem below {a l x v : Rat} (h : a ≤ l) (u0 : 0 ≤ x * v) (lu : l * (x * v) = x) (x1 : x < 1) : 0 ≤ 1 - a * (x * v) := by
  have := Rat.mul_le_mul_of_nonneg_right h u0
  grind
theorem cancel {l x : Rat} (h : 0 < l) : l * (x * l⁻¹) = x := by
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt h)
  grind
theorem both {j : Nat} (ha : a ≤ L) (hS : 8 ≤ S) (a0 : 0 < a) (hm : a ≤ S * (j + 1)) (hj : 5 * S * K ≤ j + 1) :
    (binomial L a).E (fun v => ind (decide (a + j < v))) ≤ 1 / 2 ^ K ∧ (binomial L a).E (fun v => ind (decide (v < a - j))) ≤ 1 / 2 ^ K := by
  have L0 : 0 < L := Nat.lt_of_lt_of_le a0 ha
  obtain ⟨x, z, x0, x1, z0, hz, hx⟩ := pars hS
  have u0 : 0 ≤ x * (L : Rat)⁻¹ := Rat.mul_nonneg (Rat.le_of_lt x0) (inv_nonneg' Rat.natCast_nonneg)
  have lu : (L : Rat) * (x * (L : Rat)⁻¹) = x := cancel (Rat.natCast_pos.2 L0)
  have k0 : (0 : Rat) < 2 ^ K := Rat.pow_pos (by decide)
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := signs x0 x1 u0
  refine ⟨?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 a0
    refine markov _ (fun v => m + 1 + j < v) (φ := fun v => (1 + x) ^ v) (A := (1 + x) ^ (m + j + 1 + 1)) (Rat.pow_pos s2) k0
      (fun _ => Rat.pow_nonneg (Rat.le_of_lt s2)) (fun v hv => pow_le_pow_right s1 (by omega)) ?_
    rw [binomial, E_map, moment (coin L0 ha x)]
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt k0))
      (Cr.gap (n := (m + 1) * L) (b := L) (Rat.le_of_lt x0) x1 u0 lu z0 hz hx (Nat.le_of_eq (Nat.mul_comm ..)) hm hj)
    rw [pow_mul']
    exact pow_le_pow_left (Rat.add_nonneg (by decide) (Rat.mul_nonneg Rat.natCast_nonneg u0)) (Cr.bern s5 _) L
  · by_cases e : j + 1 ≤ a
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' e
      have g := gap_low (t := t) (j := j) (Rat.le_of_lt x0) x1 z0 hz hx (Nat.le_trans (Nat.le_add_right ..) hm) hj
      refine markov _ (fun v => v < t + (j + 1) - j) (φ := fun v => (1 + -x) ^ v) (A := (1 + -x) ^ t) (Rat.pow_pos s3) k0
        (fun _ => Rat.pow_nonneg (Rat.le_of_lt s3)) (fun v hv => pow_anti (Rat.le_of_lt s3) s4 (by omega)) ?_
      rw [binomial, E_map, moment (coin L0 ha (-x)), neg_form]
      exact low_pow (Rat.le_of_lt x0) u0 lu (below (Rat.natCast_le_natCast.2 ha) u0 lu x1) (Rat.pow_nonneg (Rat.le_of_lt s3)) g
    · refine Rat.le_trans (le_of_eq' ((E_congr _ fun v => ?_).trans (E_zero _))) (div_nonneg' (by decide) (Rat.le_of_lt k0))
      rw [decide_eq_false (by omega)]; rfl
theorem two {x y z e : Rat} (h : x ≤ y + z) (a : y ≤ 1 / e) (b : z ≤ 1 / e) : x ≤ 2 / e := by
  rw [Rat.div_def] at *
  grind
end Tl
open Tl

theorem binomial_tail (ha : a ≤ L) (hS : 8 ≤ S) (h : 5 * K * S ^ 2 ≤ a) :
    (binomial L a).Pr (fun x => decide (x < a - a / S ∨ a + a / S < x)) ≤ 2 / 2 ^ K := by
  by_cases k : K = 0
  · subst k; exact Rat.le_trans (E_test_le_one _ (test_ind _)) (by decide +kernel)
  have S0 : 0 < S := by omega
  have hj : 5 * S * K ≤ a / S := (Nat.le_div_iff_mul_le S0).2 (by
    rw [Nat.pow_two, ← Nat.mul_assoc, Nat.mul_right_comm 5 K S] at h; exact h)
  have a0 : 0 < a := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) S0) (Nat.pos_of_ne_zero k))
    (Nat.le_trans hj (Nat.div_le_self ..))
  have b := both ha hS a0 (Nat.le_of_lt (Nat.lt_mul_div_succ a S0)) (Nat.le_succ_of_le hj)
  generalize a / S = j at b
  have s := E_mono (binomial L a) (f := fun v => ind (decide (v < a - j ∨ a + j < v)))
    (g := fun v => ind (decide (v < a - j)) + ind (decide (a + j < v))) fun v => by
      by_cases p : v < a - j <;> by_cases q : a + j < v <;> simp [p, q] <;> decide +kernel
  rw [E_add] at s
  exact two s b.2 b.1
theorem sizes_tail (ha : a ≤ L) (hS : 8 ≤ S) (h : 5 * K * S ^ 2 ≤ a) :
    (sizes C L a).Pr (fun size => decide (¬ ∀ c, a - a / S ≤ size c ∧ size c ≤ a + a / S)) ≤ card C * (2 / 2 ^ K) := by
  refine Rat.le_trans (E_le_lsum_of_cover _ (univ C) (h := fun c size => ind (decide
    (size c < a - a / S ∨ a + a / S < size c))) fun size _ => ?_) ?_
  · by_cases e : ∀ c, a - a / S ≤ size c ∧ size c ≤ a + a / S
    · exact Rat.le_trans (le_of_eq' (congrArg ind (decide_eq_false (not_not_intro e)))) (lsum_nonneg fun _ _ => ind_nonneg _)
    · obtain ⟨c, hc⟩ := Classical.not_forall.1 e
      refine Rat.le_trans (ind_le_one _) (Rat.le_trans (le_of_eq' ?_) (le_lsum_of_mem (fun _ _ => ind_nonneg _) (FinSum.mem_univ c)))
      rw [decide_eq_true (by generalize a / S = j at hc; omega)]; rfl
  · refine Rat.le_trans (lsum_le fun c _ => ?_) (le_of_eq' (lsum_const ..))
    refine Rat.le_trans ?_ (binomial_tail ha hS h)
    rw [sizes, prodF_extract _ _ FinSum.nodup_univ (FinSum.mem_univ c) 0]
    refine E_mono _ fun v => E_le_const _ (ind_nonneg _) fun e _ => ?_
    rw [setAt_self]
    exact Rat.le_refl
end MlDsa.Target
