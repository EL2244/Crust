import Refine.GlazeKeygen.Proof.Early
import Refine.GlazeKeygen.Proof.Points
/-! # The images lie on one polynomial, and the masks cancel -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (take num done need orElse ends within run_bind run_need run_orElse run_ends run_done run_take run_pure run_map run_within)
open Refine.Pingo.Witness (Eats)
open Hon

namespace Late
theorem image_sum {ι : Type} (c : Class) (rho) (s : Finset ι) (a : ι → Fq) (x : ι → ℕ → Fq) (e) :
    c.image rho (fun n => ∑ i ∈ s, a i * x i n) e = ∑ i ∈ s, a i * c.image rho (x i) e := by
  induction s using Finset.induction_on with
  | empty => simpa [← Pi.zero_def] using image_smul c rho 0 0 e
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih, ← image_smul, ← image_add]
    exact congrArg (c.image rho · e) (funext fun n => by simp [Finset.sum_insert hi])
theorem image_sub (c : Class) (rho) (x y : ℕ → Fq) (e) : c.image rho (fun n => x n - y n) e = c.image rho x e - c.image rho y e := by
  rw [eq_sub_iff_add_eq, ← image_add]; congr 1; funext n; simp
open Polynomial in
/-- L_H as a polynomial. -/
def poly (c : Class) (H : Finset ℕ) : Fq[X] := ∏ u ∈ Finset.range c.N \ H, (C (u + 1 : Fq) - X) * C (u + 1 : Fq)⁻¹
theorem poly_eval (c : Class) (H x) : (poly c H).eval x = c.lagrange H x := by simp [poly, Class.lagrange, Polynomial.eval_prod]
theorem poly_degree {c : Class} (F : Facts c) {H} (hH : H ∈ c.holders) : (poly c H).natDegree ≤ c.T - 1 := by
  obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hH
  have := F.sizes
  refine (Polynomial.natDegree_prod_le ..).trans ((Finset.sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans ?_)
  · refine (Polynomial.natDegree_mul_C_le ..).trans ((Polynomial.natDegree_sub_le ..).trans ?_)
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X]; rfl
  · rw [Finset.card_sdiff_of_subset h1, Finset.card_range, h2, Class.m]; simp; omega
/-- The images of f lie on a polynomial of degree below T, whose value at 0 is the image of the sum of all pieces. -/
theorem aligned {k : Held} (F : Facts k.c) (rho) (e) (y : ℕ → Fq) (hy : ∀ j < k.c.N, y j = k.c.image rho (Held.weighed { k with i := j }) e) :
    (∀ j < k.c.N, through k.c.T y (j + 1) = y j) ∧ through k.c.T y 0 = k.c.image rho (fun n => (∑ H ∈ k.c.holders, k.value H) n) e := by
  have S := F.sizes
  let G : Polynomial Fq := ∑ H ∈ k.c.holders, poly k.c H * .C (k.c.image rho (k.value H ·) e)
  have d : G.degree < k.c.T := by
    have : G.natDegree ≤ k.c.T - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun H hH => (Polynomial.natDegree_mul_C_le ..).trans (poly_degree F hH)
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : G.natDegree < k.c.T))
  have ev (x) : G.eval x = ∑ H ∈ k.c.holders, k.c.lagrange H x * k.c.image rho (k.value H ·) e := by
    simp only [G, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, poly_eval]
  have node (j) (hj : j < k.c.N) : y j = G.eval (j + 1 : Fq) := by
    rw [hy j hj, ev]
    refine (image_sum k.c rho _ (fun H => k.c.lagrange H (j + 1)) (fun H n => k.value H n) e).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun H _ => ?_
    split
    · rfl
    · rename_i n
      rw [Class.lagrange, Finset.prod_eq_zero (i := j) (by simp [hj, n]) (by simp), zero_mul]
  have all (x) : through k.c.T y x = G.eval x := by
    rw [← through_eval (by omega) G d]
    exact Finset.sum_congr rfl fun u hu => by rw [node u (by simp at hu; omega)]
  refine ⟨fun j hj => (all _).trans (node j hj).symm, ?_⟩
  rw [all, ev]
  have one (H) : k.c.lagrange H 0 = 1 := Finset.prod_eq_one fun u hu => by
    rw [sub_zero, mul_inv_cancel₀]
    exact_mod_cast small_ne (a := u + 1) (b := 0) (by simp at hu; omega) (by omega) (by omega)
  simp only [one]
  rw [← image_sum k.c rho _ (fun _ => 1) fun H n => k.value H n]
  simp [Finset.sum_apply]
theorem dealt_sum {k : Held} (hN : k.c.N ≤ 25) : ∑ i ∈ Finset.range k.c.N, Held.dealt { k with i } = ∑ H ∈ k.c.holders, k.value H := by
  have e (i : ℕ) : Held.dealt { k with i } = ∑ H ∈ k.c.holders with k.c.dealer (word H) = i, k.value H := rfl
  simp only [e]
  convert Finset.sum_fiberwise_of_maps_to (g := fun H => k.c.dealer (word H))
    (fun _ hH => Finset.mem_range.2 (dealer_mem hN (m_pos _) (word_ordered hN hH)).1) k.value
theorem cancel (N : ℕ) (M : ℕ → ℕ → Fq) (h : ∀ i < N, ∀ j < N, M i j = M j i) :
    ∑ i ∈ Finset.range N, ((others N i).map fun j => (if i < j then 1 else -1 : Fq) * M i j).sum = 0 := by
  let g (i j : ℕ) : Fq := if j ≠ i then (if i < j then 1 else -1 : Fq) * M i j else 0
  have e (i) : ((others N i).map fun j => (if i < j then 1 else -1 : Fq) * M i j).sum = ∑ j ∈ Finset.range N, g i j := by
    rw [← Finset.sum_filter, others, ← List.sum_toFinset _ (List.nodup_range.filter _)]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  simp only [e]
  have s : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, g i j = -∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, g i j := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have := h i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)
    rcases lt_trichotomy i j with c | rfl | c
    · simp [g, c, c.ne, c.ne', c.not_gt, this]
    · simp [g]
    · simp [g, c, c.ne, c.ne', c.not_gt, this]
  have two : (2 : Fq) ≠ 0 := by exact_mod_cast small_ne (a := 2) (b := 0) (by omega) (by omega) (by omega)
  exact (mul_eq_zero.1 (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.2 s)).resolve_left two
theorem ends_all {ι β : Type} (d : β) (f : ι → Option β) (l : List ι) {s v} (h : (l.mapM (fun j => ends (f j)) s).run = some (.ok v)) :
    v = (l.map fun j => (f j).getD d, s) := by
  induction l generalizing v with
  | nil => cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨x, e1, h⟩ := Pingo.Kg.bind_ok h
    obtain ⟨y, e2, h⟩ := Pingo.Kg.bind_ok h
    rw [run_ends] at e1
    cases g : f a <;> rw [g] at e1 <;> cases e1
    cases ih e2; cases h
    simp [g]
/-- The part of a party on a recentred class. -/
theorem part_eq {r : Run} (c : r.k.c.Recentred) {v} (h : (r.part []).run = some (.ok (v, []))) (e) : v e = (r.psi.getD 0 e : ℤ) + r.k.dealt e +
    (r.k.others.map fun j => (if r.k.i < j then 1 else -1 : Fq) * (((r.mask j).getD [])[e]! : ℕ)).sum := by
  rw [Run.part, if_pos c] at h
  obtain ⟨x, e1, h⟩ := Pingo.Kg.bind_ok h
  obtain ⟨y, e2, h⟩ := Pingo.Kg.bind_ok h
  rw [run_orElse] at e1
  cases g : r.psi <;> rw [g] at e1 <;> cases e1
  cases ends_all [] _ _ e2; cases h
  simp only [Option.getD_some, List.zip_map_right, List.map_map]
  congr 2
  rw [← List.map_id r.k.others, List.zip_map', List.map_map, List.map_id]; rfl
theorem min_le (x : ℤ) : |(x : Fq).valMinAbs| ≤ |x| := by
  have := ZMod.natAbs_min_of_le_div_two q _ x (ZMod.coe_valMinAbs (x : Fq)) (ZMod.natAbs_valMinAbs_le _)
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs x]; exact_mod_cast this
theorem min_eq {x : ℤ} (h : |x| < 2 ^ 21) : (x : Fq).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by rw [abs_lt] at h; simp only [Set.mem_Ioc, q]; omega⟩
/-- A vector that passes the check at a row of the class has values under 2^21. -/
theorem passes_short {c : Class} (F : Facts c) {r} (hr : r ∈ c.rows) {x : V}
    (h : (Glaze.Listed.check (Glaze.Listed.rowOf r.2) (polysOf c.polys x) c.D).isOk) {e} (he : e < 256 * c.polys) : |x e| < 2 ^ 21 := by
  obtain ⟨l, d, f, -⟩ := F.rows r hr
  have D := Glaze.Wide.rowsHold.1 _ l
  rw [d, spec_ok] at D
  have p : (Glaze.Listed.rowOf r.2).l + (Glaze.Listed.rowOf r.2).k = c.polys := by
    simp only [Glaze.Listed.rowOf, Glaze.KeyCheck.rowOf, D.1.format.1, f]; rfl
  by_contra n
  have m : e % 256 < 256 := Nat.mod_lt _ (by decide)
  have := Glaze.Listed.long_room (x := polysOf c.polys x) (D := c.D) (Glaze.listedCheck.2.2.1 _ _ (.inr l) D.1).1 (by exact_mod_cast F.sizes.2.2.2.2.1)
    (by exact_mod_cast F.sizes.2.2.2.2.2.1) (j := e / 256) (by omega) (v := x e) (by
      rw [polysOf, range_at _ _ _ (by omega)]
      exact Vector.mem_iff_getElem.2 ⟨e % 256, m, by simp [Nat.div_add_mod]⟩) (not_lt.1 n)
  unfold Glaze.Listed.check at h
  rw [if_pos fun k => this.not_ge k.1] at h
  cases h
theorem polysOf_congr {n} {x y : V} (h : ∀ e < 256 * n, x e = y e) : polysOf n x = polysOf n y :=
  List.map_congr_left fun j hj => congrArg _ (funext fun i => h _ (by have := List.mem_range.1 hj; have := i.2; omega))
end Late

end Refine.GlazeKeygen
