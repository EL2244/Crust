import Aggregate.Unregistered.Proof.Key.WeightSets
import Aggregate.Unregistered.Proof.Key.WeightSums
import Aggregate.Unregistered.Statement.Key.Link
open Aggregate.Circuit.Rounds.Circ.Slot

open Finset

namespace Aggregate.Circuit.Unregistered.Weight

open Aggregate.Circuit.Rounds.Circ.Slot.Each (eqN eqN_add)

variable {E : Type} [CommRing E]

theorem sum_range_list (f : ℕ → E) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_range_list f n, sum_range_succ]; simp

theorem sum_flat {α β : Type} (g : α → List β) (f : β → E) :
    ∀ l : List α, ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum
  | [] => by simp
  | a :: l => by rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flat g f l]; simp

theorem sum_mem (N : ℕ) (c w : ℕ → E) (l : List ℕ) (hn : l.Nodup) (hl : ∀ a ∈ l, a < N) :
    ∑ a ∈ range N, c a * (if a ∈ l then w a else 0) = (l.map fun a => c a * w a).sum := by
  rw [← List.sum_toFinset _ hn]
  symm
  refine (sum_congr rfl fun a ha => ?_).trans (sum_subset (fun a ha => mem_range.2 (hl a (List.mem_toFinset.1 ha))) ?_)
  · rw [if_pos (List.mem_toFinset.1 ha)]
  · intro a _ ha
    rw [if_neg fun h => ha (List.mem_toFinset.2 h), mul_zero]

theorem sum_pairs (N : ℕ) (c w : ℕ → E) : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 < N ∧ p.2 < N) →
    ∑ a ∈ range N, c a * (l.map fun p => (if p.1 = a then w p.1 else 0) + if p.2 = a then w p.1 else 0).sum =
      (l.map fun p => w p.1 * c p.1).sum + (l.map fun p => w p.1 * c p.2).sum
  | [], _ => by simp
  | p :: l, h => by
    have ih := sum_pairs N c w l fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih, mul_ite, mul_zero, sum_ite_eq, mem_range, h1,
      h2, if_true]
    ring

theorem ext_weight (cw pj : ℕ → E) : ∑ a ∈ range (2 ^ 13), eqN 13 pj a * wordWeight cw a =
    (pubAt.map fun a => eqN 13 cw a * eqN 13 pj a).sum + ((copies.map fun p => eqN 13 cw p.1 * eqN 13 pj p.1).sum +
      (copies.map fun p => eqN 13 cw p.1 * eqN 13 pj p.2).sum) := by
  simp only [wordWeight, mul_add, sum_add_distrib]
  rw [sum_mem _ _ _ _ pub_nodup pub_lt, sum_pairs _ _ (eqN 13 cw) _ copies_lt]
  simp only [mul_comm]

variable [CharP E 2] (cw pj : ℕ → E)

def q (d n j : ℕ) : E := pr n (fun i => cw (d + i) * pj (d + i)) (fun i => zz (cw (d + i)) (pj (d + i))) j

theorem both30 (b t : ℕ) (hb : b < 32) (ht : t < 128) :
    eqN 13 cw (128 * b + t) * eqN 13 pj (128 * b + t) = q cw pj 0 7 t * q cw pj 7 5 b * zz (cw 12) (pj 12) := by
  simp only [q, Nat.zero_add]
  rw [eq_lane30 cw b t hb ht, eq_lane30 pj b t hb ht, ← eq_mul, ← eq_mul 5 (fun i => cw (7 + i)) (fun i => pj (7 + i)),
    ← zz_eq]
  ring

theorem both31 (k y t : ℕ) (hk : k < 8) (hy : y < 4) (ht : t < 128) :
    eqN 13 cw (lane31 k y t) * eqN 13 pj (lane31 k y t) =
      q cw pj 0 7 t * (q cw pj 7 3 k * q cw pj 10 2 y) * (cw 12 * pj 12) := by
  simp only [q, Nat.zero_add]
  rw [eq_lane31 cw k y t hk hy ht, eq_lane31 pj k y t hk hy ht, ← eq_mul,
    ← eq_mul 3 (fun i => cw (7 + i)) (fun i => pj (7 + i)), ← eq_mul 2 (fun i => cw (10 + i)) (fun i => pj (10 + i))]
  ring

theorem pub_sum : (pubAt.map fun a => eqN 13 cw a * eqN 13 pj a).sum =
    (∑ t ∈ range 8, q cw pj 0 7 (120 + t)) * (∑ b ∈ range 30, q cw pj 7 5 b) * zz (cw 12) (pj 12) +
    ((List.range' 92 4 ++ List.range' 119 9).map (q cw pj 0 7)).sum *
      ((∑ k ∈ range 6, q cw pj 7 3 k) * ∑ y ∈ range 4, q cw pj 10 2 y) * (cw 12 * pj 12) +
    (∑ t ∈ range 8, q cw pj 0 7 (112 + t)) * (q cw pj 7 3 7 * q cw pj 10 2 3) * (cw 12 * pj 12) := by
  unfold pubAt
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, sum_flat, sum_flat, sum_range_list,
    sum_range_list, List.map_map, sum_range_list]
  congr 1
  · congr 1
    · rw [mul_comm (∑ t ∈ range 8, _), sum_mul_sum, sum_mul]
      refine sum_congr rfl fun b hb => ?_
      rw [List.map_map, sum_range_list, sum_mul]
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.1 hb
      have := mem_range.1 ht
      simp only [Function.comp]
      rw [Nat.add_assoc, both30 cw pj b (120 + t) (by omega) (by omega)]
      ring
    · rw [← s_grid, mul_sum, sum_mul]
      refine sum_congr rfl fun x hx => ?_
      have := mem_range.1 hx
      rw [List.map_map, ← List.sum_map_mul_right, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      have : t < 128 := by
        simp only [List.mem_append, List.mem_range'_1] at ht
        omega
      exact both31 cw pj (x % 6) (x / 6) t (by omega) (by omega) this
  · rw [sum_mul, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    exact both31 cw pj 7 3 (112 + t) (by omega) (by omega) (by omega)

theorem copy_list (f : ℕ × ℕ → E) : (copies.map f).sum = ∑ k ∈ range 6, ∑ y ∈ range 4, ∑ e ∈ range 23,
    f (lane31 k y (96 + e), lane31 (6 + k % 2) (k / 2) (y + 4 * e)) := by
  unfold copies
  rw [sum_flat, sum_range_list]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_flat, sum_range_list]
  refine sum_congr rfl fun y _ => ?_
  rw [List.map_map, sum_range_list]
  rfl

theorem sum_three (a b c : ℕ) (f g h : ℕ → E) (r : E) :
    (∑ e ∈ range c, h e) * ((∑ k ∈ range a, f k) * ∑ y ∈ range b, g y) * r =
      ∑ k ∈ range a, ∑ y ∈ range b, ∑ e ∈ range c, h e * (f k * g y) * r := by
  rw [sum_mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul, sum_mul]

theorem dst_sum : (copies.map fun p => eqN 13 cw p.1 * eqN 13 pj p.1).sum =
    (∑ e ∈ range 23, q cw pj 0 7 (96 + e)) * ((∑ k ∈ range 6, q cw pj 7 3 k) * ∑ y ∈ range 4, q cw pj 10 2 y) *
      (cw 12 * pj 12) := by
  rw [copy_list, sum_three]
  refine sum_congr rfl fun k hk => sum_congr rfl fun y hy => sum_congr rfl fun e he => ?_
  have := mem_range.1 hk
  have := mem_range.1 hy
  have := mem_range.1 he
  exact both31 cw pj k y (96 + e) (by omega) (by omega) (by omega)

theorem src_sum : (copies.map fun p => eqN 13 cw p.1 * eqN 13 pj p.2).sum =
    (∑ e ∈ range 23, pr 5 (fun i => cw i * pj (2 + i)) (fun i => zz (cw i) (pj (2 + i))) e) *
      ((∑ k ∈ range 6, pr 3 (fun i => cw (7 + i) * kb pj i) (fun i => zz (cw (7 + i)) (kb pj i)) k) *
        ∑ y ∈ range 4, pr 2 (fun i => cw (10 + i) * pj i) (fun i => zz (cw (10 + i)) (pj i)) y) *
      (cw 5 * cw 6 * pj 8 * pj 9 * (cw 12 * pj 12)) := by
  rw [copy_list, sum_three]
  refine sum_congr rfl fun k hk => sum_congr rfl fun y hy => sum_congr rfl fun e he => ?_
  have hk := mem_range.1 hk
  have hy := mem_range.1 hy
  have he := mem_range.1 he
  have hb := eq_block pj k hk
  rw [← eq_mul 5 cw (fun i => pj (2 + i)), ← eq_mul 3 (fun i => cw (7 + i)) (kb pj),
    ← eq_mul 2 (fun i => cw (10 + i)) pj]
  dsimp only
  rw [eq_lane31 cw k y _ (by omega) hy (by omega), eq_lane31 pj _ _ _ (by omega) (by omega) (by omega),
    eq_copy cw e (by omega), eq_source pj y e hy]
  linear_combination (eqN 5 cw e * (cw 5 * cw 6) * eqN 3 (fun i => cw (7 + i)) k * eqN 2 (fun i => cw (10 + i)) y *
    cw 12 * (eqN 2 pj y * eqN 5 (fun i => pj (2 + i)) e) * pj 12) * hb

def lanes : E :=
  let e := fun i => ee (cw i) (pj i)
  let o := fun i => cw i * pj i
  let z := fun i => zz (cw i) (pj i)
  let six := fun a0 a1 a2 b0 b1 b2 : E => ee a0 b0 * (ee a1 b1 * ee a2 b2 + a1 * b1 * (a2 * b2))
  let top := o 8 * o 9 * (o 10 * o 11)
  let rho := e 0 * e 1 * e 2 * o 3 * (o 4 * o 5 * o 6) * (e 7 * (e 8 * e 9 * e 10 * e 11 + top)) * z 12
  let own := (e 0 * e 1 * e 2 * e 3 * e 4 * o 5 + e 0 * e 1 * o 2 * o 3 * o 4 * z 5) * o 6 *
    six (cw 7) (cw 8) (cw 9) (pj 7) (pj 8) (pj 9) * (e 10 * e 11)
  let most := ee (cw 0) (pj 2) * ee (cw 1) (pj 3) * ee (cw 2) (pj 4) *
    (ee (cw 3) (pj 5) * ee (cw 4) (pj 6) + cw 3 * pj 5 * (cw 4 * pj 6))
  let at23 := cw 0 * pj 2 * (cw 1 * pj 3) * (cw 2 * pj 4) * zz (cw 3) (pj 5) * (cw 4 * pj 6)
  let src := cw 5 * cw 6 * pj 8 * pj 9 * (most + at23) * six (cw 7) (cw 8) (cw 9) (pj 7) (pj 10) (pj 11) *
    (ee (cw 10) (pj 0) * ee (cw 11) (pj 1))
  let mu := e 0 * e 1 * e 2 * z 3 * (o 4 * o 5 * o 6) * o 7 * top
  rho + o 12 * (own + src + mu)

theorem lanes_eq : ∑ a ∈ range (2 ^ 13), eqN 13 pj a * wordWeight cw a = lanes cw pj := by
  have hown := s_own (fun i => cw (0 + i) * pj (0 + i)) (fun i => zz (cw (0 + i)) (pj (0 + i)))
  have h7 : q cw pj 7 3 7 = cw 7 * pj 7 * (cw 8 * pj 8) * (cw 9 * pj 9) := by simp +decide [q, pr, prod_range_succ]
  have h3 : q cw pj 10 2 3 = cw 10 * pj 10 * (cw 11 * pj 11) := by simp +decide [q, pr, prod_range_succ]
  have hq : ∀ d n, q cw pj d n = pr n (fun i => cw (d + i) * pj (d + i)) (fun i => zz (cw (d + i)) (pj (d + i))) :=
    fun _ _ => rfl
  rw [ext_weight, pub_sum, dst_sum, src_sum, h7, h3]
  simp only [hq]
  rw [eq_sub_of_add_eq hown, s_rho, s_mu, s_blocks, s_six, s_six, s_four, s_four, s_planes]
  generalize ∑ e ∈ range 23, pr 7 (fun i => cw (0 + i) * pj (0 + i)) (fun i => zz (cw (0 + i)) (pj (0 + i))) (96 + e) = D
  simp only [lanes, kb, oz, Nat.reduceAdd, CharTwo.sub_eq_add, Nat.zero_add, if_true, Nat.reduceEqDiff, if_false,
    one_ne_zero, OfNat.ofNat_ne_zero]
  linear_combination (D * (ee (cw 7) (pj 7) * (ee (cw 8) (pj 8) * ee (cw 9) (pj 9) + cw 8 * pj 8 * (cw 9 * pj 9)) *
    (ee (cw 10) (pj 10) * ee (cw 11) (pj 11))) * (cw 12 * pj 12)) * (two0 (E := E))

end Aggregate.Circuit.Unregistered.Weight

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds.Circ.Slot.Each (eqN)

theorem closed_weight (E : Type) [CommRing E] [CharP E 2] (X : E) (cw ps pj : ℕ → E) :
    closedWeight X cw ps pj =
      Each.ext 13 (fun a => Each.ext 6 (fun b => wordWeight cw a * X ^ b) ps) pj := by
  have h0 : closedWeight X cw ps pj = (∏ k ∈ range 6, (1 + ps k * (1 + X ^ 2 ^ k))) * Weight.lanes cw pj := rfl
  rw [h0, ← Weight.ext_pow_two, ← Weight.lanes_eq]
  unfold Each.ext
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun b _ => by ring

end Aggregate.Circuit.Unregistered
