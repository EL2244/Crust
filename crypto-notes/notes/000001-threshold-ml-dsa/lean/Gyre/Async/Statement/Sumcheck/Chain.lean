import Gyre.Async.Statement.Model.Values
/-! # Box P's chain of rounds, on any challenges

Box P holds proofs. A proof shows that the sum of w_s x_s y_s over the claims s equals a given value S_0. This module
writes the chain of rules P1 to P3 once. It works over a commutative ring `R` of challenges and any `R`-module `V`.
When `V` is the affine forms of the values, the chain gives the forms of F′, G′ and S′. When `V = R`, it gives their
values at a point. The module folds the weights w_s of the claims into x, so F is the multilinear extension of x.
Rounds count from 0, so round k here is round k + 1 of the specification.

The module proves the facts that completeness needs:
- The chain commutes with linear maps (`ends_map`).
- Suppose 2 has an inverse in `R`. Then the chain of sums of an honest prover is the chain of true sums, and its ends
meet: F′ G′ = S′ (`honest_ends`).
- The value that round k masks reads only the challenges of the earlier rounds (`trueMasked_congr`). So an honest
prover can draw each challenge from the masked values before it, as the calls of rule P1 do (`hMasked`).

The challenges lie in `R`, and S_0 is given whole. -/

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole.Chain

section Defs

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- The weight of the string `s` in a multilinear extension at the point `p`. It is the product of `p b` over the one bits
`b` of `s` and of `1 - p b` over its zero bits, for the `m` bits of `s`. -/
def bitWeight (m : ℕ) (p : Fin m → R) (s : ℕ) : R := ∏ b : Fin m, if s.testBit b then p b else 1 - p b

/-- The multilinear extension of the values `v s`, at strings `s` of `m` bits, read at the point `p`. It is the sum over
`s < 2 ^ m` of `bitWeight m p s • v s`. Rule P1 takes F and G to be such extensions. -/
def extendAt (m : ℕ) (v : ℕ → V) (p : Fin m → R) : V := ∑ s ∈ Finset.range (2 ^ m), bitWeight m p s • v s

/-- The value at `Z` of the polynomial of degree at most 2 that takes the values `g0`, `g1` and `g2` at 0, 1 and 2. The
argument `h` must be the inverse of 2. -/
def throughThree (h : R) (g0 g1 g2 : V) (Z : R) : V :=
  (h * (Z - 1) * (Z - 2)) • g0 - (Z * (Z - 2)) • g1 + (h * Z * (Z - 1)) • g2

/-- The running sums of rule P1. Index 0 is the given sum `S0`. For `k < m`, the prover masks g_k(0) and g_k(2), and
g_k(1) is the previous sum minus g_k(0). The sum at index `k + 1` is this degree-2 polynomial read at `r k`. The list
`g` holds the masked values, two a round: `g (2 * k)` is g_k(0) and `g (2 * k + 1)` is g_k(2). Indices above `m` give
0. -/
def sumAfter (h : R) (m : ℕ) (r : Fin m → R) (S0 : V) (g : ℕ → V) : ℕ → V
  | 0 => S0
  | k + 1 => if hk : k < m then
      throughThree h (g (2 * k)) (sumAfter h m r S0 g k - g (2 * k)) (g (2 * k + 1)) (r ⟨k, hk⟩) else 0

/-- The ends of the chain, by rules P2 and P3.

In those rules, g(Z) = (al + Z (F − al))(be + Z (G − be)). The prover masks g(0) and g(2), and g(1) is the last
running sum. The ends are F′ = al + ζ (F − al), G′ = be + ζ (G − be) and S′ = g(ζ).

Here F and G are the extensions of `x` and `y` at `r`. Index 0 gives F′, index 1 gives G′, and any other index gives
S′. For S′, index `2 * m` of `g` is g(0) and index `2 * m + 1` is g(2). -/
def ends (h : R) (m : ℕ) (r : Fin m → R) (ζ : R) (x y : ℕ → V) (S0 : V) (g : ℕ → V) (al be : V) : ℕ → V
  | 0 => al + ζ • (extendAt m x r - al)
  | 1 => be + ζ • (extendAt m y r - be)
  | _ => throughThree h (g (2 * m)) (sumAfter h m r S0 g m) (g (2 * m + 1)) ζ

end Defs

section Lin

variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem throughThree_map (L : V →ₗ[R] W) (h : R) (g0 g1 g2 : V) (Z : R) :
    L (throughThree h g0 g1 g2 Z) = throughThree h (L g0) (L g1) (L g2) Z := by
  simp [throughThree, map_add, map_sub, map_smul]

theorem extendAt_map (L : V →ₗ[R] W) (m : ℕ) (v : ℕ → V) (p : Fin m → R) :
    L (extendAt m v p) = extendAt m (fun s => L (v s)) p := by
  simp [extendAt, map_sum, map_smul]

theorem sumAfter_map (L : V →ₗ[R] W) (h : R) (m : ℕ) (r : Fin m → R) (S0 : V) (g : ℕ → V) :
    ∀ k, L (sumAfter h m r S0 g k) = sumAfter h m r (L S0) (fun j => L (g j)) k
  | 0 => rfl
  | k + 1 => by
    simp only [sumAfter]
    split_ifs with hk
    · rw [throughThree_map, map_sub, sumAfter_map L h m r S0 g k]
    · simp

theorem ends_map (L : V →ₗ[R] W) (h : R) (m : ℕ) (r : Fin m → R) (ζ : R) (x y : ℕ → V) (S0 : V) (g : ℕ → V)
    (al be : V) (k : ℕ) :
    L (ends h m r ζ x y S0 g al be k) =
      ends h m r ζ (fun j => L (x j)) (fun j => L (y j)) (L S0) (fun j => L (g j)) (L al) (L be) k := by
  rcases k with _ | _ | k
  · simp [ends, extendAt_map, map_add, map_sub, map_smul]
  · simp [ends, extendAt_map, map_add, map_sub, map_smul]
  · simp [ends, throughThree_map, sumAfter_map]

theorem throughThree_sum {ι : Type} (S : Finset ι) (h : R) (a b c : ι → V) (Z : R) :
    throughThree h (∑ t ∈ S, a t) (∑ t ∈ S, b t) (∑ t ∈ S, c t) Z = ∑ t ∈ S, throughThree h (a t) (b t) (c t) Z := by
  simp [throughThree, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end Lin

section Values

variable {R : Type} [CommRing R]

/-- The point whose coordinates below `k` are those of `r`, whose coordinate `k` is `Z`, and whose coordinate `k + 1 + i`
is bit `i` of `t`. -/
def roundPoint (m : ℕ) (r : Fin m → R) (k : ℕ) (Z : R) (t : ℕ) : Fin m → R := fun b =>
  if b.1 < k then r b else if b.1 = k then Z else if t.testBit (b.1 - k - 1) then 1 else 0

/-- The true value g_k(Z) of round `k` in rule P1. It sums F G over the last `m - k - 1` bits, at the point with the
challenges of the earlier rounds, then `Z`, then those bits. F and G are the extensions of `x` and `y`. -/
def roundValue (m : ℕ) (r : Fin m → R) (x y : ℕ → R) (k : ℕ) (Z : R) : R :=
  ∑ t ∈ Finset.range (2 ^ (m - k - 1)), extendAt m x (roundPoint m r k Z t) * extendAt m y (roundPoint m r k Z t)

/-- The values that an honest prover masks, given the values `x` and `y` of its claims and its masks `al` and `be`.

For `j < 2 * m`, the value at `j` is g_k(0) for even `j` and g_k(2) for odd `j`, with `k = j / 2`. At `j = 2 * m` it
is g(0) = `al * be`. Past that it is g(2) = (al + 2 (F − al))(be + 2 (G − be)). -/
def trueMasked (m : ℕ) (r : Fin m → R) (x y : ℕ → R) (al be : R) (j : ℕ) : R :=
  if j < 2 * m then roundValue m r x y (j / 2) (if j % 2 = 0 then 0 else 2)
  else if j = 2 * m then al * be
  else (al + 2 * (extendAt m x r - al)) * (be + 2 * (extendAt m y r - be))

def quad (F0 F1 G0 G1 Z : R) : R := (F0 + Z * (F1 - F0)) * (G0 + Z * (G1 - G0))

theorem throughThree_quad {h : R} (h2 : 2 * h = 1) (F0 F1 G0 G1 Z : R) :
    throughThree h (quad F0 F1 G0 G1 0) (quad F0 F1 G0 G1 1) (quad F0 F1 G0 G1 2) Z = quad F0 F1 G0 G1 Z := by
  simp only [throughThree, quad, smul_eq_mul]
  linear_combination (Z * (Z - 2) * F1 * G1 + (F0 + Z * (F1 - F0)) * (G0 + Z * (G1 - G0))) * h2

theorem roundPoint_update {m : ℕ} (r : Fin m → R) {k : ℕ} (hk : k < m) (Z : R) (t : ℕ) :
    roundPoint m r k Z t = Function.update (roundPoint m r k 0 t) ⟨k, hk⟩ Z := by
  funext b
  by_cases hb : b = ⟨k, hk⟩
  · subst hb
    simp [roundPoint]
  · rw [Function.update_of_ne hb]
    have hb' : b.1 ≠ k := fun e => hb (Fin.ext e)
    simp [roundPoint, hb']

theorem bitWeight_update {m : ℕ} (q : Fin m → R) (k : Fin m) (Z : R) (s : ℕ) :
    bitWeight m (Function.update q k Z) s =
      (1 - Z) * bitWeight m (Function.update q k 0) s + Z * bitWeight m (Function.update q k 1) s := by
  simp only [bitWeight]
  rw [Fintype.prod_eq_mul_prod_compl k, Fintype.prod_eq_mul_prod_compl k (fun b => _),
    Fintype.prod_eq_mul_prod_compl k (fun b => if s.testBit b then Function.update q k 1 b else
      1 - Function.update q k 1 b)]
  have hc : ∀ w : R, (∏ b ∈ ({k}ᶜ : Finset (Fin m)), if s.testBit b then Function.update q k w b else
      1 - Function.update q k w b) = ∏ b ∈ ({k}ᶜ : Finset (Fin m)), if s.testBit b then q b else 1 - q b := by
    intro w
    refine Finset.prod_congr rfl fun b hb => ?_
    have hbk : b ≠ k := by simpa using hb
    rw [Function.update_of_ne hbk]
  rw [hc Z, hc 0, hc 1]
  simp only [Function.update_self]
  split_ifs <;> ring

theorem extendAt_update {m : ℕ} (v : ℕ → R) (q : Fin m → R) (k : Fin m) (Z : R) :
    extendAt m v (Function.update q k Z) =
      extendAt m v (Function.update q k 0) + Z * (extendAt m v (Function.update q k 1) -
        extendAt m v (Function.update q k 0)) := by
  simp only [extendAt, bitWeight_update q k Z, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem roundValue_quad (m : ℕ) (r : Fin m → R) (x y : ℕ → R) {k : ℕ} (hk : k < m) (Z : R) :
    roundValue m r x y k Z = ∑ t ∈ Finset.range (2 ^ (m - k - 1)),
      quad (extendAt m x (roundPoint m r k 0 t)) (extendAt m x (roundPoint m r k 1 t))
        (extendAt m y (roundPoint m r k 0 t)) (extendAt m y (roundPoint m r k 1 t)) Z := by
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [quad, roundPoint_update r hk Z t, roundPoint_update r hk 1 t, extendAt_update _ _ ⟨k, hk⟩ Z,
    extendAt_update y _ ⟨k, hk⟩ Z]
  have e0 : Function.update (roundPoint m r k 0 t) ⟨k, hk⟩ (0 : R) = roundPoint m r k 0 t := by
    rw [← roundPoint_update r hk 0 t]
  rw [e0]

theorem roundValue_three {h : R} (h2 : 2 * h = 1) (m : ℕ) (r : Fin m → R) (x y : ℕ → R) {k : ℕ} (hk : k < m)
    (Z : R) :
    throughThree h (roundValue m r x y k 0) (roundValue m r x y k 1) (roundValue m r x y k 2) Z =
      roundValue m r x y k Z := by
  rw [roundValue_quad m r x y hk 0, roundValue_quad m r x y hk 1, roundValue_quad m r x y hk 2,
    roundValue_quad m r x y hk Z, throughThree_sum]
  exact Finset.sum_congr rfl fun t _ => throughThree_quad h2 _ _ _ _ Z

def ptAt (m : ℕ) (r : Fin m → R) (k t : ℕ) : Fin m → R := fun b =>
  if b.1 < k then r b else if t.testBit (b.1 - k) then 1 else 0

def trueSum (m : ℕ) (r : Fin m → R) (x y : ℕ → R) (k : ℕ) : R :=
  ∑ t ∈ Finset.range (2 ^ (m - k)), extendAt m x (ptAt m r k t) * extendAt m y (ptAt m r k t)

theorem sum_range_two_mul {M : Type} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ t ∈ Finset.range (2 * N), f t = ∑ t ∈ Finset.range N, (f (2 * t) + f (2 * t + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

theorem ptAt_two_mul_add {m : ℕ} (r : Fin m → R) (k t e : ℕ) (he : e < 2) :
    ptAt m r k (2 * t + e) = roundPoint m r k (e : R) t := by
  funext b
  simp only [ptAt, roundPoint]
  by_cases h1 : b.1 < k
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : b.1 = k
    · have hm : (2 * t + e) % 2 = e := by omega
      rw [if_pos h2, h2, Nat.sub_self, Nat.testBit_zero, hm]
      interval_cases e <;> simp
    · rw [if_neg h2]
      have key : (2 * t + e).testBit (b.1 - k) = t.testBit (b.1 - k - 1) := by
        generalize hj : b.1 - k - 1 = j
        rw [show b.1 - k = j + 1 by omega, Nat.testBit_succ, show (2 * t + e) / 2 = t by omega]
      rw [key]

theorem roundValue_split (m : ℕ) (r : Fin m → R) (x y : ℕ → R) {k : ℕ} (hk : k < m) :
    roundValue m r x y k 0 + roundValue m r x y k 1 = trueSum m r x y k := by
  rw [trueSum, show 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) by rw [← pow_succ']; congr 1; omega, sum_range_two_mul,
    roundValue, roundValue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e0 := ptAt_two_mul_add r k t 0 (by norm_num)
  have e1 := ptAt_two_mul_add r k t 1 (by norm_num)
  rw [add_zero, Nat.cast_zero] at e0
  rw [Nat.cast_one] at e1
  rw [e0, e1]

theorem roundValue_at (m : ℕ) (r : Fin m → R) (x y : ℕ → R) {k : ℕ} (hk : k < m) :
    roundValue m r x y k (r ⟨k, hk⟩) = trueSum m r x y (k + 1) := by
  rw [roundValue, trueSum, show m - k - 1 = m - (k + 1) by omega]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : roundPoint m r k (r ⟨k, hk⟩) t = ptAt m r (k + 1) t := by
    funext b
    simp only [roundPoint, ptAt]
    by_cases h1 : b.1 < k
    · rw [if_pos h1, if_pos (by omega)]
    · by_cases h2 : b.1 = k
      · rw [if_neg h1, if_pos h2, if_pos (by omega)]
        exact congrArg r (Fin.ext h2.symm)
      · rw [if_neg h1, if_neg h2, if_neg (show ¬ b.1 < k + 1 by omega), show b.1 - k - 1 = b.1 - (k + 1) by omega]
  rw [e]

theorem trueSum_last (m : ℕ) (r : Fin m → R) (x y : ℕ → R) :
    trueSum m r x y m = extendAt m x r * extendAt m y r := by
  rw [trueSum, Nat.sub_self, pow_zero, Finset.sum_range_one]
  have e : ptAt m r m 0 = r := by
    funext b
    simp [ptAt, b.2]
  rw [e]

theorem extendAt_bits (m : ℕ) (v : ℕ → R) {t : ℕ} (ht : t < 2 ^ m) :
    extendAt m v (fun b => if t.testBit b.1 then (1 : R) else 0) = v t := by
  rw [extendAt, Finset.sum_eq_single t]
  · have h1 : bitWeight m (fun b => if t.testBit b.1 then (1 : R) else 0) t = 1 :=
      Finset.prod_eq_one fun b _ => by cases h : t.testBit b.1 <;> simp [h]
    rw [h1, one_smul]
  · intro s hs hst
    obtain ⟨i, hi⟩ : ∃ i, s.testBit i ≠ t.testBit i := by
      by_contra hall
      push Not at hall
      exact hst (Nat.eq_of_testBit_eq hall)
    have him : i < m := by
      by_contra hge
      push Not at hge
      have hs' := Finset.mem_range.1 hs
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hs' (Nat.pow_le_pow_right (by norm_num) hge)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) hge))] at hi
      exact hi rfl
    have h0 : bitWeight m (fun b => if t.testBit b.1 then (1 : R) else 0) s = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨i, him⟩) ?_
      simp only
      cases h1 : s.testBit i <;> cases h2 : t.testBit i <;> simp_all
    rw [h0, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.2 ht) h

theorem trueSum_zero (m : ℕ) (r : Fin m → R) (x y : ℕ → R) :
    trueSum m r x y 0 = ∑ s ∈ Finset.range (2 ^ m), x s * y s := by
  rw [trueSum, Nat.sub_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  have e : ptAt m r 0 t = fun b => if t.testBit b.1 then (1 : R) else 0 := by
    funext b
    simp [ptAt]
  rw [e, extendAt_bits m _ (Finset.mem_range.1 ht), extendAt_bits m _ (Finset.mem_range.1 ht)]

theorem trueMasked_even (m : ℕ) (r : Fin m → R) (x y : ℕ → R) (al be : R) {k : ℕ} (hk : k < m) :
    trueMasked m r x y al be (2 * k) = roundValue m r x y k 0 := by
  rw [trueMasked, if_pos (by omega), show 2 * k / 2 = k by omega, if_pos (by omega)]

theorem trueMasked_odd (m : ℕ) (r : Fin m → R) (x y : ℕ → R) (al be : R) {k : ℕ} (hk : k < m) :
    trueMasked m r x y al be (2 * k + 1) = roundValue m r x y k 2 := by
  rw [trueMasked, if_pos (by omega), show (2 * k + 1) / 2 = k by omega, if_neg (by omega)]

theorem honest_sumAfter {h : R} (h2 : 2 * h = 1) (m : ℕ) (r : Fin m → R) (x y : ℕ → R) (al be S0 : R)
    (hS : ∑ s ∈ Finset.range (2 ^ m), x s * y s = S0) (e : ℕ → R)
    (he : ∀ j < 2 * m, e j = trueMasked m r x y al be j) :
    ∀ k ≤ m, sumAfter h m r S0 e k = trueSum m r x y k
  | 0, _ => by rw [sumAfter, trueSum_zero, hS]
  | k + 1, hk => by
    have hk' : k < m := by omega
    simp only [sumAfter, dif_pos hk']
    rw [honest_sumAfter h2 m r x y al be S0 hS e he k (by omega), he (2 * k) (by omega),
      he (2 * k + 1) (by omega), trueMasked_even m r x y al be hk', trueMasked_odd m r x y al be hk',
      ← roundValue_split m r x y hk', add_sub_cancel_left, roundValue_three h2 m r x y hk',
      roundValue_at m r x y hk']

theorem honest_ends {h : R} (h2 : 2 * h = 1) (m : ℕ) (r : Fin m → R) (ζ : R) (x y : ℕ → R) (al be S0 : R)
    (hS : ∑ s ∈ Finset.range (2 ^ m), x s * y s = S0) (e : ℕ → R)
    (he : ∀ j < 2 * m + 2, e j = trueMasked m r x y al be j) :
    ends h m r ζ x y S0 e al be 0 * ends h m r ζ x y S0 e al be 1 = ends h m r ζ x y S0 e al be 2 := by
  have hS' := honest_sumAfter h2 m r x y al be S0 hS e (fun j hj => he j (by omega)) m le_rfl
  set F := extendAt m x r
  set G := extendAt m y r
  have q0 : e (2 * m) = quad al F be G 0 := by
    rw [he _ (by omega), trueMasked, if_neg (by omega), if_pos rfl, quad]
    ring
  have q2 : e (2 * m + 1) = quad al F be G 2 := by
    rw [he _ (by omega), trueMasked, if_neg (by omega), if_neg (by omega), quad]
  have q1 : trueSum m r x y m = quad al F be G 1 := by
    rw [trueSum_last, quad]
    ring
  simp only [ends, smul_eq_mul]
  rw [hS', q0, q1, q2, throughThree_quad h2, quad]

theorem roundValue_congr (m : ℕ) {r r' : Fin m → R} (x y : ℕ → R) {k : ℕ} (Z : R)
    (h : ∀ b : Fin m, b.1 < k → r b = r' b) : roundValue m r x y k Z = roundValue m r' x y k Z := by
  unfold roundValue
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : roundPoint m r k Z t = roundPoint m r' k Z t := by
    funext b
    simp only [roundPoint]
    split_ifs with hb
    · exact h b hb
    · rfl
    · rfl
    · rfl
  rw [e]

theorem trueMasked_congr (m : ℕ) {r r' : Fin m → R} (x y : ℕ → R) (al be : R) {j : ℕ}
    (h : ∀ b : Fin m, 2 * b.1 + 2 ≤ j → r b = r' b) : trueMasked m r x y al be j = trueMasked m r' x y al be j := by
  unfold trueMasked
  by_cases h1 : j < 2 * m
  · rw [if_pos h1, if_pos h1]
    exact roundValue_congr m x y _ fun b hb => h b (by omega)
  · rw [if_neg h1, if_neg h1]
    have e : r = r' := funext fun b => h b (by omega)
    rw [e]

end Values

section Hashed

variable {R : Type} [CommRing R]

/-- The first `n` masked values of an honest prover under hashed challenges, as in rules P1 and P2. In those rules, the
call that hashes the two masked values of round k gives the challenge r_k.

The value at `j` is `tm` at `j`, under the challenges that `rnd` draws from the masked values before it, minus `mask
j`. The challenge r_k reads the prefix of length `2 * k + 2`. `tm r j` is the `j`-th value that the chain masks under
the challenges `r`. -/
def hMasked {m : ℕ} (rnd : List R → R) (tm : (Fin m → R) → ℕ → R) (mask : ℕ → R) : ℕ → List R
  | 0 => []
  | n + 1 => hMasked rnd tm mask n ++ [tm (fun b => rnd ((hMasked rnd tm mask n).take (2 * b.1 + 2))) n - mask n]

/-- The challenges that `rnd` draws from the masked values `v`. Challenge `b` is `rnd` applied to the first `2 * b + 2`
values of `v`. -/
def chal {m : ℕ} (rnd : List R → R) (v : List R) : Fin m → R := fun b => rnd (v.take (2 * b.1 + 2))

theorem hMasked_length {m : ℕ} (rnd : List R → R) (tm : (Fin m → R) → ℕ → R) (mask : ℕ → R) :
    ∀ n, (hMasked rnd tm mask n).length = n
  | 0 => rfl
  | n + 1 => by simp [hMasked, hMasked_length rnd tm mask n]

theorem hMasked_prefix {m : ℕ} (rnd : List R → R) (tm : (Fin m → R) → ℕ → R) (mask : ℕ → R) (n : ℕ) :
    ∀ d, (hMasked rnd tm mask (n + d)).take n = hMasked rnd tm mask n
  | 0 => by rw [Nat.add_zero, List.take_of_length_le (by rw [hMasked_length])]
  | d + 1 => by
    rw [← Nat.add_assoc, hMasked, List.take_append_of_le_length (by rw [hMasked_length]; omega),
      hMasked_prefix rnd tm mask n d]

theorem hMasked_getD {m : ℕ} (rnd : List R → R) (tm : (Fin m → R) → ℕ → R) (mask : ℕ → R)
    (htm : ∀ j (r r' : Fin m → R), (∀ b : Fin m, 2 * b.1 + 2 ≤ j → r b = r' b) → tm r j = tm r' j) (n : ℕ) {j : ℕ}
    (hj : j < n) : (hMasked rnd tm mask n).getD j 0 = tm (chal rnd (hMasked rnd tm mask n)) j - mask j := by
  obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
  have hp := hMasked_prefix rnd tm mask (j + 1) d
  have e1 : (hMasked rnd tm mask (j + 1 + d)).getD j 0 = (hMasked rnd tm mask (j + 1)).getD j 0 := by
    rw [← hp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  rw [e1, hMasked, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hMasked_length]),
    hMasked_length, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  congr 1
  refine htm j _ _ fun b hb => ?_
  simp only [chal]
  congr 1
  have hq := hMasked_prefix rnd tm mask j (1 + d)
  rw [show j + (1 + d) = j + 1 + d by omega] at hq
  rw [← hq, List.take_take, min_eq_left (by omega)]

end Hashed

end Gyre.Async.Whole.Chain
