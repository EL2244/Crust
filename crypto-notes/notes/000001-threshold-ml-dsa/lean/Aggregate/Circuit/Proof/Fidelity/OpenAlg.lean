import Aggregate.Circuit.Statement.Fidelity.GadgetMeaning
import Aggregate.Inner.Statement.Opening

open Finset

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]

def after (ms : List (E × E × E)) (h : E) : E :=
  ms.foldl (fun h m => m.1 + m.2.2 * (h + m.2.1 + m.2.2 * m.2.1)) h

theorem after_add (ms : List (E × E × E)) (h a : E) :
    after ms (h + a) = after ms h + a * (ms.map (·.2.2)).prod := by
  induction ms generalizing h a with
  | nil => simp [after]
  | cons m ms ih =>
    have e : m.1 + m.2.2 * (h + a + m.2.1 + m.2.2 * m.2.1) =
        m.1 + m.2.2 * (h + m.2.1 + m.2.2 * m.2.1) + a * m.2.2 := by ring
    simp only [after, List.foldl_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [e, ih]; ring

def bindPt (low : ℕ) : List E → (ℕ → E) → ℕ → E
  | [], pt => pt
  | y :: ys, pt => bindPt low ys (Function.update pt (low + ys.length) y)

theorem bindPt_apply (low : ℕ) (ys : List E) (pt : ℕ → E) (b : ℕ) :
    bindPt low ys pt b = if low ≤ b ∧ b < low + ys.length then ys.reverse.getD (b - low) 0 else pt b := by
  induction ys generalizing pt with
  | nil => simp [bindPt]
  | cons y ys ih =>
    rw [bindPt, ih, List.reverse_cons, List.length_cons]
    by_cases h : low ≤ b ∧ b < low + ys.length
    · rw [if_pos h, if_pos (by omega), List.getD_append _ _ _ _ (by simp; omega)]
    · rw [if_neg h, Function.update_apply]
      by_cases e : b = low + ys.length
      · rw [if_pos e, if_pos (by omega), List.getD_append_right _ _ _ _ (by simp; omega)]
        simp [e]
      · rw [if_neg e, if_neg (by omega)]

theorem horner_sum (g u : E) (f : ℕ → E) (n : ℕ) :
    (List.range n).foldl (fun a j => g * a + f j) u =
      g ^ n * u + ∑ j ∈ range n, g ^ (n - 1 - j) * f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_add, mul_sum, ← mul_assoc, ← pow_succ', add_assoc]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [← mul_assoc, ← pow_succ', show n - 1 - j + 1 = n - j by omega]

theorem prod_split (n : ℕ) (r q c : ℕ → E) (h : ∀ b < n, r b * q b = 1 + r b) :
    ∏ b ∈ range n, (1 + r b + r b * c b) = (∏ b ∈ range n, r b) * ∏ b ∈ range n, (q b + c b) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun b hb => by rw [mul_add, h b (mem_range.1 hb)]

noncomputable def terms (cm : ℕ → K) (c : Code) (t q₀ : ℕ) (fld : ℕ → ℕ) (g : E) (q : ℕ → E) : E :=
  ∑ i ∈ range c.queries, g ^ (2 + t - 1 - (q₀ + i)) *
    ∏ b ∈ range c.n, (q b + algebraMap K E (cm (c.pos i (fld (q₀ + i)) >>> b)))

omit [Algebra (ZMod 2) K] in
theorem rowsTerm_split (cm : ℕ → K) (c : Code) (t q₀ : ℕ) (fld : ℕ → ℕ) (g : E) (r q : ℕ → E)
    (h : ∀ b < c.n, r b * q b = 1 + r b) :
    rowsTerm cm c t q₀ fld g r = (∏ b ∈ range c.n, r b) * terms cm c t q₀ fld g q := by
  rw [rowsTerm, terms, mul_sum]
  exact sum_congr rfl fun i _ => by rw [prod_split _ r q _ h]; ring

omit [Algebra (ZMod 2) K] in
theorem set_sum (cm : ℕ → K) (R : Run E) (t q₀ : ℕ) (fld : ℕ → ℕ) (g u i : E) (q : ℕ → E)
    (ht : q₀ + R.code.queries ≤ t) :
    g ^ (2 + (t - (q₀ + R.code.queries))) * (List.range R.code.queries).foldl (fun a j => g * a +
      (∏ b ∈ range R.code.n, (q b + algebraMap K E (cm (R.code.pos j (fld (q₀ + j)) >>> b))) +
        i * R.y (R.code.pos j (fld (q₀ + j))))) u =
      g ^ (2 + (t - q₀)) * u + terms cm R.code t q₀ fld g q + i * rowsClaim R t q₀ fld g := by
  rw [horner_sum, mul_add, ← mul_assoc, ← pow_add, terms, rowsClaim, mul_sum, mul_sum,
    show 2 + (t - (q₀ + R.code.queries)) + R.code.queries = 2 + (t - q₀) by omega, add_assoc,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [← mul_assoc, ← pow_add, show 2 + (t - (q₀ + R.code.queries)) + (R.code.queries - 1 - j) =
    2 + t - 1 - (q₀ + j) by omega]
  ring

theorem twisted_from (two : (2 : E) = 0) (g x : ℕ → E) (n : ℕ) (a : E) (ξ : ℕ → E) (h0 : ξ 0 = 1)
    (hξ : ∀ i < n, ξ (i + 1) = ξ i * g i ^ 2 ^ i) :
    (List.range n).reverse.foldl (fun acc i => g i * acc ^ 2 + x i) a =
      ξ n * a ^ 2 ^ n + ∑ i ∈ range n, ξ i * x i ^ 2 ^ i := by
  have : CharP E 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two
  induction n generalizing a with
  | zero => simp [h0]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih _ fun i hi => hξ i (by omega), sum_range_succ, hξ n (by omega),
      add_pow_char_pow, mul_pow, ← pow_mul, ← pow_succ']
    ring

theorem twisted_xi (two : (2 : E) = 0) (g x : ℕ → E) :
    twisted 32 g x = ∑ i ∈ range 64, xi (g 0, g 1) i * x i ^ 2 ^ i := by
  rw [twisted, twisted_from two (fun i => g (i / 32)) x 63 (x 63) (xi (g 0, g 1)) rfl,
    sum_range_succ _ 63, add_comm]
  intro i hi
  rw [xi]
  split_ifs with h
  · rw [Nat.div_eq_of_lt h]
  · rw [show i / 32 = 1 by omega]

theorem target_claim (two : (2 : E) = 0) (β : Module.Basis (Fin 64) (ZMod 2) K) (g : ℕ → E)
    (s : Fin 64 → E) (tab : ℕ → Fin 64 → K) (ht : ∀ i < 64, ∀ z, tab i z ^ 2 ^ i = β z) :
    twisted 32 g (fun i => ∑ z, s z * algebraMap K E (tab i z)) = ringClaim β (g 0, g 1) s := by
  have : CharP E 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two
  rw [twisted_xi two, ringClaim]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_pow_char_pow]
  congr 1
  exact sum_congr rfl fun z _ => by rw [mul_pow, ← map_pow, ht i (mem_range.1 hi), mul_comm]

theorem last_equation (two : (2 : E) = 0) (ms0 ms1 ms2 : List (E × E × E))
    (h0 h1 zj v0 v1 g0 g1 gv x top w0 w1 Y0 YA YG YB T0 TA TG TB e0 e1 a0 a1 a2 P0 P1 P2 : E)
    (hx : top * x = 1 + top) (p0 : (ms0.map (·.2.2)).prod * P1 = P0)
    (p1 : (ms1.map (·.2.2)).prod * P2 = P1 * top) (p2 : (ms2.map (·.2.2)).prod = P2)
    (ha0 : a0 = Y0 + g0 * v0 + gv * x * (T0 + g0 * e0))
    (ha1 : a1 = YA + YG + g1 * v1 + gv * (x * TA + TG + g1 * e1)) (ha2 : a2 = YB + gv * TB)
    (hf : (w0 * (1 + top) + w1 * zj * top) * gv =
      after ms2 (after ms1 (after ms0 (h0 + a0) + (a1 + zj * h1)) + a2)) :
    ((1 + top) * (w0 + P0 * T0 + g0 * (P0 * e0) + P1 * TA) + top * (zj * w1 + P1 * TG) +
      g1 * (P1 * top * e1) + P2 * TB) * gv =
      after ms2 (after ms1 (after ms0 (h0 + Y0 + g0 * v0) + zj * h1 + YA + YG + g1 * v1) + YB) := by
  have e0' : h0 + a0 = h0 + Y0 + g0 * v0 + gv * x * (T0 + g0 * e0) := by rw [ha0]; ring
  rw [e0', after_add ms0] at hf
  set A := after ms0 (h0 + Y0 + g0 * v0)
  have e1' : A + gv * x * (T0 + g0 * e0) * (ms0.map (·.2.2)).prod + (a1 + zj * h1) =
      A + zj * h1 + YA + YG + g1 * v1 + (gv * x * (T0 + g0 * e0) * (ms0.map (·.2.2)).prod +
        gv * (x * TA + TG + g1 * e1)) := by rw [ha1]; ring
  rw [e1', after_add ms1] at hf
  set B := after ms1 (A + zj * h1 + YA + YG + g1 * v1)
  rw [ha2, show ∀ u : E, B + u + (YB + gv * TB) = B + YB + (u + gv * TB) from fun u => by ring,
    after_add ms2, p2] at hf
  generalize after ms2 (B + YB) = C at hf ⊢
  generalize (ms0.map (·.2.2)).prod = q0 at *
  generalize (ms1.map (·.2.2)).prod = q1 at *
  subst p0
  linear_combination hf + (gv * x * (T0 + g0 * e0) * q0 + gv * (x * TA + TG + g1 * e1)) * p1 +
    (gv * (T0 + g0 * e0) * q0 * P1 + gv * TA * P1) * hx +
    (gv * (1 + top) * ((T0 + g0 * e0) * q0 * P1 + TA * P1) + gv * top * P1 * (TG + g1 * e1) +
      gv * TB * P2) * two

end Aggregate.Iop.Fidelity.Opening
