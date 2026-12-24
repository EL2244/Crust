import Graupel.Filter.Proof.Corr
import Graupel.Filter.Proof.Cycle
/-! # The chance that a coefficient of c c* passes 12 -/
namespace Graupel.Filter
open Finset Common.Challenge
set_option linter.constructorNameAsVariable false

abbrev Five := ℕ × ℕ × ℕ × ℕ × ℕ
def radix : ℕ := 2 ^ 406
attribute [local irreducible] ball radix
def edge : Five := (1, 1, radix ^ 100, radix ^ 101, radix ^ 99)
def expo : SignType → SignType → ℕ := mat (0, 0, 100, 101, 99)
theorem mat_edge (a b) : mat edge a b = radix ^ expo a b := by cases a <;> cases b <;> first | exact (pow_zero _).symm | rfl
theorem expo_eq (a b : SignType) : (expo a b : ℤ) = 100 * ((a : ℤ) * a) + a * b := by cases a <;> cases b <;> rfl
/-- The sum over all signs, for cycles of length 2 ^ m. -/
def total (m : ℕ) : ℕ := ((sq5^[m] edge).1 + 2 * (sq5^[m] edge).2.2.2.2) ^ 2 ^ (8 - m)

/-! ## The sum, modulo a power of the radix -/
def forceN {β : Type} (x : ℕ) (k : ℕ → β) : β := match x with | 0 => k 0 | n + 1 => k (n + 1)
theorem forceN_eq {β : Type} (x : ℕ) (k : ℕ → β) : forceN x k = k x := by cases x <;> rfl
def squares {β : Type} (M : ℕ) (k : Five → β) : ℕ → Five → β
  | 0, e => k e
  | n + 1, e => forceN ((sq5 e).1 % M) fun a => forceN ((sq5 e).2.1 % M) fun b => forceN ((sq5 e).2.2.1 % M) fun c =>
      forceN ((sq5 e).2.2.2.1 % M) fun d => forceN ((sq5 e).2.2.2.2 % M) fun f => squares M k n (a, b, c, d, f)
def powers {β : Type} (M : ℕ) (k : ℕ → β) : ℕ → ℕ → β
  | 0, x => forceN (x % M) k
  | n + 1, x => forceN (x * x % M) (powers M k n)
theorem powers_eq {β : Type} (M) (k : ℕ → β) : ∀ n x, powers M k n x = k (x ^ 2 ^ n % M)
  | 0, x => by simp [powers, forceN_eq]
  | n + 1, x => by rw [powers, forceN_eq, powers_eq M k n, ← Nat.pow_mod, ← sq, ← pow_mul, pow_succ']
def cast5 (M : ℕ) (e : Five) : ZMod M × ZMod M × ZMod M × ZMod M × ZMod M := (e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2)
theorem cast5_sq (M e) : cast5 M (sq5 e) = sq5 (cast5 M e) := by simp [cast5, sq5]
theorem squares_eq {β : Type} (M) (k : Five → β) (hk : ∀ e e', cast5 M e = cast5 M e' → k e = k e') :
    ∀ n e e', cast5 M e = cast5 M e' → squares M k n e = k (sq5^[n] e')
  | 0, _, _, h => hk _ _ h
  | n + 1, e, e', h => by
    simp only [squares, forceN_eq]
    exact squares_eq M k hk n _ _ (by rw [cast5_sq, ← h, ← cast5_sq]; simp [cast5])
def tail (x : ℕ) : ℕ := ∑ j ∈ range 99 with j ≤ 36 ∨ 62 ≤ j, x / radix ^ (4851 + j) % radix
def small (m : ℕ) : Bool := forceN (radix ^ 4950) fun M => squares M (fun e => powers M (fun x => decide (10 ^ 5 * tail x ≤
  6 * (Nat.descFactorial 256 49 / Nat.factorial 49 * 2 ^ 49))) (8 - m) (e.1 + 2 * e.2.2.2.2)) m edge
theorem smalls : ∀ m < 7, small (m + 2) = true := by decide +kernel
theorem tail_le {m} (h : 2 ≤ m) (h' : m ≤ 8) : 10 ^ 5 * tail (total m % radix ^ 4950) ≤ 6 * #(ball 49) := by
  have := smalls (m - 2) (by omega)
  rw [Nat.sub_add_cancel h, small, forceN_eq, squares_eq _ _ (fun e e' u => ?_) m edge edge rfl, powers_eq] at this
  · rw [card_ball, Nat.choose_eq_descFactorial_div_factorial]; exact of_decide_eq_true this
  · rw [powers_eq, powers_eq]
    simp only [cast5, Prod.mk.injEq] at u
    rw [(ZMod.natCast_eq_natCast_iff' ((e.1 + 2 * e.2.2.2.2) ^ 2 ^ (8 - m)) ((e'.1 + 2 * e'.2.2.2.2) ^ 2 ^ (8 - m)) _).1
      (by push_cast; rw [u.1, u.2.2.2.2])]

/-! ## Places along the cycles -/
section
variable {g n m u : ℕ} (len : n + 1 = 2 ^ m) (all : g * (n + 1) = 256) (odd : Odd u)
def place (g u : ℕ) {n : ℕ} (p : Fin g × Fin (n + 1)) : Fin 256 := Fin.ofNat 256 (p.1 + p.2 * (g * u))
/-- The signs read along the cycles. -/
def along (g u : ℕ) {n : ℕ} (x : Fin 256 → SignType) (r : Fin g) (t : Fin (n + 1)) : SignType :=
  (-1) ^ ((r.val + t.val * (g * u)) / 256) * x (place g u (r, t))
def power' {g n : ℕ} (d : Fin g → Fin (n + 1) → SignType) : ℕ :=
  ∑ r, (∑ t : Fin n, expo (d r t.castSucc) (d r t.succ) + expo (d r (Fin.last n)) (-d r 0))
include len all odd
theorem place_bij : Function.Bijective (place g u (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun ⟨r, t⟩ ⟨r', t'⟩ h => ?_, by simp [all]⟩
  have e : r.val + t * (g * u) ≡ r' + t' * (g * u) [MOD g * (n + 1)] := all ▸ congrArg Fin.val h
  have e1 : r = r' := Fin.ext (Nat.ModEq.eq_of_lt_of_lt (by
    have := e.of_mul_right (n + 1)
    rwa [mul_left_comm, mul_left_comm t'.val, Nat.ModEq, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at this) r.2 r'.2)
  subst e1
  have e2 := Nat.ModEq.add_left_cancel' _ e
  rw [mul_left_comm, mul_left_comm t'.val] at e2
  have co : Nat.Coprime (n + 1) u := len ▸ (Nat.coprime_two_left.2 odd).pow_left m
  exact congrArg _ (Fin.ext (((e2.mul_left_cancel' r.pos.ne').cancel_right_of_coprime co).eq_of_lt_of_lt t.2 t'.2))
theorem along_bij : Function.Bijective (along g u (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => funext fun i => ?_, by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm (n + 1), all]⟩
  obtain ⟨⟨r, t⟩, rfl⟩ := (place_bij len all odd).2 i
  have := congrFun (congrFun h r) t
  exact mul_left_cancel₀ (pow_ne_zero _ (by decide)) this
theorem power_eq (x : Fin 256 → SignType) : (power' (along g u (n := n) x) : ℤ) =
    100 * ∑ i, (x i : ℤ) * x i + corr (fun i => x i) (g * u) := by
  let c : Fin 256 → ℤ := fun i => x i
  have cast (r t) : (along g u (n := n) x r t : ℤ) = ext c (r + t * (g * u)) := by simp [along, ext, place, c]
  have sq (N) : ext c N * ext c N = c (Fin.ofNat 256 N) * c (Fin.ofNat 256 N) := by
    rw [ext, mul_mul_mul_comm, ← mul_pow]; simp
  rw [corr, mul_sum, ← sum_add_distrib, ← (place_bij len all odd).sum_comp, Fintype.sum_prod_type, power', Nat.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_sum]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    rw [expo_eq, cast, cast, sq, place, ext_pair c, Fin.val_succ, Fin.val_castSucc, add_mul, one_mul, add_assoc]
  · have := ext_add c r u
    rw [odd.neg_one_pow, ← all, show r.val + g * (n + 1) * u = r + n * (g * u) + g * u by ring] at this
    rw [expo_eq, SignType.coe_neg, cast, cast, sq, place, ext_pair c, Fin.val_last, this]; simp [c]
theorem sum_along : ∑ x : Fin 256 → SignType, radix ^ power' (along g u (n := n) x) =
    ((sq5^[m] edge).1 + 2 * (sq5^[m] edge).2.2.2.2) ^ g := by
  rw [(along_bij len all odd).sum_comp fun d => radix ^ power' d, ← cycle_sum edge len, Fintype.sum_pow]
  simp only [power', ← prod_pow_eq_pow_sum, pow_add, mat_edge]
end
theorem coefficient_tail {k : ℕ} (h0 : 1 ≤ k) (h1 : k ≤ 127) : 10 ^ 5 * #{c ∈ ball 49 | 12 < |corr c k|} ≤ 6 * #(ball 49) := by
  obtain ⟨a, u, odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := k) (by omega)
  have a6 : a ≤ 6 := by
    by_contra h
    have := Nat.pow_le_pow_right two_pos (show 7 ≤ a by omega)
    have := Nat.mul_le_mul this odd.pos
    omega
  have len : 2 ^ (8 - a) - 1 + 1 = 2 ^ (8 - a) := Nat.sub_add_cancel Nat.one_le_two_pow
  have all : 2 ^ a * (2 ^ (8 - a) - 1 + 1) = 256 := by rw [len, ← pow_add, show a + (8 - a) = 8 by omega]; rfl
  refine le_trans (Nat.mul_le_mul_left _ ?_) (tail_le (m := 8 - a) (by omega) (by omega))
  rw [total, show 8 - (8 - a) = a by omega, ← sum_along len all odd, tail]
  have room : #(univ : Finset (Fin 256 → SignType)) < radix := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]; decide +kernel
  rw [sum_congr rfl fun j hj => digit_count _ _ room (by have := mem_range.1 (mem_filter.1 hj).1; omega), ← card_biUnion
    fun _ _ _ _ ne => disjoint_filter.2 fun _ _ e e' => ne (by omega)]
  refine card_le_card_of_injOn (fun c i => SignType.sign (c i)) (fun c hc => ?_) fun c hc c' hc' e => funext fun i => ?_
  · rw [mem_coe, mem_filter] at hc
    have big := hc.2
    replace hc := hc.1
    have back : (fun i => ((SignType.sign (c i) : SignType) : ℤ)) = c := funext fun i => by
      rcases (mem_ball.1 hc).1 i with h | h | h <;> simp [h]
    have e := power_eq len all odd fun i => SignType.sign (c i)
    rw [back] at e
    simp only [fun i => congrFun back i, sum_sq hc] at e
    have b := abs_le.1 (abs_corr hc (2 ^ a * u))
    rw [lt_abs] at big
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe, mem_filter, mem_range, mem_univ, true_and]
    exact ⟨(corr c (2 ^ a * u) + 49).toNat, ⟨by omega, by omega⟩, by omega⟩
  · have := congrFun e i
    rw [mem_coe, mem_filter] at hc hc'
    rcases (mem_ball.1 hc.1).1 i with h | h | h <;>
      rcases (mem_ball.1 hc'.1).1 i with h' | h' | h' <;> simp [h, h'] at this ⊢
end Graupel.Filter
