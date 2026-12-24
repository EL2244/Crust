import Sylvanite.Spec.Ntt
import Sylvanite.Spec.Lemmas.Eqns.Spec.Ntt
/-! Butterfly layers on sequences over a commutative ring. -/
namespace Sylvanite.Impl.NttMath
open Finset
variable {R : Type} [CommRing R]

/-- The constant of node k of the tree of factors X^m - nd k. -/
def nd (T : ℕ → R) (k : ℕ) : R := if k % 2 = 0 then T (k / 2) else -T (k / 2)

theorem nd_even (T : ℕ → R) (k) : nd T (2 * k) = T k := by simp [nd]
theorem nd_odd (T : ℕ → R) (k) : nd T (2 * k + 1) = -T k := by
  have : (2 * k + 1) / 2 = k := by omega
  simp [nd, this]
theorem nd_sq (T : ℕ → R) (k) : nd T k ^ 2 = T (k / 2) ^ 2 := by unfold nd; split_ifs <;> ring

def Tree (T : ℕ → R) (N : ℕ) : Prop := ∀ k, 1 ≤ k → k < N → T k ^ 2 = nd T k

theorem nd_pow {T : ℕ → R} {N} (t : Tree T N) (j k i : ℕ) (hk : 1 ≤ k) (hi : i < 2 ^ j)
    (h : 2 ^ j * k + i < 2 * N) : nd T (2 ^ j * k + i) ^ 2 ^ j = nd T k := by
  induction j generalizing i with
  | zero => obtain rfl : i = 0 := by omega
            simp
  | succ j ih =>
    have e : (2 ^ (j + 1) * k + i) / 2 = 2 ^ j * k + i / 2 := by rw [pow_succ, mul_right_comm]; omega
    have hp : 1 ≤ 2 ^ j * k := Nat.mul_pos (by positivity) hk
    rw [pow_succ' 2 j, pow_mul, ← pow_succ', nd_sq, e, t _ (by omega) (by omega),
      ih _ (by rw [pow_succ] at hi; omega) (by omega)]

/-- Block b, of m coefficients, of lane l of w, evaluated at x. -/
def blk (a : ℕ → R) (w l m b : ℕ) (x : R) : R := ∑ j ∈ range m, a ((m * b + j) * w + l) * x ^ j

/-- One forward layer: nb blocks of 2h entries. -/
def Fwd (tw : ℕ → R) (nb h : ℕ) (a a' : ℕ → R) : Prop := ∀ b < nb, ∀ j < h,
  a' (2 * h * b + j) = a (2 * h * b + j) + tw b * a (2 * h * b + h + j) ∧
  a' (2 * h * b + h + j) = a (2 * h * b + j) - tw b * a (2 * h * b + h + j)

/-- One inverse layer. -/
def Inv (tw : ℕ → R) (nb h : ℕ) (a a' : ℕ → R) : Prop := ∀ b < nb, ∀ j < h,
  a' (2 * h * b + j) = a (2 * h * b + j) + a (2 * h * b + h + j) ∧
  a' (2 * h * b + h + j) = tw b * (a (2 * h * b + j) - a (2 * h * b + h + j))

theorem blk_two (a : ℕ → R) (w l m b) (x : R) : blk a w l (2 * m) b x =
    ∑ j ∈ range m, (a (2 * (m * w) * b + (j * w + l)) + x ^ m * a (2 * (m * w) * b + m * w + (j * w + l))) * x ^ j := by
  rw [blk, two_mul m, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show ((m + m) * b + j) * w + l = 2 * (m * w) * b + (j * w + l) by ring,
    show ((m + m) * b + (m + j)) * w + l = 2 * (m * w) * b + m * w + (j * w + l) by ring]
  ring

theorem blk_even (a : ℕ → R) (w l m b) (x : R) : blk a w l m (2 * b) x =
    ∑ j ∈ range m, a (2 * (m * w) * b + (j * w + l)) * x ^ j :=
  sum_congr rfl fun j _ => by congr 2; ring

theorem blk_odd (a : ℕ → R) (w l m b) (x : R) : blk a w l m (2 * b + 1) x =
    ∑ j ∈ range m, a (2 * (m * w) * b + m * w + (j * w + l)) * x ^ j :=
  sum_congr rfl fun j _ => by congr 2; ring

theorem lane_lt {j m l w : ℕ} (hj : j < m) (hl : l < w) : j * w + l < m * w := by nlinarith

/-- Every block is the remainder of P modulo X^m - nd (k0 nb + b), seen through evaluation. -/
def Good (T : ℕ → R) (k0 : ℕ) (P : R → R) (a : ℕ → R) (w l nb m : ℕ) : Prop :=
  ∀ b < nb, ∀ x, x ^ m = nd T (k0 * nb + b) → blk a w l m b x = P x

theorem Good.step {T : ℕ → R} {N k0 P a a' w l nb m} (t : Tree T N) (hl : l < w) (h0 : 1 ≤ k0)
    (hN : (k0 + 1) * nb ≤ N) (g : Good T k0 P a w l nb (2 * m))
    (f : Fwd (fun b => T (k0 * nb + b)) nb (m * w) a a') : Good T k0 P a' w l (2 * nb) m := by
  intro c hc x hx
  have hb : c / 2 < nb := by omega
  have hs : x ^ (2 * m) = nd T (k0 * nb + c / 2) := by
    rw [mul_comm 2 m, pow_mul, hx, nd_sq, show (k0 * (2 * nb) + c) / 2 = k0 * nb + c / 2 by
      rw [mul_left_comm]; omega]
    exact t _ (le_add_right (Nat.mul_pos h0 (by omega))) (by nlinarith)
  rw [← g _ hb x hs, blk_two]
  obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' c
  · rw [show k0 * (2 * nb) + 2 * b = 2 * (k0 * nb + b) by ring, nd_even] at hx
    rw [show 2 * b / 2 = b by omega] at hb ⊢
    rw [blk_even]
    exact sum_congr rfl fun j hj => by rw [(f b hb _ (lane_lt (mem_range.1 hj) hl)).1, hx]
  · rw [show k0 * (2 * nb) + (2 * b + 1) = 2 * (k0 * nb + b) + 1 by ring, nd_odd] at hx
    rw [show (2 * b + 1) / 2 = b by omega] at hb ⊢
    rw [blk_odd]
    exact sum_congr rfl fun j hj => by rw [(f b hb _ (lane_lt (mem_range.1 hj) hl)).2, hx]; ring

theorem Good.start (T : ℕ → R) (k0) (a : ℕ → R) (w l m) :
    Good T k0 (fun x => ∑ j ∈ range m, a (j * w + l) * x ^ j) a w l 1 m := by
  intro b hb x _
  obtain rfl : b = 0 := by omega
  simp [blk]

theorem Good.done {T : ℕ → R} {k0 P a w l n} (g : Good T k0 P a w l n 1) {i} (hi : i < n) :
    a (i * w + l) = P (nd T (k0 * n + i)) := by
  simpa [blk] using g i hi _ (pow_one _)

/-- Every block of m coefficients interpolates m times the values v at its m points. -/
def Back (T : ℕ → R) (N : ℕ) (v a : ℕ → R) (w l nb m : ℕ) : Prop :=
  ∀ b < nb, ∀ i < m, blk a w l m b (nd T (N + (m * b + i))) = m * v ((m * b + i) * w + l)

theorem Back.start (T : ℕ → R) (N) (a : ℕ → R) (w l) : Back T N a a w l N 1 := by
  intro b _ i hi
  obtain rfl : i = 0 := by omega
  simp [blk]

theorem Back.step {T U : ℕ → R} {N v a a' w l nb j} (t : Tree T N) (hl : l < w)
    (hN : N = 2 ^ j * (2 * nb)) (hU : ∀ k < N, U k * T k = 1) (g : Back T N v a w l (2 * nb) (2 ^ j))
    (f : Inv (fun b => U (nb + b)) nb (2 ^ j * w) a a') : Back T N v a' w l nb (2 * 2 ^ j) := by
  intro b hb i hi
  have hp : 0 < 2 ^ j := by positivity
  have hu := hU (nb + b) (by nlinarith)
  rw [blk_two]
  by_cases c : i < 2 ^ j
  · have e : 2 * 2 ^ j * b + i = 2 ^ j * (2 * b) + i := by ring
    have hx := nd_pow t j (2 * (nb + b)) i (by omega) c (by nlinarith)
    rw [nd_even, show 2 ^ j * (2 * (nb + b)) + i = N + (2 ^ j * (2 * b) + i) by rw [hN]; ring] at hx
    have := g (2 * b) (by omega) i c
    rw [blk_even] at this
    rw [e, hx, Nat.cast_mul, mul_assoc ((2 : ℕ) : R), ← this, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨f1, f2⟩ := f b hb _ (lane_lt (mem_range.1 hk) hl)
    rw [f1, f2, ← mul_assoc (T _), mul_comm (T _), hu]; push_cast; ring
  · obtain ⟨i, rfl⟩ : ∃ i', i = 2 ^ j + i' := ⟨i - 2 ^ j, by omega⟩
    have c : i < 2 ^ j := by omega
    have e : 2 * 2 ^ j * b + (2 ^ j + i) = 2 ^ j * (2 * b + 1) + i := by ring
    have hx := nd_pow t j (2 * (nb + b) + 1) i (by omega) c (by nlinarith)
    rw [nd_odd, show 2 ^ j * (2 * (nb + b) + 1) + i = N + (2 ^ j * (2 * b + 1) + i) by rw [hN]; ring] at hx
    have := g (2 * b + 1) (by omega) i c
    rw [blk_odd] at this
    rw [e, hx, Nat.cast_mul, mul_assoc ((2 : ℕ) : R), ← this, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨f1, f2⟩ := f b hb _ (lane_lt (mem_range.1 hk) hl)
    rw [f1, f2, neg_mul, ← mul_assoc (T _), mul_comm (T _), hu]; push_cast; ring

theorem Back.congr {T : ℕ → R} {N v a a' w l nb m} (hl : l < w) (g : Back T N v a w l nb m)
    (h : ∀ t < nb * m * w, a' t = a t) : Back T N v a' w l nb m := by
  intro b hb i hi
  rw [← g b hb i hi]
  refine sum_congr rfl fun k hk => ?_
  rw [h _ (lane_lt (by have := mem_range.1 hk; nlinarith) hl)]

theorem brv_succ {n k : ℕ} (h : k < 2 ^ n) : brv (n + 1) k = 2 * brv n k := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ n ih => rw [brv, ih (by rw [pow_succ] at h; omega), brv]; ring

theorem brv_add {n s k : ℕ} (hs : s < n) (h : k < 2 ^ s) : brv n (2 ^ s + k) = brv n k + 2 ^ (n - 1 - s) := by
  induction s generalizing n k with
  | zero =>
    obtain rfl : k = 0 := by omega
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [brv, add_comm]
  | succ s ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ] at h
    rw [brv, brv, show (2 ^ (s + 1) + k) / 2 = 2 ^ s + k / 2 by rw [pow_succ]; omega,
      show (2 ^ (s + 1) + k) % 2 = k % 2 by rw [pow_succ]; omega, ih (by omega) (by omega),
      show n + 1 - 1 - (s + 1) = n - 1 - s by omega]
    ring

theorem brv_zero (n) : brv n 0 = 0 := by induction n <;> simp_all [brv]

theorem tree_roots {n : ℕ} {ψ : R} (h : ψ ^ 2 ^ n = -1) : Tree (fun k => ψ ^ brv n k) (2 ^ n) := by
  intro k h1 h2
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by rcases n with _ | n <;> omega⟩
  have h3 : k / 2 < 2 ^ n := by rw [pow_succ] at h2; omega
  simp only [nd]
  rw [brv_succ h3, brv, ← pow_mul]
  split_ifs with c
  · rw [c]; congr 1; ring
  · rw [show k % 2 = 1 by omega, add_mul, pow_add, one_mul, ← pow_succ, h, mul_comm _ 2]; ring

theorem nd_roots {n i : ℕ} {ψ : R} (h : ψ ^ 2 ^ n = -1) (hi : i < 2 ^ n) :
    nd (fun k => ψ ^ brv n k) (2 ^ n + i) = nttPoint n ψ i := by
  rcases n with _ | n
  · obtain rfl : i = 0 := by omega
    simp only [pow_zero, pow_one] at h
    simp [nd, nttPoint, brv, h]
  have h3 : i / 2 < 2 ^ n := by rw [pow_succ] at hi; omega
  simp only [nd, nttPoint]
  rw [show (2 ^ (n + 1) + i) / 2 = 2 ^ n + i / 2 by rw [pow_succ]; omega,
    show (2 ^ (n + 1) + i) % 2 = i % 2 by rw [pow_succ]; omega, brv_add (by omega) h3, brv_succ h3, brv]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
  split_ifs with c
  · rw [c]; congr 1; ring
  · rw [show i % 2 = 1 by omega, mul_add, one_mul, ← pow_succ', add_assoc, pow_add ψ (2 ^ _), h]; ring

end Sylvanite.Impl.NttMath
