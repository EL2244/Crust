import Target.ShuffleEnd
import Target.ThinTable
/-! Small cells, with sizes from a table of thresholds. -/
namespace MlDsa.Target
open Skel Skel.Dist Classical
open Problems (unifT)
open FinSum (FinT univ card)
variable {T A I : Type} [FinT T] [FinT A] [FinT I] [Nonempty A] [Nonempty I] [Ranked T] [Ranked A] [Ranked I] {r : Nat} [NeZero r]

theorem add5 {x y y' a b c d d' t t' e : Rat} (h : x ≤ y + (a + b + c + d)) (hy : y ≤ y' + t) (hd : d ≤ d') (ht : t ≤ t')
    (he : a + b + c + d' + t' ≤ e) : x ≤ y' + e := by grind
theorem band_iff {a j : Nat} (h : j ≤ a) (x : Nat) : (x < a - j ∨ a - j + (2 * j + 1) ≤ x) ↔ (x < a - j ∨ a + j < x) := by omega
theorem cells_near {N B a S K L R w P q : Nat} {c β ρ ε : Rat} {τ : Nat → Nat} (hN : total T = N) (hB : total (A × I) = B)
    (hr : r = a + a / S) (hτ : Steps (binomial L a) τ (a - a / S) (2 * (a / S) + 1) P)
    (num : a ≤ L ∧ 8 ≤ S ∧ 5 * K * S ^ 2 ≤ a ∧ N ≤ B * (a - a / S) ∧ N + B * (2 * (a / S)) ≤ q ∧ 0 < c ∧ w < B * r ∧
      ((B * (2 * (a / S)) : Nat) : Rat) ≤ β * (B * r - w : Nat) ∧ ((q + B * r : Nat) : Rat) / (2 * (B * r : Nat)) ≤ ρ ∧
      (N : Rat) * N / (2 * (B * L : Nat)) + B * (2 / 2 ^ K) + N * β ^ (w + 1) + q * (ρ ^ R / c + (B * r : Nat) * c) / 4 +
        B * (2 / 2 ^ K + 2 * (2 * (a / S) + 1 : Nat) / 2 ^ P) ≤ ε) {f : (T → A) → Rat} (hf : Test f) :
    (unifT (T → A)).E f ≤ ((drawn (T := T) (C := A × I) (r := r) R w (fromTable τ (a - a / S) (2 * (a / S) + 1) P)).map regroup).E
      (fun m => if ∀ k v, m.2 v = some k ↔ m.1 k = v then f fun k => (m.1 k).1 else 0) + ε := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := num
  subst hN hB
  have e := explicit_near (T := T) (C := A × I) (R := R) hr n1 n2 n3 n4 n5 n6 n7 n8 (g := fun F => f fun k => (F k).1) fun _ => hf _
  rw [Th.push Classical.ofNonempty] at e
  have p0 : ∀ n : Nat, (0 : Rat) ≤ 2 * n / 2 ^ P := fun n =>
    div_nonneg' (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))
  have t := card_total (A × I) ▸ drawn_close (T := T) (C := A × I) (r := r) (Rat.add_nonneg (E_nonneg _ fun _ => ind_nonneg _) (p0 _)) (table_close hτ) R w
    (fun m => if ∀ k v, m.2 v = some k ↔ m.1 k = v then f fun k => (m.1 k).1.1 else 0)
    fun m => by dsimp only; split; exact hf _; exact ⟨Rat.le_refl, by decide⟩
  refine add5 e (Rat.le_trans t (Rat.add_le_add_right.2 (le_of_eq' ?_))) ?_ ?_ n10
  · rw [E_map]
    refine E_congr _ fun m => ?_
    have z : (∀ k v, m.2 v = some k ↔ m.1 k = v) ↔ ∀ k v, (regroup m).2 v = some k ↔ (regroup m).1 k = v :=
      ⟨fun h k v => (h k _).trans ⟨fun e => by simp only [regroup, e], fun e => by rw [← e]; rfl⟩,
        fun h k v => (h k (v.1.1, v.1.2, v.2)).trans ⟨fun e => by
          have e' : ((m.1 k).1.1, (m.1 k).1.2, (m.1 k).2) = (v.1.1, v.1.2, v.2) := e
          simp only [Prod.mk.injEq] at e'
          exact Prod.ext (Prod.ext e'.1 e'.2.1) e'.2.2, fun e => by rw [← e]; rfl⟩⟩
    by_cases h : ∀ k v, m.2 v = some k ↔ m.1 k = v
    · rw [if_pos h, if_pos (z.1 h)]; rfl
    · rw [if_neg h, if_neg fun y => h (z.2 y)]
  · have v := pow_le_pow_left (div_nonneg' Rat.natCast_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) n9 R
    exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left
      (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_right v (inv_nonneg' (Rat.le_of_lt n6)))) Rat.natCast_nonneg) (by decide +kernel)
  · refine Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (Rat.le_trans (le_of_eq' ?_) (binomial_tail n1 n2 n3))) Rat.natCast_nonneg
    exact E_congr _ fun x => congrArg ind (decide_eq_decide.2 (band_iff (Nat.div_le_self a S) x))
end MlDsa.Target
