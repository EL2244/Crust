import Complete.Ball
import Complete.Places
/-! The chance that an entry of c t₀ is too large. -/
namespace MlDsa.Complete
open Skel Skel.Dist Orc Signer Signer.Spec Classical

def Spills (t₀ : Nat → Int) (b : Bytes) : Prop := ∃ n, n < 1024 ∧ xmax < (times (chal b) t₀ n).natAbs
def base : Rat := 3426 / 3425
def bend : Rat := 8044 / (10000 * 2 ^ 24)
/-- x and y bound 2^64 times base^a and base^(-a) from above, for n values of a in turn. -/
def scan : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, a, x, y => (x + y) * (10000 * 2 ^ 24) ≤ 2 ^ 65 * (10000 * 2 ^ 24 + 8044 * a ^ 2) &&
    scan n (a + 1) (x * 3426 / 3425 + 1) (y * 3425 / 3426 + 1)
theorem round_up (x p d : Nat) (h : 0 < d) : (x : Rat) * p ≤ ((x * p / d + 1 : Nat) : Rat) * d := by
  rw [← Rat.natCast_mul, ← Rat.natCast_mul, Rat.natCast_le_natCast, Nat.mul_comm _ d]
  exact Nat.le_of_lt (Nat.lt_mul_div_succ _ h)
theorem scan_ok (n a x y : Nat) (hx : base ^ a * 18446744073709551616 ≤ x) (hy : (base ^ a)⁻¹ * 18446744073709551616 ≤ y) (h : scan n a x y = true)
    (k : Nat) (hk : k < n) : (base ^ (a + k) + (base ^ (a + k))⁻¹) / 2 ≤ 1 + bend * ((a + k) ^ 2 : Nat) := by
  induction n generalizing a x y k with
  | zero => cases hk
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    cases k with
    | zero =>
      have c := Rat.natCast_le_natCast.2 (of_decide_eq_true h.1)
      rw [Nat.add_zero, bend]
      generalize a ^ 2 = s at c ⊢
      simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat] at c
      generalize (base ^ a)⁻¹ = v at *
      generalize base ^ a = w at *
      grind
    | succ k =>
      have c := round_up x 3426 3425 (by decide)
      have d := round_up y 3425 3426 (by decide)
      rw [show a + (k + 1) = a + 1 + k by omega]
      refine ih (a + 1) _ _ ?_ ?_ h.2 k (by omega)
      · rw [Rat.pow_succ]
        simp only [Rat.natCast_ofNat] at c
        generalize base ^ a = w at *
        rw [base]; grind
      · rw [Rat.pow_succ, Rat.inv_mul_rev, show base⁻¹ = 3425 / 3426 by decide +kernel]
        simp only [Rat.natCast_ofNat] at d
        generalize (base ^ a)⁻¹ = w at *
        grind
theorem cosh_nat (a : Nat) (h : a < 4097) : (base ^ a + (base ^ a)⁻¹) / 2 ≤ 1 + bend * (a ^ 2 : Nat) := by
  have k := scan_ok 4097 0 (2 ^ 64) (2 ^ 64) (by decide +kernel) (by decide +kernel) (by decide +kernel) a h
  rwa [Nat.zero_add] at k
theorem spill_end : 1024 * (((base ^ 95232)⁻¹ * 2) * most (bend * rowCap) 39) ≤ spill := by decide +kernel
theorem one_le_base : 1 ≤ base := by decide +kernel
theorem bend_nonneg : 0 ≤ bend := by decide +kernel
attribute [local irreducible] base bend chal met places octets most
theorem base_pos : 0 < base := by have := one_le_base; grind
theorem cosh_le {x : Int} (h : x.natAbs ≤ 4096) : (base ^ x + base ^ (-x)) / 2 ≤ 1 + bend * ((x ^ 2 : Int) : Rat) := by
  have k := cosh_nat x.natAbs (by omega)
  rw [← Rat.intCast_natCast, Int.natCast_pow, abs_square] at k
  rcases Int.natAbs_eq x with e | e
  · rw [Rat.zpow_neg]; conv => lhs; rw [e]
    exact k
  · rw [Rat.add_comm]; conv => lhs; rw [e, Int.neg_neg, Rat.zpow_neg]
    exact k
theorem two_sided {y : Nat} {x : Int} (h : y ≤ x.natAbs) : ind (decide (xmax < y)) ≤ (base ^ 95232)⁻¹ * (base ^ x + base ^ (-x)) := by
  have a := Rat.zpow_nonneg (n := x) (Rat.le_of_lt base_pos)
  have b := Rat.zpow_nonneg (n := -x) (Rat.le_of_lt base_pos)
  have p : 0 < base ^ 95232 := Rat.pow_pos base_pos
  have i := inv_nonneg' (Rat.le_of_lt p)
  by_cases c : xmax < y
  · have g := pow_le_pow_right one_le_base (show 95232 ≤ x.natAbs by unfold xmax at c; omega)
    have : base ^ x.natAbs ≤ base ^ x + base ^ (-x) := by
      rw [← Rat.zpow_natCast]
      rcases Int.natAbs_eq x with e | e
      · rw [← e]; grind
      · rw [show (x.natAbs : Int) = -x by omega]; grind
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans g this) i
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt p), ← ind_true, ← decide_eq_true c] at this
  · rw [decide_eq_false c]; exact Rat.mul_nonneg i (Rat.add_nonneg a b)
theorem prod_map {α β : Type} (f : β → Rat) (g : α → β) (l : List α) : prod f (l.map g) = prod (fun a => f (g a)) l := List.foldr_map
theorem entry_le {t₀ : Nat → Int} (ht : Small t₀) {n : Nat} (hn : n < 1024) :
    (octets 256).E (fun b => ind (decide (xmax < (times (chal b) t₀ n).natAbs))) ≤ ((base ^ 95232)⁻¹ * 2) * most (bend * rowCap) 39 := by
  have l : ∀ r, (met r t₀ n).length ≤ 64 := fun r => Nat.le_trans (length_met r t₀ n) (by omega)
  have ne := Rat.ne_of_gt base_pos
  have i := inv_nonneg' (Rat.le_of_lt (Rat.pow_pos (n := 95232) base_pos))
  generalize ha : Problems.polys t₀ (n / 256) = a
  have small : ∀ k : Int, (a.f k).natAbs ≤ 4096 := ha ▸ met_le ht.1 hn
  let f := fun p : Nat => bend * (((a.f ((n % 256 : Nat) - p)) ^ 2 : Int) : Rat)
  have f0 : ∀ p, 0 ≤ f p := fun p => Rat.mul_nonneg bend_nonneg (Rat.intCast_nonneg.2 (by rw [← abs_square]; exact Int.pow_nonneg (by omega)))
  have fm : lsum (List.range 256) f ≤ bend * rowCap := by
    rw [lsum_mul_left, (rotate a (fun x => ((x ^ 2 : Int) : Rat)) (fun x => congrArg _ (by grind)) _).2, ← ha, row_squares]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (ht.2.2 _ (by omega))) bend_nonneg
  refine Rat.le_trans (E_mono _ fun b => two_sided (x := dot (fun t => t < 64 && bit b t) (met (b.drop 8) t₀ n))
    (by rw [dot_cut _ (l _)]; exact times_dot b t₀ n)) ?_
  rw [show 256 = 8 + 248 from rfl, split_signs 248 fun σ r => (base ^ 95232)⁻¹ * (base ^ dot σ (met r t₀ n) + base ^ (-dot σ (met r t₀ n)))]
  have one : ∀ r, (octets 8).E (fun s => (base ^ 95232)⁻¹ * (base ^ dot (fun t => t < 64 && bit s t) (met r t₀ n) +
      base ^ (-dot (fun t => t < 64 && bit s t) (met r t₀ n)))) ≤ ((base ^ 95232)⁻¹ * 2) * prod (fun p => 1 + f p) (places r 217 []) := fun r => by
    simp only [dot_cut _ (l r)]
    rw [E_mul_left, E_add, law_dot _ (l r) (base ^ ·), law_dot _ (l r) fun x => base ^ (-x),
      grow_dot (g := (base ^ ·)) (Rat.zpow_zero _) (Rat.zpow_add ne) _ _ (l r),
      grow_dot (g := fun x => base ^ (-x)) (Rat.zpow_zero _) (fun x y => by rw [Int.neg_add, Rat.zpow_add ne]) _ _ (l r), Rat.mul_assoc]
    refine Rat.mul_le_mul_of_nonneg_left ?_ i
    have k : prod (fun x : Int => (base ^ x + base ^ (-x)) / 2) (met r t₀ n) ≤ prod (fun p => 1 + f p) (places r 217 []) := by
      unfold met
      rw [prod_map, ha]
      exact prod_le (fun p => div_nonneg' (Rat.add_nonneg (Rat.zpow_nonneg (Rat.le_of_lt base_pos)) (Rat.zpow_nonneg (Rat.le_of_lt base_pos)))
        (by decide +kernel)) (fun p => cosh_le (small _)) _
    simp only [Int.neg_neg, Rat.add_comm (base ^ (-_ : Int))]
    generalize prod _ (met r t₀ n) = x at k ⊢
    grind
  refine Rat.le_trans (E_mono _ one) ?_
  rw [E_mul_left]
  refine Rat.mul_le_mul_of_nonneg_left ?_ (Rat.mul_nonneg i (by decide +kernel))
  unfold octets
  exact mean_places f0 fm 248 39 (by omega)
theorem spills_le {t₀ : Nat → Int} (ht : Small t₀) : (octets 256).Pr (fun b => decide (Spills t₀ b)) ≤ spill := by
  refine Rat.le_trans (E_le_lsum_of_cover _ (List.range 1024) (h := fun n b => ind (decide (xmax < (times (chal b) t₀ n).natAbs))) fun b _ => ?_)
    (Rat.le_trans (lsum_le fun n hn => entry_le ht (List.mem_range.1 hn)) ?_)
  · dsimp only
    by_cases c : Spills t₀ b
    · obtain ⟨n, hn, x⟩ := id c
      rw [decide_eq_true c, ← decide_eq_true x]
      exact le_lsum_of_mem (f := fun n => ind (decide (xmax < (times (chal b) t₀ n).natAbs))) (fun _ _ => ind_nonneg _) (List.mem_range.2 hn)
    · rw [decide_eq_false c]; exact lsum_nonneg fun _ _ => ind_nonneg _
  · rw [lsum_const, List.length_range]; exact spill_end
end MlDsa.Complete
