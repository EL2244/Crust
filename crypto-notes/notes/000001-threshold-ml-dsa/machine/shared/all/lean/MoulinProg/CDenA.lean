import MoulinProg.LPolyB
import MoulinProg.LFft
/-! Products of differences of roots of unity and of consecutive numbers. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open MM Fields Lean.Grind Classical
attribute [local instance] Semiring.natCast
section
variable {F : Type} [Lean.Grind.Field F]
theorem dn_top (x : Nat → F) (n : Nat) : lp_mp x n n = 1 := by
  induction n with
  | zero => rw [lp_mp, if_pos rfl]
  | succ n ih => rw [lp_mp, if_neg (by omega), Nat.add_sub_cancel, ih, lp_mp_zero x n (n + 1) (by omega)]; grind
theorem dn_all {x : Nat → F} {n : Nat} (h0 : 0 < n) (hd : Distinct x (List.range n)) (h1 : ∀ j, j < n → x j ^ n = 1) (z : F) :
    lprod (List.range n) (fun j => z - x j) = z ^ n - 1 := by
  have s : ∀ y, lprod (List.range n) (fun j => y - x j) = lsum (List.range n) (fun r => lp_mp x n r * y ^ r) + y ^ n := fun y => by
    rw [← lp_mp_sum, lsum_range_succ, dn_top]; grind
  have e := (IsPoly.of_coeffs n (lp_mp x n)).eq_of_pts ((IsPoly.const 0 (-1 : F)).mono h0) hd (by simp) (fun i hi => by
    have a := s (x i)
    rw [lprod_eq_zero hi (by grind), h1 i (List.mem_range.1 hi)] at a
    show lsum (List.range n) (fun r => lp_mp x n r * x i ^ r) = -1
    grind) z
  rw [s, show lsum (List.range n) (fun r => lp_mp x n r * z ^ r) = -1 from e]; grind
theorem dn_roots {x : Nat → F} {n k : Nat} (hk : k < n) (hd : Distinct x (List.range n)) (h1 : ∀ j, j < n → x j ^ n = 1) :
    lp_off n k (fun j => x k - x j) * x k = (n : F) := by
  have nz : ∀ j, j < n → x j ≠ 0 := fun j hj e => by
    have a := h1 j hj
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Semiring.pow_succ, e] at a; grind
  obtain ⟨b, ab⟩ : ∃ b, x k * b = 1 := ⟨_, Lean.Grind.Field.mul_inv_cancel (nz k hk)⟩
  have bn : b ^ n = 1 := by have := mul_pw (x k) b n; rw [ab, one_pw, h1 k hk] at this; grind
  have B : ∀ z, lsum (List.range n) (fun r => b * b ^ r * z ^ r) = b * lsum (List.range n) fun r => (b * z) ^ r := fun z => by
    rw [← lsum_mul_left]; exact lsum_congr fun r _ => by rw [mul_pw]; grind
  have d2 : Distinct (fun j => if j = k then 0 else x j) (List.range n) := Distinct.of_inj List.nodup_range fun i hi j hj e => by
    by_cases c : i = k <;> by_cases c' : j = k
    · omega
    · simp only [if_pos c, if_neg c'] at e; exact absurd e.symm (nz j (List.mem_range.1 hj))
    · simp only [if_pos c', if_neg c] at e; exact absurd e (nz i (List.mem_range.1 hi))
    · simp only [if_neg c', if_neg c] at e; exact hd.inj i hi j hj e
  have same : ∀ z, z ≠ x k → (lp_off n k fun j => z - x j) = lsum (List.range n) (fun r => b * b ^ r * z ^ r) := fun z hz => by
    have a := dn_all (by omega) hd h1 z
    have g := geom (b * z) n
    rw [lp_off_root hk] at a
    rw [mul_pw, bn] at g
    rw [B]
    have : z - x k ≠ 0 := by grind
    generalize lp_off n k (fun j => z - x j) = A at *
    generalize lsum (List.range n) (fun r => (b * z) ^ r) = S at *
    generalize z ^ n = Z at *
    have e : (z - x k) * (A - b * S) = 0 := by grind
    rcases Field.of_mul_eq_zero e with e | e <;> grind
  have e := (lp_off_isPoly hk x).eq_of_pts (IsPoly.of_coeffs n fun r => b * b ^ r) d2 (by simp) (fun i hi => same _ (by
    by_cases c : i = k
    · simp only [if_pos c]; exact (nz k hk).symm
    · simp only [if_neg c]; exact fun e => c (hd.inj i hi k (List.mem_range.2 hk) e))) (x k)
  rw [show (lp_off n k fun j => x k - x j) = _ from e, B, show b * x k = 1 by grind, lsum_congr (g := fun _ => 1) fun r _ => one_pw r, lsum_one]
  grind
end
theorem dn_den {pt : Nat → FP} {n k : Nat} (hd : Distinct pt (List.range n)) (hk : k < n) :
    den pt (List.range n) k = (lp_off n k fun j => pt k - pt j)⁻¹ ∧ lp_off n k (fun j => pt k - pt j) ≠ 0 := by
  have i := lp_off_inv (n := n) (k := k) (f := fun j => pt k - pt j) fun j hj e z =>
    e (hd.inj j (List.mem_range.2 hj) k (List.mem_range.2 hk) (by grind))
  refine ⟨?_, i.1⟩
  rw [i.2, den, lp_lprod_filter', lp_off]
  exact lprod_congr fun j _ => by by_cases e : j = k <;> simp [e]
/-- k! -/
def dn_fac : Nat → FP
  | 0 => 1
  | k + 1 => dn_fac k * nat (k + 1)
theorem dn_succ (a : Nat) : (nat (a + 1) : FP) = nat a + 1 := by rw [nat_add, nat_one]
theorem dn_low (k : Nat) : lprod (List.range k) (fun j => (nat k : FP) - nat j) = dn_fac k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, lprod_cons, lprod_map, lprod_congr (g := fun j => (nat k : FP) - nat j) fun j _ => by
      show (nat (k + 1) : FP) - nat (j + 1) = _
      rw [dn_succ, dn_succ]; grind, ih, dn_fac, show (nat 0 : FP) = 0 from rfl]
    grind
theorem dn_shift (e k : Nat) : lprod (List.range k) (fun t => (nat (e + 1 + 1 + t) : FP)) * nat (e + 1) =
    lprod (List.range k) (fun t => (nat (e + 1 + t) : FP)) * nat (e + 1 + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lp_lprod_range_succ, lp_lprod_range_succ, show e + 1 + (k + 1) = e + 1 + 1 + k by omega]; grind
theorem dn_ints (k m : Nat) : lp_off (k + 1 + m) k (fun j => (nat k : FP) - nat j) =
    if m % 2 = 1 then 0 - dn_fac k * dn_fac m else dn_fac k * dn_fac m := by
  induction m with
  | zero =>
    rw [Nat.add_zero, lp_off_succ, if_pos rfl, if_neg (by decide), lp_off, lprod_congr (g := fun j => (nat k : FP) - nat j) fun j hj =>
      if_neg (by have := List.mem_range.1 hj; omega), dn_low, dn_fac]
  | succ m ih =>
    rw [← Nat.add_assoc, lp_off_succ, ih, if_neg (show ¬ k + 1 + m = k by omega), dn_fac, show k + 1 + m = k + (m + 1) by omega, nat_add k]
    by_cases c : m % 2 = 1
    · rw [if_pos c, if_neg (by omega)]; grind
    · rw [if_neg c, if_pos (by omega)]; grind
end Threshold.JPf
