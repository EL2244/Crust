import Ml87.Glaze.Centred.Game.Statement.Relation
import Ml87.Glaze.Centred.Game.Proof.Premises.Shells
-- A copy of `Glaze.Centred.Game.Proof.Argument.LiftTools` at the constants of ML-DSA-87.
/-! # The laws as values in any ring, balanced digits and crude bounds -/
noncomputable section
namespace Glaze.Game.Argument
open Finset Classical JointTest

/-! ## The laws on numbered entries -/
section
variable {S S' : Type} [CommRing S] [CommRing S'] (v : ℕ → S)
def dig (n m : ℕ) : S := ∑ k ∈ range m, 9 ^ k * v (n + k)
def dir (t : ℕ) : S := ∑ k ∈ range 4, 9 ^ k * v (272 * k + t)
def endOf (e : ℕ → ℤ) : S := ∑ t ∈ range 31, e t * v (1696 + t) + ∑ u ∈ range 32, e (31 + u) * v (1760 + u)
def keyAt (t : Fin 256) : S := if t.val < 128 then v (1104 + t) else if t.val = 128 then 0 else -v (1104 + (256 - t))
def len : S := ∑ t ∈ range 257, v (1792 + t) ^ 2
def base (b : Bool) : ℕ := if b then 1728 else 1696
/-- The value of a law at the entries `v`. -/
def value (ρ : Row) (c : Chal) (O : Fin 257 → Fin 257 → ℤ) (δ δ' : ZMod 32) (lam : Fin 4 → S) (o : S) (ℓ : Fin 4 → S) : Law → S
  | .kappa t => v (1104 + t) - if t = 0 then dig v 1232 5 else dig v (1234 + 3 * t) 3
  | .norm => ∑ t ∈ range 257, dir v t ^ 2 + dig v 1632 8 + reach 8 - 4101 ^ 2
  | .one b => ∑ t ∈ range 32, v (base b + t) - 1
  | .index b => ∑ t ∈ range 32, ((t : ZMod 32) - if b then δ' else δ).val * v (base b + t) - v (if b then 1089 else 1088)
  | .split => ∑ u ∈ range 32, v (1760 + u) - v 1727
  | .ends false => v 2049 - endOf v lowEnd - dig v 1640 4 - reach 4
  | .ends true => endOf v highEnd - v 2049 - dig v 1644 4 - reach 4
  | .product t => v (1792 + t) - polyMul (keyAt v) (fun k => c k) t
  | .pad => v 2048 - dig v 1648 6 - reach 6
  | .room false => ρ.b ^ 2 - len v - dig v 1654 6 - reach 6
  | .room true => 2 * v 2048 - (ρ.b ^ 2 - len v) - dig v 1660 6 - reach 6
  | .rotate t => v (2064 + t) - ∑ i : Fin 257, O t i * dir v i
  | .cut => ∑ t ∈ range 257, v (1792 + t) * v (2064 + t) - 9 ^ 6 * v 2321 - dig v 1674 6
  | .quotient => v 2321 - dig v 1666 8
  | .score => o - v 1090 + ρ.half + ρ.m₀ * v 2049 * v 2321 - dig v 1680 10 - 99514690 * v 1690
  | .link j => v (1091 + j) + lam j * v 1090 - ℓ j

variable (φ : S →+* S')
theorem map_dig (n m : ℕ) : φ (dig v n m) = dig (fun n => φ (v n)) n m := by
  simp only [dig, map_sum, map_mul, map_pow, map_ofNat]
theorem map_dir (t : ℕ) : φ (dir v t) = dir (fun n => φ (v n)) t := by
  simp only [dir, map_sum, map_mul, map_pow, map_ofNat]
theorem map_key (t : Fin 256) : φ (keyAt v t) = keyAt (fun n => φ (v n)) t := by
  simp only [keyAt, apply_ite φ, map_zero, map_neg]
theorem map_polyMul (a c : Fin 256 → S) (t) : φ (polyMul a c t) = polyMul (fun k => φ (a k)) (fun k => φ (c k)) t := by
  simp only [polyMul, map_sum, map_mul, apply_ite φ, map_neg]
theorem map_value (ρ c O δ δ' lam o ℓ) (l : Law) : φ (value v ρ c O δ δ' lam o ℓ l) =
    value (fun n => φ (v n)) ρ c O δ δ' (fun j => φ (lam j)) (φ o) (fun j => φ (ℓ j)) l := by
  rcases l with _ | _ | _ | _ | _ | (_ | _) | _ | _ | (_ | _) | _ | _ | _ | _ | _ <;>
    simp only [value, endOf, len, map_sub, map_add, map_mul, map_pow, map_sum, map_dig, map_dir, map_key, map_polyMul, apply_ite φ,
      map_natCast, map_intCast, map_ofNat, map_one]
end

theorem form_eq (ρ : Row) (s : Shown) (l : Law) : l.form ρ s = value entry ρ s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1
    (fun j => .C (s.2.2.2.2.2.2.1 j)) (.C s.2.2.2.2.2.2.2.1) (fun j => .C (s.2.2.2.2.2.2.2.2.1 j)) l := by
  rcases l with _ | _ | _ | _ | _ | (_ | _) | _ | _ | (_ | _) | _ | _ | _ | _ | _ <;> rfl
variable {Γ : Setting}
theorem eval_form (s : FullClaim Γ) (w : Spot → Score) (l : Law) : MvPolynomial.eval w (l.form (Γ.row s.size) s.shown) =
    value (fun n => w (spot n)) (Γ.row s.size) s.c s.w.rounded s.w.shift s.w.shift' s.lam s.o s.link l := by
  rw [form_eq, map_value]
  simp only [entry, MvPolynomial.eval_X, MvPolynomial.eval_C, FullClaim.shown]

/-! ## Places and rules -/
theorem number_spot {n : ℕ} (h : n < 2336) : (spot n).number = n := by
  simp only [spot, Spot.number, Fin.val_ofNat]; omega
theorem row_spot {n : ℕ} (h : n < 2336) : (spot n).1.val = n / 16 := by
  simp only [spot, Fin.val_ofNat]; omega
theorem spot_number (c : Spot) : spot c.number = c := by
  obtain ⟨r, k⟩ := c
  simp only [spot, Spot.number, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat]; omega
/-- The rules on numbered entries. -/
structure Rules {S : Type} [CommRing S] (v : ℕ → S) : Prop where
  digit : ∀ n, n < 1088 ∨ 1232 ≤ n ∧ n < 1696 → v n * (v n ^ 2 - 1) * (v n ^ 2 - 4) * (v n ^ 2 - 9) * (v n ^ 2 - 16) = 0
  bit : ∀ n, 1696 ≤ n → n < 1760 → v n * (v n - 1) = 0
  off : ∀ u < 32, v (1760 + u) * (1 - v (1728 + u)) = 0
theorem rules_iff (w : Spot → Score) : (∀ r c, rule r (fun r' => w (r', c)) = 0) ↔ Rules fun n => w (spot n) := by
  have back (r : Fin 146) (c : Fin 16) (h : r.val = 110 ∨ r.val = 111) : (r - 2, c) = spot (1728 + (Spot.number (r, c) - 1760)) := by
    have : (r - 2).val = r.val - 2 := by rcases h with h | h <;> simp [Fin.sub_def, h]
    simp only [spot, Spot.number, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat, this]; omega
  constructor
  · intro h
    refine ⟨fun n hn => ?_, fun n a b => ?_, fun u hu => ?_⟩
    · have := h (spot n).1 (spot n).2
      rwa [rule, if_pos (by rw [row_spot (by omega)]; omega)] at this
    · have := h (spot n).1 (spot n).2
      rwa [rule, if_neg (by rw [row_spot (by omega)]; omega), if_pos (by rw [row_spot (by omega)]; omega)] at this
    · have := h (spot (1760 + u)).1 (spot (1760 + u)).2
      have e : (spot (1760 + u)).1.val = 110 ∨ (spot (1760 + u)).1.val = 111 := by rw [row_spot (by omega)]; omega
      rwa [rule, if_neg (by omega), if_neg (by omega), if_pos e, back _ _ e, Prod.mk.eta, number_spot (by omega),
        Nat.add_sub_cancel_left] at this
  · intro h r c
    have e : Spot.number (r, c) = 16 * r.val + c.val := rfl
    unfold rule
    split_ifs with a b d
    · simpa only [spot_number] using h.digit (Spot.number (r, c)) (by omega)
    · simpa only [spot_number] using h.bit (Spot.number (r, c)) (by omega) (by omega)
    · have := h.off (Spot.number (r, c) - 1760) (by omega)
      rwa [← back r c d, Nat.add_sub_cancel' (by omega), spot_number] at this
    · rfl

/-! ## Balanced digits -/
theorem reach_succ (m : ℕ) : (2 * reach m + 1 : ℤ) = 9 ^ m := by
  have : 9 ^ m % 2 = 1 := by rw [Nat.pow_mod]; simp
  have : 2 * reach m + 1 = 9 ^ m := by unfold reach; generalize 9 ^ m = a at *; omega
  exact_mod_cast this
theorem abs_sum_le {d : ℕ → ℤ} {m : ℕ} (h : ∀ k < m, |d k| ≤ 4) : |∑ k ∈ range m, 9 ^ k * d k| ≤ reach m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := ih fun k hk => h k (by omega)
    have b : |9 ^ m * d m| ≤ 9 ^ m * 4 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 9 ^ m)]; exact mul_le_mul_of_nonneg_left (h m (by omega)) (by positivity)
    have c := reach_succ m; have e := reach_succ (m + 1)
    rw [sum_range_succ]; rw [pow_succ] at e
    linarith [abs_add_le (∑ k ∈ range m, 9 ^ k * d k) (9 ^ m * d m)]
theorem abs_digit_le (m k : ℕ) (x : ℤ) : |digit m k x| ≤ 4 := by
  unfold digit; rw [abs_le]; omega
theorem sum_digit {m : ℕ} {x : ℤ} (h : |x| ≤ reach m) : ∑ k ∈ range m, 9 ^ k * digit m k x = x := by
  have key (y : ℤ) (n : ℕ) : ∑ k ∈ range n, 9 ^ k * (y / 9 ^ k % 9 - 4) = y - 9 ^ n * (y / 9 ^ n) - reach n := by
    induction n with
    | zero => simp [reach]
    | succ n ih =>
      have c := reach_succ n; have e := reach_succ (n + 1)
      rw [pow_succ] at e
      rw [sum_range_succ, ih, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity), Int.emod_def]
      have : (reach (n + 1) : ℤ) = reach n + 9 ^ n * 4 := by linarith
      rw [this]; ring
  have c := reach_succ m
  rw [abs_le] at h
  simp only [digit, key, Int.ediv_eq_zero_of_lt (a := x + reach m) (b := 9 ^ m) (by omega) (by omega)]
  ring

/-! ## Bounds -/
theorem b_mem (ρ : Row) : 0 ≤ ρ.b ∧ ρ.b < 2 ^ 16 := by
  have l := Real.log_two_gt_d9
  have m : (702 * ρ.bt : ℝ) ≤ 100000 * ρ.m₀ := by exact_mod_cast (by unfold Row.m₀; omega : 702 * ρ.bt ≤ 100000 * ρ.m₀)
  have t : (0 : ℝ) ≤ ρ.bt := by positivity
  refine ⟨Int.floor_nonneg.2 (by unfold Row.scale; positivity), Int.floor_lt.2 ?_⟩
  rw [Row.scale]
  rcases ρ.m₀.eq_zero_or_pos with h | h
  · rw [h]; norm_num
  · have : (0 : ℝ) < ρ.m₀ := by exact_mod_cast h
    rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
    push_cast; nlinarith
theorem ends_mem {s : ℕ} (h : s < 63) : (0 ≤ lowEnd s ∧ lowEnd s ≤ 25600) ∧ 0 ≤ highEnd s ∧ highEnd s ≤ 25600 := by
  have top {s : ℕ} (h : s ≤ 63) : endAt s ≤ 25 := by
    refine le_trans ?_ Prem.ends_mem.2
    induction h using Nat.decreasingInduction with
    | self => rfl
    | of_succ k hk ih => exact (Prem.endAt_lt hk).le.trans ih
  have a := top h.le; have b := top (s := s + 1) h
  have c := (Prem.end_spec s).1; have d := (Prem.end_spec (s + 1)).1
  exact ⟨⟨Int.floor_nonneg.2 (by positivity), Int.floor_le_iff.2 (by push_cast; linarith)⟩, Int.ceil_nonneg (by positivity),
    Int.ceil_le.2 (by push_cast; linarith)⟩
theorem abs_polyMul_le {κ : Fin 128 → ℤ} (h : Short κ) {c : Chal} (hc : ∀ k, |c k| ≤ 1) (t) :
    |polyMul (selfAdjoint κ) c t| ≤ 122344 := by
  have a (u : Fin 256) : |selfAdjoint κ u| ≤ 364 + if u = 0 then 29160 else 0 := by
    unfold selfAdjoint
    split_ifs with x y z y y
    · exact (h _).trans (by split_ifs <;> norm_num)
    · exact (h _).trans (by rw [if_neg fun e => y (Fin.ext (by simpa using congrArg Fin.val e))]; norm_num)
    · norm_num
    · norm_num
    · rw [abs_neg]; exact (h _).trans (by split_ifs <;> norm_num)
    · rw [abs_neg]; exact (h _).trans (by rw [if_neg fun e => by have := congrArg Fin.val e; simp at this; omega]; norm_num)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun e => 364 + if e = t then 29160 else 0) fun e _ => ?_).trans ?_)
  · have := a (t - e)
    simp only [sub_eq_zero, @eq_comm _ t] at this
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hc e)).trans ?_
    split_ifs at this ⊢ <;> simpa only [abs_neg]
  · rw [sum_add_distrib, sum_ite_eq']; simp
theorem sqrt_eq {R x : ℤ} (h : 0 ≤ x) (a : x ^ 2 ≤ R) (b : R ≤ x ^ 2 + 2 * x) : R.sqrt = x := by
  lift x to ℕ using h
  lift R to ℕ using (sq_nonneg _).trans a
  rw [Int.sqrt_natCast, Nat.cast_inj]
  exact (Nat.eq_sqrt'.2 ⟨by exact_mod_cast a, by zify; nlinarith⟩).symm
theorem sqrt_mem {R : ℤ} (h : 0 ≤ R) : 0 ≤ R.sqrt ∧ R.sqrt ^ 2 ≤ R ∧ R ≤ R.sqrt ^ 2 + 2 * R.sqrt := by
  lift R to ℕ using h
  rw [Int.sqrt_natCast]
  have a := Nat.sqrt_le' R; have b := Nat.lt_succ_sqrt' R
  refine ⟨by positivity, by exact_mod_cast a, ?_⟩
  zify at b; nlinarith

end Glaze.Game.Argument
