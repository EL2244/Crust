import Graupel.Proof.BindWitCount
import Graupel.Proof.BindWitLists
import Graupel.Proof.TwoBindLists
import Graupel.Reshare.Witness.ZeroRowsSpec
open Graupel.Proof Graupel.Proof.Bind
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Polynomial Graupel.Reshare.Range Graupel.Proof.Bind
open Common (each)
open scoped ENNReal

theorem small_zero {m B : ℕ} (hm : m ∣ Q) (hB : B ≤ m) {y : RQ} (hs : Bind.Small B (m * y)) : (m : RQ) * y = 0 := by
  obtain ⟨u, rfl⟩ := ringElement_surjective y
  obtain ⟨v, hv, he⟩ := Bind.small_iff.1 hs
  rw [← he, show v = 0 from funext fun k => ?_, red_zero]
  rw [← Int.cast_natCast (R := RQ) m, ← red_smul, ringElement_eq_iff] at he
  have h := (Int.natCast_dvd_natCast.2 hm).trans ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (he k))
  rw [Pi.smul_apply, smul_eq_mul] at h
  exact Int.eq_zero_of_abs_lt_dvd ((dvd_sub_right (dvd_mul_right _ _)).1 h) ((hv k).trans_le (by exact_mod_cast hB))
theorem not_bad {c1 : Fin 3 → RQ} (h : ∀ r, ∃ r', c1 r = split r') : ¬ Bad bound c1 := fun ⟨y, small, r, ne⟩ => by
  obtain ⟨r', e⟩ := h r
  have := small r
  rw [e] at this ne
  exact ne (small_zero ((by decide +kernel : ∀ r, four r ∣ Q) r') ((by decide +kernel : ∀ r, bound ≤ four r) r') this)
theorem slot_nat (i : Fin 6) (φ : Slot i) (m : ℕ) : φ m = 0 ↔ primes i ∣ m := by rw [map_natCast, ZMod.natCast_eq_zero_iff]
theorem spread_split : Spread split := fun i φ => by
  obtain ⟨r, hr⟩ := (by decide +kernel : ∀ i, ∃ r, ¬ primes i ∣ four r) i
  exact ⟨r, fun h => hr ((slot_nat i φ _).1 h)⟩
theorem norm_errors (r : Fin 3) : Bind.norm (errors r) = 42200 := by
  rw [Bind.norm, sum_eq_single 0 (fun k _ hk => by simp [errors, hk]) (by simp)]
  simp [errors]
theorem fits : Fits 2 parties split errors := ⟨by decide, spread_split, not_bad fun r => ⟨r, rfl⟩, fun r => (norm_errors r).le⟩
theorem errors_le (r : Fin 3) (k : Fin 15360) : |errors r k| ≤ 42200 := by
  exact_mod_cast (abs_le_norm _ k).trans (norm_errors r).le
theorem lone_ne : lone ≠ 0 := five_first_ne
theorem cast_zero {m : ℕ} (h : Q ∣ m) : (m : RQ) = 0 := eq_zero_of_slots _ fun i φ =>
  (slot_nat i φ m).2 ((dvd_prod_of_mem _ (mem_univ i)).trans h)
theorem split_lone (r : Fin 3) : split r * lone = (four r * five : ℕ) * first := by
  rw [split, lone, Nat.cast_mul, mul_assoc]; rfl
theorem split_lone_zero {r : Fin 3} (h : r ≠ 0) : split r * lone = 0 := by
  rw [split_lone, cast_zero ((by decide +kernel : ∀ r, r ≠ 0 → Q ∣ four r * five) r h), zero_mul]

theorem line_eval {K : Type} [CommRing K] {p : K[X]} (h : p.natDegree < 2) :
    p.eval 0 = 2 * p.eval 1 - p.eval 2 ∧ p.eval 4 = 3 * p.eval 2 - 2 * p.eval 1 := by
  rw [eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 h)]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  constructor <;> ring
theorem not_line {S2 x : RQ} (hx : x ≠ 0) : ¬ Shares 2 parties (line (S2 + x)) S2 := fun ⟨p, low, zero, nodes⟩ => hx (by
  have a := nodes 1 (by decide)
  have b := nodes 2 (by decide)
  have c := (line_eval low).1
  simp only [line, Nat.cast_one, Nat.cast_ofNat] at a b
  rw [zero, a, b] at c
  linear_combination -c)
theorem not_off {S2 y : RQ} (hy : y ≠ 0) : ¬ Shares 2 parties (off S2 y) S2 := fun ⟨p, low, _, nodes⟩ => hy (by
  have a := nodes 1 (by decide)
  have b := nodes 2 (by decide)
  have d := nodes 4 (by decide)
  have c := (line_eval low).2
  simp only [off, line, Nat.cast_one, Nat.cast_ofNat, if_true, show (1 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 4 by decide,
    if_false] at a b d
  rw [d, a, b] at c
  linear_combination c)

variable {ok : ZMod Q → Prop} {H : Finset ℕ} {c0 c1 : Fin 3 → RQ} {rho : Fin 40 → Fin 46080 → ℤ}
theorem in_range {n : ℕ} {rho : Fin 40 → Fin n → ℤ} (h : rho ∈ (vectors n).support) (l k) : -128 ≤ rho l k ∧ rho l k < 128 :=
  weight_range (each_support (each_support h l) k)
theorem inner_plus (rho : Fin 46080 → ℤ) (x y : Fin 3 → RQ) (i : ℕ) :
    Range.inner rho (joined fun r => x r + i * y r) = Range.inner rho (joined x) + i * Range.inner rho (joined y) := by
  simp only [Range.inner, joined, coefs_add, coefs_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
theorem tested_line {a : RQ} (h : ∀ l, ok (Range.inner (rho l) (joined fun r => c0 r + c1 r * a) + 2 ^ 84)) :
    Tested ok 2 H c0 c1 (line a) blinds rho := fun l => by
  refine ⟨_, h l, ?_⟩
  convert shares_line H _ (Range.inner (rho l) (joined fun r => c1 r * first) + (l.val + 1)) using 2 with i
  rw [show (fun r => c0 r + c1 r * line a i) = fun r => (c0 r + c1 r * a) + i * (c1 r * first) from
    funext fun r => by rw [line]; ring, inner_plus, blinds]
  ring
theorem ranged_of {rho : Fin 46080 → ℤ} (hr : ∀ k, -128 ≤ rho k ∧ rho k < 128) {v : Fin 3 → Coefficients} (hv : ∀ r k, |v r k| ≤ 2 ^ 20) :
    ranged (Range.inner rho (joined fun r => ringElement (v r)) + 2 ^ 84) := by
  refine under_iff.2 ⟨∑ k : Fin 46080, rho k * v ⟨k / 15360, by omega⟩ ⟨k % 15360, by omega⟩ + 2 ^ 84, ?_, by
    simp only [Range.inner, joined, coefs_red, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]⟩
  have h : |∑ k : Fin 46080, rho k * v ⟨k / 15360, by omega⟩ ⟨k % 15360, by omega⟩| ≤ ∑ _k : Fin 46080, (128 * 2 ^ 20 : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    have := hr k
    rw [abs_mul]
    exact mul_le_mul (by rw [abs_le]; omega) (hv _ _) (abs_nonneg _) (by norm_num)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (abs_add_le ..).trans_lt (by rw [abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2 ^ 84)]; push_cast at h ⊢; linarith)
theorem tested_small {a : RQ} (hr : rho ∈ (vectors 46080).support) (v : Fin 3 → Coefficients) (hv : ∀ r k, |v r k| ≤ 2 ^ 20)
    (e : ∀ r, c0 r + c1 r * a = ringElement (v r)) : Tested ranged 2 H c0 c1 (line a) blinds rho :=
  tested_line fun l => by rw [funext e]; exact ranged_of (in_range hr l) hv
theorem tested_true (S2 : RQ) (hr : rho ∈ (vectors 46080).support) :
    Tested ranged 2 H (fun r => -c1 r * S2 + ringElement (errors r)) c1 (line S2) blinds rho :=
  tested_small hr errors (fun r k => (errors_le r k).trans (by norm_num)) fun _ => by ring
theorem tested_shift {t F b} (h : Tested ok t H c0 c1 F b rho) {F' : ℕ → RQ}
    (same : ∀ i ∈ H, ∀ l, Range.inner (rho l) (joined fun r => c1 r * (F' i - F i)) = 0) : Tested ok t H c0 c1 F' b rho := fun l => by
  obtain ⟨a, ha, p, low, zero, nodes⟩ := h l
  refine ⟨a, ha, p, low, zero, fun i hi => (nodes i hi).trans ?_⟩
  have := inner_less (rho l) (fun r => c0 r + c1 r * F' i) fun r => c0 r + c1 r * F i
  rw [show (fun r => c0 r + c1 r * F' i - (c0 r + c1 r * F i)) = fun r => c1 r * (F' i - F i) from funext fun r => by ring,
    same i hi l] at this
  simp only
  rw [sub_eq_zero.1 this.symm]
theorem inner_zero (rho : Fin 46080 → ℤ) {x : Fin 3 → RQ} (h : ∀ r, x r = 0) : Range.inner rho (joined x) = 0 := by
  simp only [Range.inner, joined, h, coefs_zero, Pi.zero_apply, mul_zero, sum_const_zero]
end Graupel.Reshare.ZeroRows
