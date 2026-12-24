import Aggregate.Inner.Proof.Machine.C3
open Aggregate.Iop.Front

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner

namespace MachineA

section Mono
variable {E : Type} [Field E]

theorem mono_add (η : ℕ → E) (x y : ℕ → ℕ) : mono η (fun t => x t + y t) = mono η x * mono η y := by
  simp only [mono, pow_add, prod_mul_distrib]

theorem mono_zero (η : ℕ → E) : mono η (fun _ => 0) = 1 := by simp [mono]

theorem mono_sum {ι : Type} (s : Finset ι) (η : ℕ → E) (x : ι → ℕ → ℕ) :
    mono η (fun t => ∑ i ∈ s, x i t) = ∏ i ∈ s, mono η (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [mono]
  | insert a s ha ih =>
    rw [prod_insert ha, ← ih, ← mono_add]
    congr 1; funext t; rw [sum_insert ha]

end Mono

theorem prod_pow_add {M : Type} [CommMonoid M] (a b : ℕ) (F : ℕ → M) :
    ∏ x ∈ range (2 ^ (a + b)), F x = ∏ h ∈ range (2 ^ b), ∏ l ∈ range (2 ^ a), F (2 ^ a * h + l) := by
  rw [← prod_product']
  refine prod_nbij' (fun x => (x / 2 ^ a, x % 2 ^ a)) (fun y => 2 ^ a * y.1 + y.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_range, mem_product] at hx ⊢
    refine ⟨?_, Nat.mod_lt _ (by positivity)⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hx
  · intro y hy
    simp only [mem_range, mem_product] at hy ⊢
    calc 2 ^ a * y.1 + y.2 < 2 ^ a * y.1 + 2 ^ a := by omega
      _ = 2 ^ a * (y.1 + 1) := by ring
      _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_left _ hy.1
      _ = 2 ^ (a + b) := by rw [pow_add]
  · intro x _; simp [Nat.div_add_mod]
  · intro y hy
    simp only [mem_product, mem_range] at hy
    have h1 : (2 ^ a * y.1 + y.2) / 2 ^ a = y.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy.2, zero_add]
    have h2 : (2 ^ a * y.1 + y.2) % 2 ^ a = y.2 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy.2]
    simp [h1, h2]
  · intro x _; simp [Nat.div_add_mod]

theorem up_up {E : Type} [Field E] (a b : ℕ) (T : ℕ → ℕ → E) (i p : ℕ) :
    up a (up b T) i p = ∏ m ∈ range (2 ^ (b + a)), T i (2 ^ (b + a) * p + m) := by
  rw [prod_pow_add b a]
  simp only [up]
  refine prod_congr rfl fun j _ => prod_congr rfl fun k _ => ?_
  congr 1; rw [pow_add]; ring

theorem top_five {E : Type} [Field E] (T : ℕ → ℕ → E) (i : ℕ) :
    top 5 T i 0 = ∏ j ∈ range 32, T i j := by
  have hl : layers 5 = [1, 2, 2] := by decide
  have h22 : up 2 (up 2 T) = fun i p => ∏ m ∈ range (2 ^ (2 + 2)), T i (2 ^ (2 + 2) * p + m) :=
    funext fun i => funext fun p => up_up 2 2 T i p
  simp only [top, hl, List.foldr, h22]
  simp only [up, mul_zero, zero_add]
  rw [show (32 : ℕ) = 2 ^ (4 + 1) by norm_num, prod_pow_add 4 1]

theorem top_seven {E : Type} [Field E] (T : ℕ → ℕ → E) (i p : ℕ) :
    top 7 T i p = ∏ j ∈ range 128, T i (128 * p + j) := by
  have hl : layers 7 = [1, 2, 2, 2] := by decide
  have h22 : up 2 (up 2 T) = up 4 T := funext fun i => funext fun p => up_up 2 2 T i p
  have h24 : up 2 (up 4 T) = up 6 T := funext fun i => funext fun p => up_up 2 4 T i p
  simp only [top, hl, List.foldr, h22, h24]
  exact up_up 1 6 T i p

section Cube
variable {E : Type} [Field E] [CharP E 2]

theorem self_add (x : E) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem two_zero : (2 : E) = 0 := CharTwo.two_eq_zero

theorem bits_low {m c : ℕ} (hc : c < 2 ^ m) : (bitsOf c m : E) = 0 := by
  simp [bitsOf, testBit_low hc]

theorem bits_high {m c : ℕ} (hc : c < 2 ^ m) : (bitsOf (2 ^ m + c) m : E) = 1 := by
  simp [bitsOf, testBit_high hc]

theorem bits_add_lt {m k : ℕ} (c : ℕ) (hk : k < m) : (bitsOf (2 ^ m + c) k : E) = bitsOf c k := by
  simp [bitsOf, testBit_add_lt c hk]

theorem half_cube {m : ℕ} {A : (ℕ → E) → E} (hA : Reads m A) (y : E) (T : Fin 2 → ℕ → E) :
    ∑ c ∈ range (2 ^ (m + 1)), eq1 y (bitsOf c m) * A (bitsOf c) *
        (extHalves m (bitsOf c) (bitsOf c m) T + 1) =
      ∑ c ∈ range (2 ^ m), A (bitsOf c) * ((1 + y) * (T 0 c + 1) + y * (T 1 c + 1)) := by
  rw [sum_pow_succ]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  have h1 : c < 2 ^ (m + 1) := by rw [pow_succ]; omega
  have h2 : 2 ^ m + c < 2 ^ (m + 1) := by rw [pow_succ]; omega
  rw [extHalves_bits h1, extHalves_bits h2, bits_low hc, bits_high hc,
    hA (bitsOf (2 ^ m + c)) (bitsOf c) fun k hk => bits_add_lt c hk]
  simp only [flat, eq1, if_pos hc, if_neg (show ¬ 2 ^ m + c < 2 ^ m by omega), Nat.add_sub_cancel_left]
  linear_combination (A (bitsOf c) * (T 1 c + 1)) * (two_zero (E := E))

theorem sum_block {V : Type} [AddCommMonoid V] {m f l : ℕ} (h : f + 2 ^ l ≤ 2 ^ m) (G : ℕ → V) :
    ∑ c ∈ range (2 ^ m), (if Rm.In f l c then G c else 0) = ∑ r ∈ range (2 ^ l), G (f + r) := by
  rw [← sum_filter, show (range (2 ^ m)).filter (Rm.In f l) = Ico f (f + 2 ^ l) by
    ext c; simp only [mem_filter, mem_range, mem_Ico, Rm.In]; omega, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]

theorem le_of_block {m f l : ℕ} (h : f + 2 ^ l ≤ 2 ^ m) : l ≤ m :=
  (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)

theorem shift_of_dvd {f l : ℕ} (h : 2 ^ l ∣ f) : 2 ^ l * (f >>> l) = f := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.mul_div_cancel' h

theorem eqv_block {m f l r : ℕ} (hd : 2 ^ l ∣ f) (hl : l ≤ m) (hr : r < 2 ^ l) (x : ℕ → E) :
    eqv m x (f + r) = eqv l x r * eqv (m - l) (drop l x) (f >>> l) := by
  have := eqv_add hr (m - l) (f >>> l) x
  rwa [shift_of_dvd hd, Nat.add_sub_cancel' hl] at this

theorem ext_block {m f l : ℕ} (hd : 2 ^ l ∣ f) (h : f + 2 ^ l ≤ 2 ^ m) (x : ℕ → E) (G : ℕ → E) :
    ∑ c ∈ range (2 ^ m), eqv m x c * (if Rm.In f l c then G c else 0) =
      eqv (m - l) (drop l x) (f >>> l) * ∑ r ∈ range (2 ^ l), eqv l x r * G (f + r) := by
  simp only [mul_ite, mul_zero]
  rw [sum_block h, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [eqv_block hd (le_of_block h) (mem_range.1 hr)]; ring

theorem sum_point {m f l : ℕ} (hd : 2 ^ l ∣ f) (h : f + 2 ^ l ≤ 2 ^ m) (p : ℕ → E) (G : ℕ → E) :
    ∑ c ∈ range (2 ^ m), eqPt l p (bitsOf c) * eqv (m - l) (drop l (bitsOf c)) (f >>> l) * G c =
      ∑ r ∈ range (2 ^ l), eqv l p r * G (f + r) := by
  have hl := le_of_block h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hq : f >>> l < 2 ^ k := by
    have h1 := shift_of_dvd hd
    have h2 : 2 ^ l * (f >>> l) < 2 ^ l * 2 ^ k := by
      rw [h1, ← pow_add]; have : 0 < 2 ^ l := by positivity
      omega
    exact Nat.lt_of_mul_lt_mul_left h2
  rw [sum_pow_add l k, Nat.add_sub_cancel_left, Finset.sum_eq_single (f >>> l)]
  · refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.1 hr
    have e1 : eqv l p (2 ^ l * (f >>> l) + r) = eqv l p r := by
      refine prod_congr rfl fun b hb => ?_
      rw [Nat.testBit_two_pow_mul_add _ hr, if_pos (mem_range.1 hb)]
    have e2 : eqv k (drop l (bitsOf (2 ^ l * (f >>> l) + r) : ℕ → E)) (f >>> l) = 1 := by
      rw [eqv_congr (p' := bitsOf (f >>> l)) fun b _ => by simp [drop, bitsOf_add hr],
        eqv_bits hq hq, if_pos rfl]
    rw [eqPt_bits, e1, e2, mul_one, shift_of_dvd hd]
  · intro q hq' hne
    refine sum_eq_zero fun r hr => ?_
    have hr := mem_range.1 hr
    rw [eqv_congr (p := drop l (bitsOf (2 ^ l * q + r) : ℕ → E)) (p' := bitsOf q)
      fun b _ => by simp [drop, bitsOf_add hr], eqv_bits (mem_range.1 hq') hq, if_neg hne]
    simp
  · intro hn; exact absurd (mem_range.2 hq) hn

theorem aff_point {m l : ℕ} (hl : l ≤ m) (p : ℕ → E) (c : ℕ) :
    AffOn (Set.Iio m) fun q : ℕ → E => eqPt l p q * eqv (m - l) (drop l q) c :=
  aff_mul (AffOn.eqPt_right l p) ((AffOn.eqv (m - l) c).drop l)
    (fun k hk hk' => by simp only [Set.mem_Iio, Set.mem_Ico] at hk hk'; omega)
    (fun k hk => by simp only [Set.mem_Iio] at hk ⊢; omega)
    (fun k hk => by simp only [Set.mem_Iio, Set.mem_Ico] at hk ⊢; omega)

theorem aff_half {m : ℕ} {A : (ℕ → E) → E} (hA : AffOn (Set.Iio m) A) (y : E) :
    AffOn (Set.Iio (m + 1)) fun q : ℕ → E => eq1 y (q m) * A q :=
  aff_mul ((AffOn.const {m} (1 + y)).add (AffOn.coord m)) hA
    (fun k hk hk' => by simp only [Set.mem_Iio, Set.mem_singleton_iff] at hk hk'; omega)
    (fun k hk => by simp only [Set.mem_Iio, Set.mem_singleton_iff] at hk ⊢; omega)
    (fun k hk => by simp only [Set.mem_Iio] at hk ⊢; omega)

theorem extHalves_one (m : ℕ) (p : ℕ → E) (y : E) (T : Fin 2 → ℕ → E) :
    extHalves m p y T + 1 =
      ∑ x ∈ range (2 ^ m), eqv m p x * ((1 + y) * (T 0 x + 1) + y * (T 1 x + 1)) := by
  rw [extHalves]
  nth_rewrite 2 [← sum_eqv_one m p]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  linear_combination (- eqv m p x * y) * (two_zero (E := E))

variable [Fintype E]

theorem plain_rounds_sound {n : ℕ} {W U : (ℕ → E) → E} (hW : AffOn (Set.Iio n) W)
    (hU : AffOn (Set.Iio n) U) {κ : ℚ} (hκ : (2 : ℚ) / Fintype.card E ≤ κ) {claim : E}
    (h : claim ≠ ∑ c ∈ range (2 ^ n), W (bitsOf c) * U (bitsOf c)) :
    Doomed (ENNReal.ofReal κ) (fun o => o.1 = W o.2 * U o.2)
      (machRounds plainRound (List.range n) claim) := by
  have hr : Reads n fun p => W p * U p := fun p p' e => by
    simp only [reads_of_aff hW p p' e, reads_of_aff hU p p' e]
  refine over_sound (Q := fun p => W p * U p) plain_sound ((mdeg_of_aff hW).mul (mdeg_of_aff hU))
    (by exact_mod_cast hκ) List.nodup_range _ ?_
  rwa [wSum_one (List.Perm.refl _) hr]

theorem plain_rounds_live {n : ℕ} {W U : (ℕ → E) → E} (hW : AffOn (Set.Iio n) W)
    (hU : AffOn (Set.Iio n) U) {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1) {claim : E}
    (h : claim = ∑ c ∈ range (2 ^ n), W (bitsOf c) * U (bitsOf c)) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = W o.2 * U o.2)
      (machRounds plainRound (List.range n) claim) := by
  have hr : Reads n fun p => W p * U p := fun p p' e => by
    simp only [reads_of_aff hW p p' e, reads_of_aff hU p p' e]
  refine over_live' (Q := fun p => W p * U p) plain_live ((mdeg_of_aff hW).mul (mdeg_of_aff hU))
    h0 h1 List.nodup_range _ ?_
  rwa [wSum_one (List.Perm.refl _) hr]

theorem small_le {κ : ℚ} (hκ : (2 ^ 22 : ℚ) / Fintype.card E ≤ κ) {d : ℚ} (hd : d ≤ 2 ^ 22) :
    d / Fintype.card E ≤ κ :=
  (div_le_div_of_nonneg_right hd (Front.card_pos (E := E)).le).trans hκ

theorem lt_one_of {δ : ℚ} (h : δ < 1 - 1 / (Fintype.card E : ℚ)) : δ < 1 := by
  have : (0 : ℚ) < 1 / (Fintype.card E : ℚ) := one_div_pos.2 (Front.card_pos (E := E))
  linarith

end Cube

theorem all_bind {S T : Type} {κ : ENNReal} {R : T → Prop} (p : Prot S) {q : S → Prot T}
    (h : ∀ s, Doomed κ R (q s)) : Doomed κ R (p.bind q) :=
  Doomed.bind (R := fun _ => False) (fun s _ => h s) (doomed_of_false κ p)

end MachineA

end Aggregate.Iop.Inner
