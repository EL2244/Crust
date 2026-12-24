import Mathlib
/-! Lemma F4, the adder. -/
open Finset Polynomial
namespace Adder
variable {S : Type} [CommRing S] {n : ℕ}

/-- P_{i,e}, for a column with bits a and targets T_{i,e} -/
noncomputable def P (a : Fin n → S) (T : ℕ → S) : ℕ → S[X]
  | 0 => ∏ j, (1 + C (a j) * X)
  | e + 1 => P a T e * (1 + C ((P a T e).coeff (2 ^ e) + T e) * X ^ 2 ^ e)

/-- T_{i,0} = t_i and T_{i,e+1} = c_{i+1,e} -/
def target (t : S) (above : ℕ → S) : ℕ → S
  | 0 => t
  | e + 1 => above e

/-- `c' a t m e` is c_{64-m,e}. The values with e ≥ m are never used by a constraint. -/
noncomputable def c' (a : Fin n → ℕ → S) (t : ℕ → S) : ℕ → ℕ → S
  | 0 => 0
  | m + 1 => fun e =>
    (P (fun j => a j (63 - m)) (target (t (63 - m)) (c' a t m)) e).coeff (2 ^ e) + target (t (63 - m)) (c' a t m) e

/-- c_{i,e} -/
noncomputable def c (a : Fin n → ℕ → S) (t : ℕ → S) (i e : ℕ) : S := c' a t (64 - i) e

/-- bit i of w, in F₂ -/
def bit (w i : ℕ) : ZMod 2 := (w / 2 ^ i : ℕ)

/-! ## Degrees -/
theorem map_P {S' : Type} [CommRing S'] (f : S →+* S') (a : Fin n → S) (T : ℕ → S) (e : ℕ) :
    P (fun j => f (a j)) (fun e => f (T e)) e = (P a T e).map f := by
  induction e with
  | zero => simp [P, Polynomial.map_prod]
  | succ e ih => simp [P, ih]

/-- the polynomials c_{i,e} commute with substitution -/
theorem map_c {S' : Type} [CommRing S'] (f : S →+* S') (a : Fin n → ℕ → S) (t : ℕ → S) (i e : ℕ) :
    c (fun j i => f (a j i)) (fun i => f (t i)) i e = f (c a t i e) := by
  unfold c; induction 64 - i generalizing e with
  | zero => simp [c']
  | succ m ih =>
    have h : target (f (t (63 - m))) (c' (fun j i => f (a j i)) (fun i => f (t i)) m)
        = fun e => f (target (t (63 - m)) (c' a t m) e) := funext fun e => by cases e <;> simp [target, ih]
    simp only [c', h, map_P, coeff_map, map_add]

section
variable {σ : Type} {K : Type} [CommRing K]
def Graded (p : (MvPolynomial σ K)[X]) : Prop := ∀ r, (p.coeff r).totalDegree ≤ r

theorem Graded.mul {p q : (MvPolynomial σ K)[X]} (hp : Graded p) (hq : Graded q) : Graded (p * q) := fun r => by
  rw [coeff_mul]
  refine MvPolynomial.totalDegree_finsetSum_le fun x hx => (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [← mem_antidiagonal.1 hx]; exact add_le_add (hp _) (hq _)

theorem graded_factor {u : MvPolynomial σ K} {r : ℕ} (h : u.totalDegree ≤ r) : Graded (1 + C u * X ^ r) := fun s => by
  rw [coeff_add, coeff_C_mul_X_pow, coeff_one]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp_all

theorem graded_P {a : Fin n → MvPolynomial σ K} {T : ℕ → MvPolynomial σ K} (ha : ∀ j, (a j).totalDegree ≤ 1)
    (hT : ∀ e, (T e).totalDegree ≤ 2 ^ e) (e : ℕ) : Graded (P a T e) := by
  induction e with
  | zero =>
    refine prod_induction _ _ (fun _ _ => Graded.mul) (fun r => ?_) fun j _ => by simpa using graded_factor (ha j)
    rw [coeff_one]; split_ifs <;> simp
  | succ e ih => exact ih.mul (graded_factor ((MvPolynomial.totalDegree_add _ _).trans (max_le (ih _) (hT e))))

/-- If the bits are affine in the variables, c_{i,e} has degree at most 2^e. -/
theorem degree_le {a : Fin n → ℕ → MvPolynomial σ K} {t : ℕ → MvPolynomial σ K} (ha : ∀ j i, (a j i).totalDegree ≤ 1)
    (ht : ∀ i, (t i).totalDegree ≤ 1) (i e : ℕ) : (c a t i e).totalDegree ≤ 2 ^ e := by
  unfold c; induction 64 - i generalizing e with
  | zero => simp [c']
  | succ m ih =>
    have hT : ∀ e, (target (t (63 - m)) (c' a t m) e).totalDegree ≤ 2 ^ e := fun e => by
      cases e
      · exact ht _
      · exact (ih _).trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (graded_P (fun j => ha j _) hT e _) (hT e))
end

/-! ## Values at bits -/
theorem choose_two_pow (s e : ℕ) : (s.choose (2 ^ e) : ZMod 2) = bit s e := by
  induction e generalizing s with
  | zero => simp [bit]
  | succ e ih =>
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (Choose.choose_modEq_choose_mod_mul_choose_div (p := 2) (n := s) (k := 2 ^ (e + 1)))
    rw [show 2 ^ (e + 1) % 2 = 0 by omega, show 2 ^ (e + 1) / 2 = 2 ^ e by omega] at this
    push_cast at this
    rw [this, ih]; simp [bit, Nat.div_div_eq_div_mul, pow_succ']

theorem factor (u : ZMod 2) (e : ℕ) : (1 + C u * X ^ 2 ^ e : (ZMod 2)[X]) = (1 + X) ^ (u.val * 2 ^ e) := by
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) u with rfl | rfl
  · simp
  · simp [add_pow_char_pow, ZMod.val_one]

/-- the number with binary digits u 0, ..., u (e - 1) -/
def num (u : ℕ → ZMod 2) (e : ℕ) : ℕ := ∑ d ∈ range e, (u d).val * 2 ^ d

theorem num_lt (u : ℕ → ZMod 2) (e : ℕ) : num u e < 2 ^ e := by
  induction e with
  | zero => simp [num]
  | succ e ih => have := (u e).val_lt; rw [num, sum_range_succ, ← num, pow_succ]; nlinarith

theorem column (a : Fin n → ZMod 2) (T : ℕ → ZMod 2) (e : ℕ) :
    P a T e = (1 + X) ^ (∑ j, (a j).val + num (fun e => (P a T e).coeff (2 ^ e) + T e) e) ∧
    ∑ j, (a j).val + num (fun e => (P a T e).coeff (2 ^ e) + T e) e ≡ num T e [MOD 2 ^ e] := by
  induction e with
  | zero =>
    refine ⟨?_, by simp [Nat.modEq_one]⟩
    simp only [P, num, range_zero, sum_empty, add_zero, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun j _ => by simpa using factor (a j) 0
  | succ e ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [num, sum_range_succ, ← add_assoc] at h1 h2 ⊢
    refine ⟨by rw [P, factor, pow_add _ _ (_ * _), ← h1], ?_⟩
    have hb := congrArg (coeff · (2 ^ e)) h1
    simp only [coeff_one_add_X_pow, choose_two_pow] at hb
    have hl := num_lt T e
    rw [num] at hl
    rw [Nat.ModEq, Nat.mod_eq_of_lt hl] at h2
    rw [hb]
    generalize (∑ j, (a j).val + ∑ d ∈ range e, _) = s at *
    rw [← h2]
    have h3 : s / 2 ^ e + (bit s e + T e).val ≡ (T e).val [MOD 2] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← add_assoc, bit, CharTwo.add_self_eq_zero, zero_add]
    have := (h3.mul_right' (2 ^ e)).add_left (s % 2 ^ e)
    rwa [add_mul, ← add_assoc, Nat.mod_add_div', ← pow_succ'] at this

theorem bit_val (w i : ℕ) : w % 2 ^ (i + 1) = w % 2 ^ i + 2 ^ i * (bit w i).val := by
  rw [bit, ZMod.val_natCast, Nat.mod_pow_succ]

/-- Lemma F4: for A ≤ 63 and at most 2^A words a_j, at the bits of the a_j and t the 64 constraints hold exactly when Σ a_j = t modulo 2^64. -/
theorem adder {A : ℕ} (hA : A ≤ 63) (hn : n ≤ 2 ^ A) (a : Fin n → ℕ) (t : ℕ) :
    ((∀ i ≤ 63 - A, c (fun j => bit (a j)) (bit t) i A = 0) ∧ ∀ e < A, c (fun j => bit (a j)) (bit t) 0 e = 0)
      ↔ ∑ j, a j ≡ t [MOD 2 ^ 64] := by
  set u := c' (fun j => bit (a j)) (bit t)
  let N := fun i => ∑ j, (bit (a j) i).val
  let L := fun i => ∑ j, a j % 2 ^ i
  have hL : ∀ i, L (i + 1) = L i + 2 ^ i * N i := fun i => by simp only [L, N, bit_val, sum_add_distrib, mul_sum]
  have hN : ∀ i, N i ≤ 2 ^ A := fun i =>
    (sum_le_card_nsmul _ _ 1 fun j _ => Nat.le_of_lt_succ (ZMod.val_lt _)).trans (by simpa using hn)
  have hC := fun m => num_lt (u m) A
  have ht := fun i => (bit t i).val_lt
  have key : ∀ m, N (63 - m) + num (u (m + 1)) A + (u (m + 1) A).val * 2 ^ A
      ≡ (bit t (63 - m)).val + 2 * num (u m) A [MOD 2 ^ (A + 1)] := fun m => by
    have := (column (fun j => bit (a j) (63 - m)) (target (bit t (63 - m)) (u m)) (A + 1)).2
    rw [num, sum_range_succ, num, sum_range_succ'] at this
    convert this using 1
    · rw [add_assoc]; rfl
    · simp [num, target, mul_sum, pow_succ, add_comm, mul_comm, mul_left_comm, mul_assoc]
  have key' : ∀ m, N (63 - m) + num (u (m + 1)) A ≡ (bit t (63 - m)).val + 2 * num (u m) A [MOD 2 ^ A] := fun m => by
    simpa [Nat.ModEq] using (key m).of_dvd (pow_dvd_pow 2 (Nat.le_succ A))
  have hsum : ∑ j, a j ≡ L 64 [MOD 2 ^ 64] := by simp [Nat.ModEq, L, ← sum_nat_mod]
  constructor
  · rintro ⟨h1, h2⟩
    have inv : ∀ m ≤ 64, ∑ j, a j + t % 2 ^ (64 - m) + 2 ^ (64 - m) * num (u m) A ≡ L (64 - m) + t [MOD 2 ^ 64] := by
      intro m hm
      induction m with
      | zero => simpa [u, c', num] using hsum.add (Nat.mod_modEq t _)
      | succ m ih =>
        have ih := ih (by omega)
        have step : 2 ^ (63 - m) * (N (63 - m) + num (u (m + 1)) A)
            ≡ 2 ^ (63 - m) * ((bit t (63 - m)).val + 2 * num (u m) A) [MOD 2 ^ 64] := by
          by_cases hmA : A ≤ m
          · have h0 : u (m + 1) A = 0 := by
              have := h1 (63 - m) (by omega); rwa [c, show 64 - (63 - m) = m + 1 by omega] at this
            have k := key m
            have := hN (63 - m); have := hC (m + 1); have := hC m; have := ht (63 - m)
            rw [h0, ZMod.val_zero, zero_mul, add_zero] at k
            rw [k.eq_of_lt_of_lt (by omega) (by omega)]
          · refine ((key' m).mul_left' (2 ^ (63 - m))).of_dvd ?_
            rw [← pow_add]; exact pow_dvd_pow 2 (by omega)
        rw [show 64 - m = 63 - m + 1 by omega, hL, bit_val, pow_succ] at ih
        rw [show 64 - (m + 1) = 63 - m by omega]
        refine Nat.ModEq.add_right_cancel' (2 ^ (63 - m) * N (63 - m)) ?_
        have := (step.add_left (∑ j, a j + t % 2 ^ (63 - m))).trans (by convert ih using 1; ring)
        convert this using 1 <;> ring
    have h0 : num (u 64) A = 0 := sum_eq_zero fun e he => by rw [show u 64 e = 0 from h2 e (mem_range.1 he)]; simp
    simpa [h0, L, Nat.mod_one] using inv 64 le_rfl
  · intro h
    let g := fun i => L i / 2 ^ i
    have hg : ∀ i ≤ 64, L i = 2 ^ i * g i + t % 2 ^ i := fun i hi => by
      have : L i % 2 ^ i = t % 2 ^ i := by
        simpa [Nat.ModEq, L, ← sum_nat_mod] using h.of_dvd (pow_dvd_pow 2 hi)
      rw [← this, Nat.div_add_mod]
    have hs : ∀ i < 64, N i + g i = (bit t i).val + 2 * g (i + 1) := fun i hi => by
      have e1 := hg i hi.le; have e2 := hg (i + 1) hi
      rw [hL, bit_val, e1, pow_succ] at e2
      exact Nat.eq_of_mul_eq_mul_left (pow_pos two_pos i) (by linarith)
    have g0 : g 0 = 0 := by simp [g, L, Nat.mod_one]
    have hb : ∀ i ≤ 64, g i < 2 ^ A := fun i hi => by
      induction i with
      | zero => rw [g0]; positivity
      | succ i ih => have := ih (by omega); have := hs i hi; have := hN i; omega
    have inv : ∀ m ≤ 64, num (u m) A ≡ g (64 - m) [MOD 2 ^ min m A] := by
      intro m hm
      induction m with
      | zero => simp [Nat.modEq_one]
      | succ m ih =>
        have e := hs (63 - m) (by omega)
        rw [show 63 - m + 1 = 64 - m by omega] at e
        rw [show 64 - (m + 1) = 63 - m by omega]
        refine Nat.ModEq.add_left_cancel' (N (63 - m)) (((key' m).of_dvd (pow_dvd_pow 2 (min_le_right _ _))).trans ?_)
        rw [e]
        refine Nat.ModEq.add_left _ (((ih (by omega)).mul_left' 2).of_dvd ?_)
        rw [← pow_succ']; exact pow_dvd_pow 2 (by omega)
    have eq : ∀ m ≤ 64, A ≤ m → num (u m) A = g (64 - m) := fun m hm h =>
      (min_eq_right h ▸ inv m hm).eq_of_lt_of_lt (hC m) (hb _ (by omega))
    refine ⟨fun i hi => ?_, fun e he => ?_⟩
    · have k := key (63 - i)
      rw [eq _ (by omega) (by omega), eq _ (by omega) (by omega), show 63 - (63 - i) = i by omega,
        show 64 - (63 - i + 1) = i by omega, show 64 - (63 - i) = i + 1 by omega, hs i (by omega)] at k
      have k2 := (Nat.ModEq.add_left_cancel' _ (k.trans (by rw [add_zero]) : _ ≡ _ + 0 [MOD _]))
      rw [c, show 64 - i = 63 - i + 1 by omega, ← ZMod.val_eq_zero]
      have := (u (63 - i + 1) A).val_lt
      have := k2.eq_of_lt_of_lt (by rw [pow_succ']; gcongr) (by positivity)
      simpa using this
    · have := eq 64 le_rfl (by omega)
      rw [Nat.sub_self, g0, num, sum_eq_zero_iff] at this
      simpa [c] using this e (mem_range.2 he)

/-- With more than 2^A words the constraints can hold for a wrong sum: four words 1, the target 0, and A = 1. -/
theorem too_many : (∀ i ≤ 63 - 1, c (fun _ : Fin 4 => bit 1) (bit 0) i 1 = 0) ∧
    (∀ e < 1, c (fun _ : Fin 4 => bit 1) (bit 0) 0 e = 0) := by
  have b0 : ∀ i, bit 0 i = 0 := by simp [bit]
  have P0 : ∀ e, P (fun _ : Fin 4 => (0 : ZMod 2)) 0 e = 1 := fun e => by
    induction e with
    | zero => simp [P]
    | succ e ih => simp [P, ih, coeff_one]
  have t0 : target (0 : ZMod 2) 0 = 0 := funext fun e => by cases e <;> rfl
  have z : ∀ m ≤ 63, c' (fun _ : Fin 4 => bit 1) (bit 0) m = 0 := fun m hm => by
    induction m with
    | zero => rfl
    | succ m ih =>
      have : bit 1 (63 - m) = 0 := by rw [bit, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.cast_zero]
      funext e; simp [c', ih (by omega), this, b0, t0, P0, coeff_one]
  have l : ∀ e ≤ 1, c' (fun _ : Fin 4 => bit 1) (bit 0) (63 + 1) e = 0 := fun e he => by
    rw [c']; interval_cases e <;>
      simp [z, b0, t0, show bit 1 0 = 1 from rfl, P, coeff_one_add_X_pow, show (4 : ZMod 2) = 0 from rfl, Nat.choose] <;> rfl
  refine ⟨fun i hi => ?_, fun e he => l e he.le⟩
  rcases Nat.eq_zero_or_pos i with rfl | h
  exacts [l 1 le_rfl, congrFun (z _ (by omega)) 1]
end Adder
#print axioms Adder.map_c
#print axioms Adder.degree_le
#print axioms Adder.adder
#print axioms Adder.too_many
