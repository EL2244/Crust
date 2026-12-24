import Common.Regularity.Proof.CellsBall
import Common.Hardness
/-! # Linearity, norms, rounding and encodings in the algebraic model -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open Regularity (sum_abs_sampleInBall abs_sampleInBall_le scale_modq abs_scale_ball scaleUp_add_low abs_low_le)
variable {n : ℕ}

/-! ## Linear maps -/
section Linear
variable {S : Type} [CommRing S]
theorem ringMul_add (a : Fin 256 → S) (u v : Vec n S) (j k) : ringMul a (u + v) j k = ringMul a u j k + ringMul a v j k := by
  simp only [ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem ringMul_sub (a : Fin 256 → S) (u v : Vec n S) (j k) : ringMul a (u - v) j k = ringMul a u j k - ringMul a v j k := by
  simp only [ringMul, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem ringMul_zero (a : Fin 256 → S) (j : Fin n) (k) : ringMul a (0 : Vec n S) j k = 0 := by simp [ringMul]
theorem scale_add (c : Fin 256 → ℤ) (u v : Vec n S) : scale c (u + v) = scale c u + scale c v :=
  funext fun _ => ringMul_add ..
theorem scale_sub (c : Fin 256 → ℤ) (u v : Vec n S) : scale c (u - v) = scale c u - scale c v :=
  funext fun _ => ringMul_sub ..
theorem scale_zero (c : Fin 256 → ℤ) : scale c (0 : Vec n S) = 0 := funext fun _ => ringMul_zero ..
theorem scale_neg (c : Fin 256 → ℤ) (v : Vec n S) : scale c (-v) = -scale c v := by
  rw [← zero_sub, scale_sub, scale_zero, zero_sub]
end Linear
theorem app_add (A : Mat) (u v : Vec 5 Fq) : A.app (u + v) = A.app u + A.app v := by
  funext i; simp only [Mat.app, ringMul_add, Pi.add_apply, sum_add_distrib]
theorem app_sub (A : Mat) (u v : Vec 5 Fq) : A.app (u - v) = A.app u - A.app v := by
  funext i; simp only [Mat.app, ringMul_sub, Pi.sub_apply, sum_sub_distrib]
theorem app_zero (A : Mat) : A.app 0 = 0 := by
  funext i; simp only [Mat.app, ringMul_zero, sum_const_zero, Pi.zero_apply]
theorem app_neg (A : Mat) (v : Vec 5 Fq) : A.app (-v) = -A.app v := by rw [← zero_sub, app_sub, app_zero, zero_sub]
theorem modq_add (u v : Vec n ℤ) : modq (u + v) = modq u + modq v := by funext i; simp [modq]
theorem modq_sub (u v : Vec n ℤ) : modq (u - v) = modq u - modq v := by funext i; simp [modq]
theorem modq_neg (v : Vec n ℤ) : modq (-v) = -modq v := by funext i; simp [modq]
theorem modq_zero : modq (0 : Vec n ℤ) = 0 := by funext i; simp [modq]
theorem modq_centred (v : Vec n Fq) : modq (centred v) = v := by funext i; simp [modq, centred]
theorem image_add (A : Mat) (s s' : Pair) : image A (s + s') = image A s + image A s' := by
  simp only [image, Prod.fst_add, Prod.snd_add, modq_add, app_add]; abel
theorem image_zero (A : Mat) : image A 0 = 0 := by
  simp only [image, Prod.fst_zero, Prod.snd_zero, modq_zero, app_zero, add_zero]

/-! ## Norms -/
/-- An integer bounds the centred size of its class. -/
theorem size_le_of_int {x : Fq} {e : ℤ} {B : ℕ} (hx : x = (e : Fq)) (he : e.natAbs ≤ B) :
    x.valMinAbs.natAbs ≤ B :=
  (ZMod.natAbs_min_of_le_div_two q _ _ (by simp [hx]) (ZMod.natAbs_valMinAbs_le x)).trans he
theorem size_le_iff {v : Fin n → ℤ} {B : ℕ} : size v ≤ B ↔ ∀ i, (v i).natAbs ≤ B := by
  simp [size]
theorem le_size (v : Fin n → ℤ) (i : Fin n) : (v i).natAbs ≤ size v := size_le_iff.1 le_rfl i
theorem size_modq (v : Vec n ℤ) : size (centred (modq v)) ≤ size v :=
  size_le_iff.2 fun i => size_le_of_int rfl (le_size v i)
theorem size_add (u v : Vec n Fq) : size (centred (u + v)) ≤ size (centred u) + size (centred v) := by
  rw [size_le_iff]
  intro i
  have h1 := (ZMod.natAbs_valMinAbs_add_le (u i) (v i)).trans (Int.natAbs_add_le _ _)
  have h2 := le_size (centred u) i
  have h3 := le_size (centred v) i
  simp only [centred, Pi.add_apply] at h1 h2 h3 ⊢
  omega
theorem size_neg (u : Vec n Fq) : size (centred (-u)) = size (centred u) := by
  simp only [size, centred, Pi.neg_apply, ZMod.natAbs_valMinAbs_neg]
theorem size_sub (u v : Vec n Fq) : size (centred (u - v)) ≤ size (centred u) + size (centred v) := by
  rw [sub_eq_add_neg, ← size_neg v]; exact size_add _ _
/-- The product with a challenge grows the norm by at most the factor 49, over the integers. -/
theorem size_scale_int (o : Out) (v : Vec n ℤ) : size (scale (sampleInBall o) v) ≤ 49 * size v := by
  refine size_le_iff.2 fun i => ?_
  have := abs_scale_ball o (v := v) (η := size v) (fun j => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast le_size v j) i
  rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
theorem size_scale_modq (o : Out) (v : Vec n ℤ) : size (centred (scale (sampleInBall o) (modq v))) ≤ 49 * size v := by
  rw [scale_modq]; exact (size_modq _).trans (size_scale_int o v)
/-- The same modulo `q`. -/
theorem size_scale (o : Out) (v : Vec n Fq) : size (centred (scale (sampleInBall o) v)) ≤ 49 * size (centred v) := by
  conv_lhs => rw [← modq_centred v]
  exact size_scale_modq o _
theorem natAbs_sampleInBall_le (o : Out) (k) : (sampleInBall o k).natAbs ≤ 1 := by
  have := abs_sampleInBall_le o k; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
theorem sum_natAbs_sampleInBall (o : Out) : ∑ k, (sampleInBall o k).natAbs ≤ 49 := by
  have := sum_abs_sampleInBall o; simp only [Int.abs_eq_natAbs] at this; exact_mod_cast this
theorem size_low (t : Vec 6 Fq) : size (low t) ≤ 4096 := size_le_iff.2 fun i => by
  have := abs_low_le t i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this

/-! ## Rounding -/
/-- An integer near r, j a multiple of 523,776 below q or near q: the centred size is at most B. -/
theorem near_of_int (r : Fq) (j : ℤ) (e : ℤ) (B : ℕ) (he : e.natAbs ≤ B)
    (h : 523776 * (j % 16) - r.val = e ∨ 523776 * (j % 16) - r.val = e - 8380417 ∨
      523776 * (j % 16) - r.val = e + 8380417) :
    ((523776 * ((j : ZMod 16)).val : Fq) - r).valMinAbs.natAbs ≤ B := by
  refine size_le_of_int (e := e) ?_ he
  have hj : (((j : ZMod 16).val : ℤ)) = j % 16 := ZMod.val_intCast j
  have hq : ((8380417 : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have h1 : (523776 * ((j : ZMod 16)).val : Fq) - r = ((523776 * (j % 16) - r.val : ℤ) : Fq) := by
    rw [← hj]; push_cast; simp
  rw [h1]
  rcases h with h | h | h <;> rw [h]
  · rw [Int.cast_sub, hq, sub_zero]
  · rw [Int.cast_add, hq, add_zero]

/-- 523,776 times the hinted high part lies within 523,777 of r, mod q. -/
theorem useHint_near (h : Bool) (r : Fq) : ((523776 * (useHint h r).val : Fq) - r).valMinAbs.natAbs ≤ 523777 := by
  have hr : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
  have hr0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
  have key : ∀ j : ℤ, (523776 * (j % 16) - r.val).natAbs ≤ 523777 ∨
      (523776 * (j % 16) - r.val + 8380417).natAbs ≤ 523777 ∨
      (523776 * (j % 16) - r.val - 8380417).natAbs ≤ 523777 →
      ((523776 * ((j : ZMod 16)).val : Fq) - r).valMinAbs.natAbs ≤ 523777 := by
    intro j hj
    rcases hj with hj | hj | hj
    · exact near_of_int r j _ _ hj (.inl rfl)
    · exact near_of_int r j _ _ hj (.inr (.inl (by ring)))
    · exact near_of_int r j _ _ hj (.inr (.inr (by ring)))
  have plus : ∀ j : ℤ, (j : ZMod 16) + 1 = ((j + 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
  have minus : ∀ j : ℤ, (j : ZMod 16) - 1 = ((j - 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
  (rewrite [useHint_fun]; beta_reduce; rewrite [decompose_fun]; beta_reduce; unfold modpm)
  simp only [plus, minus, q]
  split_ifs <;> apply key <;> simp only [Nat.cast_ofNat] at * <;> omega

/-- The hint bit changes the result at every `r`. -/
theorem useHint_ne (r : Fq) : useHint true r ≠ useHint false r := by
  have key : ∀ x : ZMod 16, x + 1 ≠ x ∧ x - 1 ≠ x := by decide
  (rewrite [useHint_fun]; beta_reduce)
  simp only [if_true, Bool.false_eq_true, if_false]
  split_ifs
  · exact (key _).1
  · exact (key _).2
theorem useHint_inj {a b : Bool} {r : Fq} (h : useHint a r = useHint b r) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h.symm (useHint_ne r)
  · exact absurd h (useHint_ne r)
  · rfl
/-- `2 γ₂ w₁` lies within `2 γ₂ + 1` of the vector from which UseHint made `w₁`. -/
theorem size_useHint (h : Vec 6 Bool) (r : Vec 6 Fq) :
    size (centred ((fun k => (523776 * (useHint (h k) (r k)).val : Fq)) - r)) ≤ 523777 :=
  size_le_iff.2 fun k => useHint_near (h k) (r k)
theorem val_scaleUp (x : Vec 6 (Fin 1024)) (i) : (scaleUp x i).val = (x i).val * 8192 := by
  have := (x i).isLt
  have e : scaleUp x i = (((x i).val * 8192 : ℕ) : Fq) := by simp only [scaleUp]; push_cast; norm_num
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by simp only [q]; omega)]
theorem high_scaleUp (x : Vec 6 (Fin 1024)) : high (scaleUp x) = x := by
  funext i
  have := (x i).isLt
  refine Fin.ext ?_
  simp only [high_form, Fin.val_ofNat, val_scaleUp]
  unfold modpm
  split_ifs <;> omega
theorem high_shown (full : Bool) (t : Vec 6 Fq) : high (shown full t) = high t := by
  cases full
  · exact high_scaleUp _
  · rfl
theorem of_shown (a : Rho × Mat) (full : Bool) (t : Vec 6 Fq) : PK.of a (shown full t) = PK.of a t := by
  simp only [PK.of, high_shown]
theorem scaleUp_eq (t : Vec 6 Fq) : scaleUp (high t) = t - modq (low t) := eq_sub_of_add_eq (scaleUp_add_low t)

/-! ## Encodings -/
/-- Value `i` of `v`, or 0 past the end. -/
def nth (v : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then v ⟨i, h⟩ else 0

/-- Digits below the base B make a number below B ^ m. -/
theorem sum_lt {B : ℕ} {v : ℕ → ℕ} (hv : ∀ i, v i < B) (m : ℕ) : ∑ i ∈ range m, B ^ i * v i < B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    calc _ < B ^ m * (v m + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ B ^ m * B := Nat.mul_le_mul_left _ (hv m)

/-- The digits of that number are the digits that made it. -/
theorem digit_sum {B : ℕ} {v : ℕ → ℕ} (hv : ∀ i, v i < B) {m j : ℕ} (hj : j < m) :
    (∑ i ∈ range m, B ^ i * v i) / B ^ j % B = v j := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hv 0)
  induction j generalizing v m with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : ∑ i ∈ range (m + 1), B ^ i * v i = v 0 + B * ∑ i ∈ range m, B ^ i * v (i + 1) := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp [pow_succ, mul_comm, mul_assoc]
    rw [this, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hv 0)]
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : ∑ i ∈ range (m + 1), B ^ i * v i = v 0 + B * ∑ i ∈ range m, B ^ i * v (i + 1) := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp [pow_succ, mul_comm, mul_assoc]
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hv 0), zero_add]
    exact ih (fun i => hv (i + 1)) (by omega)

/-- Two numbers below B ^ m with the same m digits are equal. -/
theorem eq_of_digits {B m S S' : ℕ} (h : S < B ^ m) (h' : S' < B ^ m)
    (hd : ∀ j < m, S / B ^ j % B = S' / B ^ j % B) : S = S' := by
  induction m generalizing S S' with
  | zero => simp at h h'; omega
  | succ m ih =>
    rw [pow_succ'] at h h'
    have h0 := hd 0 (by omega)
    rw [pow_zero, Nat.div_one, Nat.div_one] at h0
    have h1 : S / B = S' / B := ih (Nat.div_lt_of_lt_mul h) (Nat.div_lt_of_lt_mul h') fun j hj => by
      have := hd (j + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod S B, ← Nat.div_add_mod S' B, h0, h1]

theorem nth_lt {B : ℕ} (hB : 0 < B) {v : Fin n → ℕ} (hv : ∀ i, v i < B) (i : ℕ) : nth v i < B := by
  unfold nth
  split_ifs
  · exact hv _
  · exact hB

theorem nth_val (v : Fin n → ℕ) (i : Fin n) : nth v i = v i := by
  simp [nth]

theorem bitPack_length (b : ℕ) (v : Fin n → ℕ) : (bitPack b v).length = n * b / 8 := by
  simp [bitPack]

theorem bitPack_sum (b : ℕ) (v : Fin n → ℕ) :
    ∑ i, v i * 2 ^ (b * i) = ∑ i ∈ range n, (2 ^ b) ^ i * nth v i := by
  rw [sum_range]
  exact sum_congr rfl fun i _ => by rw [nth_val, pow_mul, mul_comm]

/-- SimpleBitPack into whole bytes determines values of b bits each. -/
theorem bitPack_inj {b : ℕ} (hn : n * b / 8 * 8 = n * b) {v v' : Fin n → ℕ} (hv : ∀ i, v i < 2 ^ b)
    (hv' : ∀ i, v' i < 2 ^ b) (h : bitPack b v = bitPack b v') : v = v' := by
  have hB : 0 < 2 ^ b := by positivity
  have hp : (2 ^ b) ^ n = 256 ^ (n * b / 8) := by
    rw [← pow_mul, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, mul_comm 8, hn, mul_comm]
  have hs : ∑ i ∈ range n, (2 ^ b) ^ i * nth v i = ∑ i ∈ range n, (2 ^ b) ^ i * nth v' i := by
    refine eq_of_digits (B := 256) (hp ▸ sum_lt (nth_lt hB hv) n) (hp ▸ sum_lt (nth_lt hB hv') n) fun j hj => ?_
    have := congrFun (List.ofFn_injective h) ⟨j, hj⟩
    rw [← bitPack_sum, ← bitPack_sum]
    exact congrArg Fin.val this
  funext i
  rw [← nth_val v, ← nth_val v', ← digit_sum (nth_lt hB hv) i.2, ← digit_sum (nth_lt hB hv') i.2, hs]

theorem w1Encode_length (w1 : Vec 6 (ZMod 16)) : (w1Encode w1).length = 768 := by rw [w1Encode_form, bitPack_length]
theorem w1Encode_injective : Injective w1Encode := fun w w' h => by
  have := bitPack_inj (b := 4) (by norm_num) (fun i => ZMod.val_lt (w i)) (fun i => ZMod.val_lt (w' i)) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))
  exact funext fun i => ZMod.val_injective _ (congrFun this i)
theorem encode_length (k : PK) : k.encode.length = 1952 := by
  rw [PK.encode_form, List.length_append, List.length_ofFn, bitPack_length]
theorem encode_inj {k k' : PK} (h : k.encode = k'.encode) : k.rho = k'.rho ∧ k.t1 = k'.t1 := by
  obtain ⟨h1, h2⟩ := List.append_inj ((PK.encode_form _).symm.trans (h.trans (PK.encode_form _))) (by simp)
  refine ⟨List.ofFn_injective h1, funext fun i => Fin.ext ?_⟩
  exact congrFun (bitPack_inj (b := 10) (by norm_num) (fun i => (k.t1 i).isLt) (fun i => (k'.t1 i).isLt) h2) i
theorem take_length {m : ℕ} (o : Out) (hm : m ≤ 256) : (take m o).length = m := by
  simp only [take, List.length_take, List.length_ofFn]; omega
/-- `w₁ ↦ 2 γ₂ w₁` is one to one. -/
theorem spread_injective : Injective fun (w1 : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) => (523776 * (w1 k).val : Fq) :=
  fun w w' h => funext fun k => by
    have a := (Regularity.hi_lo_of (w k) 0 (by omega) (by omega)).1
    have b := (Regularity.hi_lo_of (w' k) 0 (by omega) (by omega)).1
    rw [← a, ← b, show (523776 * (w k).val : Fq) = 523776 * (w' k).val from congrFun h k]

/-! ## What a valid signature solves -/
/-- The `w₁` that Verify recomputes, from the answer `o` of the hash at `c~`. -/
def w1At (k : PK) (s : Sig) (o : Out) : Vec 6 (ZMod 16) := fun i =>
  useHint (s.h i) ((k.A.app s.z - scale (sampleInBall o) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
/-- The recomputed `w₁` is near `A z - c 2^d t₁`. -/
theorem near_w1At (k : PK) (s : Sig) (o : Out) : size (centred ((fun i => (523776 * (w1At k s o i).val : Fq)) -
    (k.A.app s.z - scale (sampleInBall o) (scaleUp k.t1)))) ≤ 523777 := size_useHint _ _
/-- In terms of `t`, the gap is the rounding error plus `c t₀`. -/
theorem gap_eq (a : Rho × Mat) (t : Vec 6 Fq) (s : Sig) (o : Out) (W : Vec 6 Fq) :
    W - (a.2.app s.z - scale (sampleInBall o) t) = (W - (a.2.app s.z - scale (sampleInBall o) (scaleUp (high t)))) +
      scale (sampleInBall o) (modq (low t)) := by
  rw [scaleUp_eq, scale_sub]; abel
/-- The recomputed `w₁` is within `ζ = 724481` of `A z - c t`. -/
theorem solves (a : Rho × Mat) (t : Vec 6 Fq) (s : Sig) (o : Out) :
    size (centred ((fun i => (523776 * (w1At (.of a t) s o i).val : Fq)) - (a.2.app s.z - scale (sampleInBall o) t))) ≤ 724481 := by
  rw [gap_eq]
  have h1 := near_w1At (.of a t) s o
  have h2 := (size_scale_modq o (low t)).trans (Nat.mul_le_mul_left 49 (size_low t))
  exact (size_add _ _).trans (by simp only [PK.of] at h1 ⊢; omega)
end Common.Ladder
