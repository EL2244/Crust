import Aggregate.Inner.Statement.Machine

open Finset

namespace Aggregate.Iop.Fidelity.Rows.Table

open Aggregate.Iop.Inner

variable {E : Type} [Field E]

def tens (n : ℕ) (z o : ℕ → E) (x : ℕ) : E := ∏ b ∈ range n, if x.testBit b then o b else z b

def from' (a : ℕ) (f : ℕ → E) : ℕ → E := fun k => f (a + k)

theorem sum_pow_split {V : Type} [AddCommMonoid V] (a b : ℕ) (F : ℕ → V) :
    ∑ x ∈ range (2 ^ (a + b)), F x = ∑ h ∈ range (2 ^ b), ∑ l ∈ range (2 ^ a), F (2 ^ a * h + l) := by
  rw [pow_add, mul_comm]
  induction 2 ^ b with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_comm n]

theorem tens_split {a l : ℕ} (hl : l < 2 ^ a) (b h : ℕ) (z o : ℕ → E) :
    tens (a + b) z o (2 ^ a * h + l) = tens a z o l * tens b (from' a z) (from' a o) h := by
  unfold tens
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [Nat.testBit_two_pow_mul_add _ hl, if_pos (mem_range.1 hk)]
  · exact prod_congr rfl fun k _ => by
      rw [Nat.testBit_two_pow_mul_add _ hl, if_neg (show ¬ a + k < a by omega), Nat.add_sub_cancel_left]
      rfl

theorem tens_zero_arg (n : ℕ) (z o : ℕ → E) : tens n z o 0 = ∏ b ∈ range n, z b := by
  simp [tens]

theorem tens_one_arg (n : ℕ) (z o : ℕ → E) :
    tens (n + 1) z o 1 = o 0 * ∏ b ∈ range n, z (b + 1) := by
  rw [tens, prod_range_succ']
  simp [Nat.testBit_succ, mul_comm]

theorem tens_one (z o : ℕ → E) (h : ℕ) (hh : h < 2) : tens 1 z o h = if h = 0 then z 0 else o 0 := by
  interval_cases h <;> simp [tens]

theorem sum_tens (n : ℕ) (z o : ℕ → E) :
    ∑ x ∈ range (2 ^ n), tens n z o x = ∏ b ∈ range n, (z b + o b) := by
  induction n generalizing z o with
  | zero => simp [tens]
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega, sum_pow_split 1 n]
    simp only [pow_one]
    have : ∀ h ∈ range (2 ^ n), ∑ l ∈ range 2, tens (1 + n) z o (2 * h + l) =
        (z 0 + o 0) * tens n (from' 1 z) (from' 1 o) h := fun h _ => by
      rw [sum_range_succ, sum_range_one, show 2 = 2 ^ 1 from rfl,
        tens_split (by norm_num : (0 : ℕ) < 2 ^ 1), tens_split (by norm_num : (1 : ℕ) < 2 ^ 1),
        tens_one _ _ 0 (by norm_num), tens_one _ _ 1 (by norm_num)]
      simp; ring
    rw [sum_congr rfl this, ← mul_sum, ih, add_comm 1 n, prod_range_succ']
    simp [from', add_comm, mul_comm]

theorem eqv_mul_eqv (n : ℕ) (p q : ℕ → E) (x : ℕ) :
    eqv n p x * eqv n q x = tens n (fun b => (1 + p b) * (1 + q b)) (fun b => p b * q b) x := by
  unfold eqv tens
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun b _ => by split_ifs <;> rfl

variable [CharP E 2]

theorem add_self' (a : E) : a + a = 0 := CharTwo.add_self_eq_zero a

def nib (rb : ℕ → E) (bits : ℕ) (x : E) (i : ℕ) : E :=
  ∏ b ∈ range 4, (rb b * (if 4 * i + b < bits then x ^ 2 ^ (4 * i + b) else 1) + 1) +
    ∏ b ∈ range 4, (1 + rb b)

def lane (L bits : ℕ) (x : ℕ → E) (y : ℕ) : E :=
  if y / (4 * L) < 9 ∧ y % (4 * L) < bits then x (y / (4 * L)) ^ 2 ^ (y % (4 * L)) else 1

theorem lane_sum (W : ℕ → E) (rb : ℕ → E) (x : ℕ → E) {L bits k : ℕ} (hL0 : 0 < L) (hL : 9 * L ≤ 128)
    (hk : bits ≤ 4 * k) (hkL : k ≤ L) :
    ∑ p ∈ range 128, W p * (∏ b ∈ range 4, (1 + rb b * lane L bits x (4 * p + b)) +
      ∏ b ∈ range 4, (1 + rb b)) =
    ∑ t ∈ range 9, ∑ i ∈ range k, W (L * t + i) * nib rb bits (x t) i := by
  rw [show 128 = 9 * L + (128 - 9 * L) by omega, sum_range_add]
  have tail : ∀ j ∈ range (128 - 9 * L), W (9 * L + j) * (∏ b ∈ range 4,
      (1 + rb b * lane L bits x (4 * (9 * L + j) + b)) + ∏ b ∈ range 4, (1 + rb b)) = 0 := by
    intro j _
    have : ∀ b ∈ range 4, lane L bits x (4 * (9 * L + j) + b) = 1 := fun b hb => by
      have hb := mem_range.1 hb
      rw [lane, if_neg]; rintro ⟨h, -⟩
      have : 9 ≤ (4 * (9 * L + j) + b) / (4 * L) :=
        (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
      omega
    rw [prod_congr rfl fun b hb => by rw [this b hb, mul_one], add_self', mul_zero]
  rw [sum_congr rfl tail, sum_const_zero, add_zero]
  rw [show 9 * L = L * 9 by ring]
  have split : ∀ F : ℕ → E, ∑ p ∈ range (L * 9), F p = ∑ t ∈ range 9, ∑ i ∈ range L, F (L * t + i) := by
    intro F
    induction 9 with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
  rw [split]
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  rw [show L = k + (L - k) by omega, sum_range_add]
  have hi0 : ∀ i ∈ range (L - k), W ((k + (L - k)) * t + (k + i)) * (∏ b ∈ range 4,
      (1 + rb b * lane (k + (L - k)) bits x (4 * ((k + (L - k)) * t + (k + i)) + b)) +
      ∏ b ∈ range 4, (1 + rb b)) = 0 := by
    intro i hi
    have hi := mem_range.1 hi
    have : ∀ b ∈ range 4, lane (k + (L - k)) bits x (4 * ((k + (L - k)) * t + (k + i)) + b) = 1 :=
      fun b hb => by
        have hb := mem_range.1 hb
        rw [lane, if_neg]; rintro ⟨-, h⟩
        rw [show 4 * ((k + (L - k)) * t + (k + i)) + b = (4 * (k + i) + b) + 4 * (k + (L - k)) * t by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h
        omega
    rw [prod_congr rfl fun b hb => by rw [this b hb, mul_one], add_self', mul_zero]
  rw [sum_congr rfl hi0, sum_const_zero, add_zero, show k + (L - k) = L by omega]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  congr 1
  unfold nib
  congr 1
  refine prod_congr rfl fun b hb => ?_
  have hb := mem_range.1 hb
  have e : 4 * (L * t + i) + b = (4 * i + b) + 4 * L * t := by ring
  have hd : (4 * (L * t + i) + b) / (4 * L) = t := by
    rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hm : (4 * (L * t + i) + b) % (4 * L) = 4 * i + b := by
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [lane, hd, hm]
  by_cases hc : 4 * i + b < bits
  · rw [if_pos ⟨ht, hc⟩, if_pos hc]; ring
  · rw [if_neg (fun h => hc h.2), if_neg hc]; ring

omit [CharP E 2] in
theorem group_sum {hb c : ℕ} (hc : 2 ^ (hb + 1) + 8 ≤ 2 ^ c) (z o I : ℕ → E) (a b : E) (s : ℕ → E)
    (h0 : ∀ g < 2 ^ hb, I g = a) (h1 : ∀ g < 2 ^ hb, I (2 ^ hb + g) = b)
    (h2 : ∀ v < 8, I (2 ^ (hb + 1) + v) = s v) (h3 : ∀ j, I (2 ^ (hb + 1) + 8 + j) = 0) :
    ∑ g ∈ range (2 ^ c), tens c z o g * I g =
      (∏ j ∈ range hb, (z j + o j)) * (∏ j ∈ range (c - (hb + 1)), z (hb + 1 + j)) * (z hb * a + o hb * b) +
        ∑ v ∈ range 8, tens c z o (2 ^ (hb + 1) + v) * s v := by
  have lt : hb + 1 ≤ c := by
    by_contra h
    have : 2 ^ c ≤ 2 ^ (hb + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le lt
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hc
  have e2 : 2 ^ (hb + 1) = 2 ^ hb + 2 ^ hb := by rw [pow_succ]; omega
  have sh (j : ℕ) : hb + (j + 1) = hb + 1 + j := by omega
  have cut (e g : ℕ) (hg : g < 2 ^ hb) : tens (hb + 1 + r) z o (2 ^ hb * e + g) =
      tens hb z o g * tens (r + 1) (from' hb z) (from' hb o) e := by
    rw [show hb + 1 + r = hb + (r + 1) by omega, tens_split hg]
  have p0 : ∑ g ∈ range (2 ^ hb), tens (hb + 1 + r) z o g * I g =
      (∏ j ∈ range hb, (z j + o j)) * (∏ j ∈ range r, z (hb + 1 + j)) * (z hb * a) := by
    rw [← sum_tens, sum_mul, sum_mul]
    refine sum_congr rfl fun g hg => ?_
    have := cut 0 g (mem_range.1 hg)
    rw [mul_zero, zero_add, tens_zero_arg, prod_range_succ'] at this
    rw [this, h0 g (mem_range.1 hg)]
    rw [prod_congr rfl fun j _ => (congrArg z (sh j)).symm]
    simp only [from', add_zero]; ring
  have p1 : ∑ g ∈ range (2 ^ hb), tens (hb + 1 + r) z o (2 ^ hb + g) * I (2 ^ hb + g) =
      (∏ j ∈ range hb, (z j + o j)) * (∏ j ∈ range r, z (hb + 1 + j)) * (o hb * b) := by
    rw [← sum_tens, sum_mul, sum_mul]
    refine sum_congr rfl fun g hg => ?_
    have := cut 1 g (mem_range.1 hg)
    rw [mul_one, tens_one_arg] at this
    rw [this, h1 g (mem_range.1 hg)]
    rw [prod_congr rfl fun j _ => (congrArg z (sh j)).symm]
    simp only [from', add_zero]; ring
  have p01 : ∑ g ∈ range (2 ^ (hb + 1)), tens (hb + 1 + r) z o g * I g =
      (∏ j ∈ range hb, (z j + o j)) * (∏ j ∈ range r, z (hb + 1 + j)) * (z hb * a + o hb * b) := by
    rw [e2, sum_range_add, p0, p1]; ring
  rw [hq, sum_range_add, sum_range_add, p01, Nat.add_sub_cancel_left,
    sum_eq_zero (s := range q) fun j _ => by rw [h3, mul_zero], add_zero]
  congr 1
  exact sum_congr rfl fun v hv => by rw [h2 v (mem_range.1 hv)]

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) (η rb z o : ℕ → E)

def zb (u : ℕ) : E := if u < 9 then η u else η (u - 9) ^ 2

def sB (v : ℕ) : E :=
  ∑ t ∈ range 9, ∑ i ∈ range 6, tens 7 z o (8 * t + i) * nib rb 23 (zb η (t + v)) i
def sK (π : Fin 2) : E :=
  ∑ t ∈ range 9, ∑ i ∈ range ((M.KB + 3) / 4), tens 7 z o (10 * t + i) * nib rb M.KB (η t ^ prime π) i

def inner (π g : ℕ) : E :=
  ∑ p ∈ range 128, tens 7 z o p * (∏ b ∈ range 4,
    (1 + rb b * M.leafH η (4 * (2 ^ 7 * (2 ^ M.cut * π + g) + p) + b)) + ∏ b ∈ range 4, (1 + rb b))

omit [CharP E 2] in
theorem leaf_at (π : Fin 2) {g p b : ℕ} (hg : g < 2 ^ M.cut) (hp : p < 128) (hb : b < 4) :
    M.leafH η (4 * (2 ^ 7 * (2 ^ M.cut * π + g) + p) + b) =
      if 2 ^ M.hb ≤ g ∧ g < 2 ^ (M.hb + 1) then lane 10 M.KB (fun t => η t ^ prime π) (4 * p + b)
      else if g + 1 - 2 ^ (M.hb + 1) < 9 then
        lane 8 23 (fun t => zb η (t + (g + 1 - 2 ^ (M.hb + 1)))) (4 * p + b) else 1 := by
  have hπ : (if 2 ^ M.cut * π + g < 2 ^ M.cut then (0 : Fin 2) else 1) = π := by
    fin_cases π <;> simp [hg]
  have hm : (2 ^ M.cut * π + g) % 2 ^ M.cut = g := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
  generalize 2 ^ M.cut * π + g = G at hπ hm
  have e1 : (4 * (2 ^ 7 * G + p) + b) / 512 = G := by omega
  have e2 : (4 * (2 ^ 7 * G + p) + b) % 512 = 4 * p + b := by omega
  have e3 : (4 * (2 ^ 7 * G + p) + b) % 32 = (4 * p + b) % 32 := by omega
  simp only [Rm.leafH, e1, e2, e3, hπ, hm, lane, zb]
  split_ifs <;> first | rfl | omega

theorem inner_eq (hK : M.KB ≤ 40) (π : Fin 2) {g : ℕ} (hg : g < 2 ^ M.cut) :
    inner M η rb z o π g = if 2 ^ M.hb ≤ g ∧ g < 2 ^ (M.hb + 1) then sK M η rb z o π
      else if g + 1 - 2 ^ (M.hb + 1) < 9 then sB η rb z o (g + 1 - 2 ^ (M.hb + 1)) else 0 := by
  have e (F : ℕ → E) (h : ∀ p < 128, ∀ b < 4,
      M.leafH η (4 * (2 ^ 7 * (2 ^ M.cut * π + g) + p) + b) = F (4 * p + b)) :
      inner M η rb z o π g = ∑ p ∈ range 128, tens 7 z o p *
        (∏ b ∈ range 4, (1 + rb b * F (4 * p + b)) + ∏ b ∈ range 4, (1 + rb b)) :=
    sum_congr rfl fun p hp => by
      rw [prod_congr rfl fun b hb => by rw [h p (mem_range.1 hp) b (mem_range.1 hb)]]
  split_ifs with h1 h2
  · rw [e _ fun p hp b hb => by rw [leaf_at M η π hg hp hb, if_pos h1]]
    exact lane_sum _ _ _ (by norm_num) (by norm_num) (by omega) (by omega)
  · rw [e _ fun p hp b hb => by rw [leaf_at M η π hg hp hb, if_neg h1, if_pos h2]]
    exact lane_sum _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [e (fun _ => 1) fun p hp b hb => by rw [leaf_at M η π hg hp hb, if_neg h1, if_neg h2]]
    simp [add_self']

omit [CharP E 2] in
theorem cut_le : 2 ^ (M.hb + 1) + 8 ≤ 2 ^ M.cut := Nat.le_pow_clog (by norm_num) _

def lowWeight : E :=
  (∏ j ∈ range M.hb, (z (7 + j) + o (7 + j))) * ∏ j ∈ range (M.cut - (M.hb + 1)), z (7 + (M.hb + 1 + j))

theorem half_sum (hK : M.KB ≤ 40) (π : Fin 2) :
    ∑ g ∈ range (2 ^ M.cut), tens M.cut (from' 7 z) (from' 7 o) g * inner M η rb z o π g =
      lowWeight M z o * (z (7 + M.hb) * sB η rb z o 0 + o (7 + M.hb) * sK M η rb z o π) +
        ∑ v ∈ range 8, tens M.cut (from' 7 z) (from' 7 o) (2 ^ (M.hb + 1) + v) * sB η rb z o (v + 1) := by
  have e2 : 2 ^ (M.hb + 1) = 2 ^ M.hb + 2 ^ M.hb := by rw [pow_succ]; omega
  rw [sum_congr rfl fun g hg => by rw [inner_eq M η rb z o hK π (mem_range.1 hg)]]
  refine group_sum (cut_le M) _ _ _ _ _ (fun v => sB η rb z o (v + 1)) (fun g hg => ?_) (fun g hg => ?_)
    (fun v hv => ?_) fun j => ?_
  · rw [if_neg (by omega), show g + 1 - 2 ^ (M.hb + 1) = 0 by omega, if_pos (by norm_num)]
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), show 2 ^ (M.hb + 1) + v + 1 - 2 ^ (M.hb + 1) = v + 1 by omega, if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]

theorem table_sum (hK : M.KB ≤ 40) :
    ∑ x ∈ range (2 ^ (M.cut + 4 + 4)), tens (M.cut + 4 + 4) z o x *
        ∏ b ∈ range 4, (1 + rb b * M.leafH η (4 * x + b)) =
      (z (7 + M.cut) + o (7 + M.cut)) *
        ((∏ j ∈ range 7, (z j + o j)) * (∏ j ∈ range M.cut, (z (7 + j) + o (7 + j))) *
            ∏ b ∈ range 4, (1 + rb b) +
          lowWeight M z o * z (7 + M.hb) * sB η rb z o 0 + lowWeight M z o * o (7 + M.hb) * sK M η rb z o 0 +
          ∑ v ∈ range 8, tens M.cut (from' 7 z) (from' 7 o) (2 ^ (M.hb + 1) + v) * sB η rb z o (v + 1)) +
      lowWeight M z o * o (7 + M.hb) * o (7 + M.cut) * (sK M η rb z o 0 + sK M η rb z o 1) := by
  have e : M.cut + 4 + 4 = 7 + (M.cut + 1) := by omega
  have s1 : ∀ (x : ℕ) (N : E), tens (7 + (M.cut + 1)) z o x * N = tens (7 + (M.cut + 1)) z o x *
      (∏ b ∈ range 4, (1 + rb b)) + tens (7 + (M.cut + 1)) z o x * (N + ∏ b ∈ range 4, (1 + rb b)) :=
    fun x N => by
      linear_combination (-tens (7 + (M.cut + 1)) z o x) * add_self' (∏ b ∈ range 4, (1 + rb b))
  have s2 : ∑ x ∈ range (2 ^ (7 + (M.cut + 1))), tens (7 + (M.cut + 1)) z o x *
      (∏ b ∈ range 4, (1 + rb b * M.leafH η (4 * x + b)) + ∏ b ∈ range 4, (1 + rb b)) =
      ∑ π ∈ range 2, (if π = 0 then z (7 + M.cut) else o (7 + M.cut)) *
        ∑ g ∈ range (2 ^ M.cut), tens M.cut (from' 7 z) (from' 7 o) g * inner M η rb z o π g := by
    rw [sum_pow_split 7, sum_pow_split M.cut 1, pow_one]
    refine sum_congr rfl fun π hπ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [inner, mul_sum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [tens_split (mem_range.1 hp), tens_split (mem_range.1 hg), tens_one _ _ π (mem_range.1 hπ)]
    simp only [from', add_zero]; ring
  have h0 := half_sum M η rb z o hK 0
  have h1 := half_sum M η rb z o hK 1
  rw [e, sum_congr rfl fun x _ => s1 x _, sum_add_distrib, ← sum_mul, sum_tens, s2, sum_range_succ,
    sum_range_one, if_pos rfl, if_neg one_ne_zero, prod_range_add, prod_range_succ _ M.cut]
  rw [Fin.val_zero] at h0
  rw [Fin.val_one] at h1
  rw [h0, h1]
  linear_combination (-(lowWeight M z o * o (7 + M.hb) * o (7 + M.cut))) * add_self' (sK M η rb z o 0)

end Aggregate.Iop.Fidelity.Rows.Table
