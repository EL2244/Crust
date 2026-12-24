import Aggregate.Inner.Proof.Machine.R3A
import Aggregate.Inner.Proof.Machine.Rank
import Aggregate.Inner.Proof.Machine.W
import Aggregate.Inner.Proof.Verifier.Bot
open Aggregate.Iop.Inner.MachineA

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner

namespace MachineA

section Roots
variable {E : Type} [Field E]

theorem prod_mul_range (a b : ℕ) (F : ℕ → E) :
    ∏ x ∈ range (a * b), F x = ∏ h ∈ range b, ∏ l ∈ range a, F (a * h + l) :=
  sum_mul_range (V := Additive E) a b F

theorem mod_bits (n : ℕ) : ∀ k, n % 2 ^ k = ∑ e ∈ range k, if n.testBit e then 2 ^ e else 0
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [sum_range_succ, ← mod_bits n k, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h]

theorem field_prod {a k : ℕ} (h0 : 0 < a) (hk : k ≤ a) (ha : a * 9 ≤ 512) (B : ℕ → Bool)
    (z : ℕ → E) :
    ∏ x ∈ range 512, (if B x then (if x / a < 9 ∧ x % a < k then z (x / a) ^ 2 ^ (x % a) else 1)
      else 1) = ∏ t ∈ range 9, z t ^ ∑ e ∈ range k, if B (a * t + e) then 2 ^ e else 0 := by
  rw [← prod_subset (range_subset_range.2 ha) fun x _ hx => by
      have : ¬ x / a < 9 := by
        rw [Nat.div_lt_iff_lt_mul h0, mul_comm]; simpa using hx
      simp [this], prod_mul_range]
  refine prod_congr rfl fun t ht => ?_
  rw [← prod_pow_eq_pow_sum, ← prod_subset (range_subset_range.2 hk) fun e he hx => by
      have h1 : (a * t + e) % a = e := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 he)]
      have : ¬ e < k := by simpa using hx
      simp [h1, this]]
  refine prod_congr rfl fun e he => ?_
  have he := mem_range.1 he
  have h1 : (a * t + e) % a = e := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h2 : (a * t + e) / a = t := by
    rw [Nat.mul_add_div h0, Nat.div_eq_of_lt (by omega), add_zero]
  rw [h1, h2, if_pos (⟨mem_range.1 ht, he⟩ : t < 9 ∧ e < k)]
  split_ifs <;> simp

theorem shift_mono {v : ℕ} (hv : v < 9) (η : ℕ → E) (τ : ℕ → ℕ) :
    ∏ t ∈ range 9, (if t + v < 9 then η (t + v) else η (t + v - 9) ^ 2) ^ τ t =
      mono η fun t => if v ≤ t then τ (t - v) else 2 * τ (t + 9 - v) := by
  interval_cases v <;> simp [mono, prod_range_succ, pow_mul] <;> ring

theorem top_bits (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E) (i p : ℕ) :
    top 7 (nibbles data H) i p =
      ∏ x ∈ range 512, if data (8 * p + x / 64) i (x % 64) then H (512 * p + x) else 1 := by
  rw [top_seven, show (512 : ℕ) = 4 * 128 from rfl, prod_mul_range 4 128]
  refine prod_congr rfl fun q hq => ?_
  simp only [nibbles, nibble]
  refine prod_congr rfl fun c hc => ?_
  have hq := mem_range.1 hq
  have hc := mem_range.1 hc
  rw [show 8 * p + (4 * q + c) / 64 = (128 * p + q) / 16 by omega,
    show (4 * q + c) % 64 = 4 * ((128 * p + q) % 16) + c by omega,
    show 4 * 128 * p + (4 * q + c) = 64 * ((128 * p + q) / 16) + 4 * ((128 * p + q) % 16) + c by omega]

end Roots

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) {E : Type} [Field E] [CharP E 2]
  (η : ℕ → E) (b : Tab K)

def dword (π : Fin 2) (g i w : ℕ) : K :=
  if g < 2 ^ M.hb then M.c3 b π 0 (2 ^ M.lm * g + i) w
  else if g < 2 ^ (M.hb + 1) then M.c3 b π 1 (2 ^ M.lm * (g - 2 ^ M.hb) + i) w
  else if g < 2 ^ (M.hb + 1) + 8 then M.c3 b π 0 (M.mult + i) w else 0

noncomputable def data (j i l : ℕ) : Bool :=
  (wordNat M.β (dword M b (if j / 8 < 2 ^ M.cut then 0 else 1) (j / 8 % 2 ^ M.cut) i (j % 8))).testBit l

theorem lr_eq (hM : M.Ok) : M.lr = M.lm + M.hb := by
  have := le_of_block hM.blocks.2.2.2.2.1.2
  unfold Rm.hb; omega

theorem cut_ge : 2 ^ (M.hb + 1) + 8 ≤ 2 ^ M.cut := Nat.le_pow_clog (by norm_num) _

theorem tau_bits (π : Fin 2) (ρ t : ℕ) : M.tau b π ρ t = ∑ e ∈ range 23,
    if (wordNat M.β (M.c3 b π 0 ρ ((32 * t + e) / 64))).testBit ((32 * t + e) % 64) then 2 ^ e
    else 0 := by
  rw [Rm.tau, limb, mod_bits]
  refine sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  rw [Nat.testBit_div_two_pow, show (32 * t + e) / 64 = t / 2 by omega,
    show (32 * t + e) % 64 = e + 32 * (t % 2) by omega]

theorem root_eq (hM : M.Ok) {i g : ℕ} (hi : i < 2 ^ M.lm) (hg : g < 2 ^ M.cut) (π : Fin 2) :
    top 7 (nibbles (data M b) (M.leafH η)) i (2 ^ M.cut * π + g) =
      M.V1 η b π (2 ^ M.lm * g + i) := by
  have hπ : (if 2 ^ M.cut * (π : ℕ) + g < 2 ^ M.cut then (0 : Fin 2) else 1) = π := by
    fin_cases π <;> simp [hg]
  have hmod : (2 ^ M.cut * (π : ℕ) + g) % 2 ^ M.cut = g := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
  have hlr := lr_eq M hM
  have hp : 0 < 2 ^ M.lm := by positivity
  have hdiv : (2 ^ M.lm * g + i) / 2 ^ M.lm = g := by
    rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hi, add_zero]
  have hm : (2 ^ M.lm * g + i) % 2 ^ M.lm = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hlt : ∀ k, 2 ^ M.lm * g + i < 2 ^ (M.lm + k) ↔ g < 2 ^ k := fun k => by
    rw [pow_add, mul_comm (2 ^ M.lm) (2 ^ k), ← Nat.div_lt_iff_lt_mul hp, hdiv]
  have h2 : 2 ^ (M.hb + 1) = 2 * 2 ^ M.hb := by ring
  have h0 : 0 < 2 ^ M.hb := by positivity
  generalize hP : 2 ^ M.cut * (π : ℕ) + g = p at hπ hmod
  have e : ∀ x ∈ range 512, (if data M b (8 * p + x / 64) i (x % 64) then M.leafH η (512 * p + x)
      else 1) = if (wordNat M.β (dword M b π g i (x / 64))).testBit (x % 64) then
        (if 2 ^ M.hb ≤ g ∧ g < 2 ^ (M.hb + 1) then
          (if x / 40 < 9 ∧ x % 40 < M.KB then (η (x / 40) ^ prime π) ^ 2 ^ (x % 40) else 1)
        else if g + 1 - 2 ^ (M.hb + 1) < 9 ∧ x / 32 < 9 ∧ x % 32 < 23 then
          (if x / 32 + (g + 1 - 2 ^ (M.hb + 1)) < 9 then η (x / 32 + (g + 1 - 2 ^ (M.hb + 1)))
            else η (x / 32 + (g + 1 - 2 ^ (M.hb + 1)) - 9) ^ 2) ^ 2 ^ (x % 32) else 1)
      else 1 := fun x hx => by
    have hx := mem_range.1 hx
    simp only [data, Rm.leafH, show (8 * p + x / 64) / 8 = p by omega,
      show (8 * p + x / 64) % 8 = x / 64 by omega, show (512 * p + x) / 512 = p by omega,
      show (512 * p + x) % 512 = x by omega, show (512 * p + x) % 32 = x % 32 by omega, hπ, hmod]
  rw [top_bits, prod_congr rfl e, Rm.V1]
  unfold Rm.baseVec
  simp only [hdiv, hm]
  rw [hlr]
  simp only [show M.lm + M.hb + 1 = M.lm + (M.hb + 1) from rfl, hlt]
  by_cases c1 : g < 2 ^ M.hb
  · have hv : g + 1 - 2 ^ (M.hb + 1) = 0 := by omega
    have c0 : ¬ (2 ^ M.hb ≤ g ∧ g < 2 ^ (M.hb + 1)) := by omega
    simp only [dword, if_pos c1, if_neg c0, hv, add_zero, show (0 : ℕ) < 9 by norm_num, true_and]
    rw [field_prod (a := 32) (k := 23) (by norm_num) (by norm_num) (by norm_num)
      (fun x => (wordNat M.β (M.c3 b π 0 (2 ^ M.lm * g + i) (x / 64))).testBit (x % 64))
      fun t => if t < 9 then η t else η (t - 9) ^ 2]
    exact prod_congr rfl fun t ht => by
      rw [if_pos (mem_range.1 ht)]; beta_reduce; rw [tau_bits]
  · by_cases c2 : g < 2 ^ (M.hb + 1)
    · have c0 : 2 ^ M.hb ≤ g ∧ g < 2 ^ (M.hb + 1) := ⟨by omega, c2⟩
      have hs : 2 ^ M.lm * g + i - 2 ^ (M.lm + M.hb) = 2 ^ M.lm * (g - 2 ^ M.hb) + i := by
        rw [pow_add, Nat.mul_sub]
        have := Nat.mul_le_mul_left (2 ^ M.lm) c0.1
        omega
      simp only [dword, if_neg c1, if_pos c2, if_pos c0, hs]
      rw [field_prod (a := 40) (k := M.KB) (by norm_num) (by have := hM.sizes; omega) (by norm_num)
        (fun x => (wordNat M.β (M.c3 b π 1 (2 ^ M.lm * (g - 2 ^ M.hb) + i) (x / 64))).testBit (x % 64))
        fun t => η t ^ prime π]
      exact prod_congr rfl fun t _ => by rw [pow_mul]; rfl
    · have c0 : ¬ (2 ^ M.hb ≤ g ∧ g < 2 ^ (M.hb + 1)) := fun h => c2 h.2
      by_cases c3 : g + 1 - 2 ^ (M.hb + 1) < 9
      · have c4 : g < 2 ^ (M.hb + 1) + 8 := by omega
        simp only [dword, if_neg c1, if_neg c2, if_neg c0, if_pos c4, c3, true_and, if_true]
        rw [field_prod (a := 32) (k := 23) (by norm_num) (by norm_num) (by norm_num)
          (fun x => (wordNat M.β (M.c3 b π 0 (M.mult + i) (x / 64))).testBit (x % 64))
          (fun t => if t + (g + 1 - 2 ^ (M.hb + 1)) < 9 then η (t + (g + 1 - 2 ^ (M.hb + 1)))
            else η (t + (g + 1 - 2 ^ (M.hb + 1)) - 9) ^ 2), ← shift_mono c3]
        exact prod_congr rfl fun t _ => by rw [tau_bits]
      · simp [if_neg c1, if_neg c2, if_neg c0, c3, mono]

theorem roots_eq (hM : M.Ok) (px : ℕ → E) :
    ext2 M.lm (M.cut + 1) (top (M.cut + 4 + 4 - (M.cut + 1)) (nibbles (data M b) (M.leafH η))) px =
      extHalves M.lv1 px (px M.lv1) (M.V1 η b) := by
  have hr := fun i g hi hg π => root_eq M η b hM (i := i) (g := g) hi hg π
  rw [show M.cut + 4 + 4 - (M.cut + 1) = 7 by omega]
  generalize top 7 (nibbles (data M b) (M.leafH η)) = T at hr ⊢
  rw [ext2_eq, extHalves_flat, show M.lv1 + 1 = M.lm + (M.cut + 1) by rw [Rm.lv1]; omega]
  refine sum_congr rfl fun x hx => ?_
  have hp : 0 < 2 ^ M.lm := by positivity
  have hx : x / 2 ^ M.lm < 2 * 2 ^ M.cut := by
    rw [Nat.div_lt_iff_lt_mul hp]
    calc x < _ := mem_range.1 hx
      _ = _ := by ring
  have hi := Nat.mod_lt x hp
  have hd := Nat.div_add_mod x (2 ^ M.lm)
  have hl : 2 ^ M.lv1 = 2 ^ M.lm * 2 ^ M.cut := by rw [Rm.lv1, pow_add]
  refine congrArg (_ * ·) ?_
  unfold flat
  split_ifs with h
  · have hg : x / 2 ^ M.lm < 2 ^ M.cut := by rw [Nat.div_lt_iff_lt_mul hp, mul_comm, ← hl]; exact h
    have := hr _ _ hi hg 0
    rwa [hd, Fin.val_zero, mul_zero, zero_add] at this
  · have hg : 2 ^ M.cut ≤ x / 2 ^ M.lm := by
      rw [Nat.le_div_iff_mul_le hp, mul_comm, ← hl]; omega
    have := hr _ _ hi (show x / 2 ^ M.lm - 2 ^ M.cut < 2 ^ M.cut by omega) 1
    have e1 : 2 ^ M.cut * ((1 : Fin 2) : ℕ) + (x / 2 ^ M.lm - 2 ^ M.cut) = x / 2 ^ M.lm := by
      rw [Fin.val_one]; omega
    have e2 : 2 ^ M.lm * (x / 2 ^ M.lm - 2 ^ M.cut) + x % 2 ^ M.lm = x - 2 ^ M.lv1 := by
      rw [Nat.mul_sub, hl]
      have := Nat.mul_le_mul_left (2 ^ M.lm) hg
      omega
    rwa [e1, e2] at this

noncomputable def bitsW (bt : ℕ → E) (w : K) : E := ∑ l : Fin 64, eqv 6 bt l * bitE M.β w l

noncomputable def zW (bt : ℕ → E) (y : E) (f : Fin 2 → K) : E :=
  (1 + y) * bitsW M bt (f 0) + y * bitsW M bt (f 1)

noncomputable def regVal (g₀ : ℕ) (p ww bt : ℕ → E) (y : E) : E :=
  ∑ w ∈ range 8, ww w * ∑ e ∈ range (2 ^ M.le), eqv M.le p e * zW M bt y fun π => M.c3 b π g₀ e w

theorem zW_zero (bt : ℕ → E) (y : E) : zW M bt y (fun _ => 0) = 0 := by
  simp [zW, bitsW, bitE_zero]

theorem bitsW_eq (bt : ℕ → E) (w : K) : ∑ l ∈ range 64,
    eqv 6 bt l * (if (wordNat M.β w).testBit l then (1 : E) else 0) = bitsW M bt w := by
  rw [bitsW, ← Fin.sum_univ_eq_sum_range
    (fun l => eqv 6 bt l * if (wordNat M.β w).testBit l then (1 : E) else 0) 64]
  refine sum_congr rfl fun l _ => ?_
  simp only [bitE, R3.wordNat_testBit]

theorem pad_split (hM : M.Ok) {p row q : ℕ → E} (h1 : ∀ k < M.lm, p k = row k)
    (h2 : ∀ k < M.hb, p (M.lm + k) = q k) (h3 : ∀ k, M.lr ≤ k → p k = 0) (F : ℕ → E) :
    ∑ e ∈ range (2 ^ M.le), eqv M.le p e * F e = ∑ h ∈ range (2 ^ M.hb), eqv M.hb q h *
      ∑ i ∈ range (2 ^ M.lm), eqv M.lm row i * F (2 ^ M.lm * h + i) := by
  rw [sum_eqv_pad hM.sizes.2.1 (y := p) (fun _ _ => rfl) (fun k hk _ => h3 k hk), lr_eq M hM,
    sum_eqv_add]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eqv_congr h1 i, eqv_congr h2 h]; ring

theorem eqv_zero_tail {a c : ℕ} (p : ℕ → E) :
    eqv (c - a) (drop a p) 0 = ∏ j ∈ Ico a c, (1 + p j) := by
  rw [prod_Ico_eq_prod_range]; simp [eqv, drop]

theorem eqv_one_tail {a c : ℕ} (h : a + 1 ≤ c) (p : ℕ → E) :
    eqv (c - a) (drop a p) 1 = p a * ∏ j ∈ Ico (a + 1) c, (1 + p j) := by
  rw [prod_Ico_eq_prod_range, show c - a = (c - (a + 1)) + 1 by omega, eqv, prod_range_succ',
    mul_comm]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  have : (1 : ℕ).testBit (k + 1) = false := by simp [Nat.testBit_succ]
  simp only [this, drop]
  rw [if_neg (by simp), show a + (k + 1) = a + 1 + k by omega]

theorem sum_eight (F : ℕ → E) (a : ℕ) :
    ∑ i ∈ Ico 1 9, F (a + i - 1) = ∑ r ∈ range (2 ^ 3), F (a + r) := by
  rw [sum_Ico_eq_sum_range, show 9 - 1 = 2 ^ 3 by norm_num]
  exact sum_congr rfl fun r _ => by rw [show a + (1 + r) - 1 = a + r by omega]

theorem groups_eq (hM : M.Ok) (row pg bt : ℕ → E) (y : E) (w : ℕ) {e₁ e₂ : ℕ → E}
    (h1 : e₁ = fun k => if k < M.lm then row k else if k < M.lr then pg (k - M.lm) else 0)
    (h2 : e₂ = fun k => if k < M.lm then row k
      else if k < M.lr then bitsOf (M.mult >>> M.lm) (k - M.lm) else 0) :
    ∑ g ∈ range (2 ^ M.cut), eqv M.cut pg g *
        ∑ i ∈ range (2 ^ M.lm), eqv M.lm row i * zW M bt y (fun π => dword M b π g i w) =
      (∑ e ∈ range (2 ^ M.le), eqv M.le e₁ e * zW M bt y fun π => M.c3 b π 0 e w) *
          ∏ j ∈ Ico M.hb M.cut, (1 + pg j) +
        (∑ e ∈ range (2 ^ M.le), eqv M.le e₁ e * zW M bt y fun π => M.c3 b π 1 e w) *
          (pg M.hb * ∏ j ∈ Ico (M.hb + 1) M.cut, (1 + pg j)) +
        (∑ e ∈ range (2 ^ M.le), eqv M.le e₂ e * zW M bt y fun π => M.c3 b π 0 e w) *
          ∑ i ∈ Ico 1 9, eqv M.cut pg (2 ^ (M.hb + 1) + i - 1) := by
  have hlr := lr_eq M hM
  have hc := cut_ge M
  have h2p : 2 ^ (M.hb + 1) = 2 * 2 ^ M.hb := by ring
  have h0 : 0 < 2 ^ M.hb := by positivity
  have hcut : M.hb + 1 ≤ M.cut := le_of_block (f := 0) (by omega)
  obtain ⟨md, mb⟩ := hM.blocks.2.2.2.2.1
  have hq : M.mult >>> M.lm < 2 ^ M.hb := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ M.lm) ?_
    rw [shift_of_dvd md, ← pow_add, ← hlr]
    have : 0 < 2 ^ M.lm := by positivity
    omega
  have a1 : ∀ k < M.lm, e₁ k = row k := fun k hk => by simp [h1, hk]
  have a2 : ∀ k < M.hb, e₁ (M.lm + k) = pg k := fun k hk => by
    simp [h1, show M.lm + k < M.lr by omega]
  have a3 : ∀ k, M.lr ≤ k → e₁ k = 0 := fun k hk => by
    simp [h1, show ¬ k < M.lm by omega, show ¬ k < M.lr by omega]
  have b1 : ∀ k < M.lm, e₂ k = row k := fun k hk => by simp [h2, hk]
  have b2 : ∀ k < M.hb, e₂ (M.lm + k) = bitsOf (M.mult >>> M.lm) k := fun k hk => by
    simp [h2, show M.lm + k < M.lr by omega]
  have b3 : ∀ k, M.lr ≤ k → e₂ k = 0 := fun k hk => by
    simp [h2, show ¬ k < M.lm by omega, show ¬ k < M.lr by omega]
  rw [pad_split M hM a1 a2 a3, pad_split M hM a1 a2 a3, pad_split M hM b1 b2 b3, sum_eqv_bits hq,
    shift_of_dvd md]
  set Y : ℕ → ℕ → E := fun r x => ∑ i ∈ range (2 ^ M.lm), eqv M.lm row i *
    zW M bt y fun π => M.c3 b π r (x + i) w with hY
  have s1 := ext_block (m := M.cut) (f := 0) (l := M.hb) (dvd_zero _) (by omega) pg
    fun g => Y 0 (2 ^ M.lm * g)
  have s2 := ext_block (m := M.cut) (f := 2 ^ M.hb) (l := M.hb) dvd_rfl (by omega) pg
    fun g => Y 1 (2 ^ M.lm * (g - 2 ^ M.hb))
  have s3 := sum_block (m := M.cut) (f := 2 ^ (M.hb + 1)) (l := 3) (by omega)
    fun g => eqv M.cut pg g * Y 0 M.mult
  rw [Nat.zero_shiftRight, eqv_zero_tail] at s1
  rw [Nat.shiftRight_eq_div_pow, Nat.div_self h0, eqv_one_tail hcut] at s2
  simp only [zero_add, Nat.add_sub_cancel_left] at s1 s2
  rw [sum_eight (eqv M.cut pg), mul_comm _ (∏ j ∈ Ico M.hb M.cut, _), mul_comm _ (pg M.hb * _), ← s1, ← s2,
    mul_comm _ (∑ r ∈ range (2 ^ 3), _), sum_mul, ← s3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  simp only [Rm.In, dword, hY]
  by_cases c1 : g < 2 ^ M.hb
  · simp [c1, show ¬ 2 ^ M.hb ≤ g by omega, show ¬ 2 ^ (M.hb + 1) ≤ g by omega]
  · by_cases c2 : g < 2 ^ (M.hb + 1)
    · simp [c1, c2, show 2 ^ M.hb ≤ g by omega, show g < 2 ^ M.hb + 2 ^ M.hb by omega,
        show ¬ 2 ^ (M.hb + 1) ≤ g by omega]
    · by_cases c3 : g < 2 ^ (M.hb + 1) + 8
      · simp [c1, c2, c3, show ¬ g < 2 ^ M.hb + 2 ^ M.hb by omega, show 2 ^ (M.hb + 1) ≤ g by omega]
      · simp [c1, c2, c3, show ¬ g < 2 ^ M.hb + 2 ^ M.hb by omega, zW_zero]

theorem split_eq (hM : M.Ok) (o : BotOut E) {e₁ e₂ : ℕ → E}
    (h1 : e₁ = fun k => if k < M.lm then o.row k
      else if k < M.lr then drop 3 o.word (k - M.lm) else 0)
    (h2 : e₂ = fun k => if k < M.lm then o.row k
      else if k < M.lr then bitsOf (M.mult >>> M.lm) (k - M.lm) else 0) :
    o.BitHolds M.lm (M.cut + 4) (data M b) ↔
      regVal M b 0 e₁ (eqv 3 o.word) o.bit (drop 3 o.word M.cut) *
          ∏ j ∈ Ico M.hb M.cut, (1 + drop 3 o.word j) +
        regVal M b 1 e₁ (eqv 3 o.word) o.bit (drop 3 o.word M.cut) *
          (drop 3 o.word M.hb * ∏ j ∈ Ico (M.hb + 1) M.cut, (1 + drop 3 o.word j)) +
        regVal M b 0 e₂ (eqv 3 o.word) o.bit (drop 3 o.word M.cut) *
          ∑ i ∈ Ico 1 9, eqv M.cut (drop 3 o.word) (2 ^ (M.hb + 1) + i - 1) = o.value := by
  unfold BotOut.BitHolds
  refine Eq.congr_left ?_
  simp only [regVal, sum_mul (range 8), mul_assoc (eqv 3 o.word _), ← sum_add_distrib, ← mul_add,
    ← groups_eq M b hM o.row (drop 3 o.word) o.bit (drop 3 o.word M.cut) _ h1 h2]
  have e : ∀ i, ∑ j ∈ range (2 ^ (M.cut + 4)), ∑ l ∈ range 64, eqv M.lm o.row i *
      eqv (M.cut + 4) o.word j * eqv 6 o.bit l * (if data M b j i l then (1 : E) else 0) =
      ∑ w ∈ range 8, ∑ g ∈ range (2 ^ M.cut), eqv 3 o.word w * (eqv M.cut (drop 3 o.word) g *
        (eqv M.lm o.row i * zW M o.bit (drop 3 o.word M.cut) fun π => dword M b π g i w)) := by
    intro i
    have e1 : ∀ j, ∑ l ∈ range 64, eqv M.lm o.row i * eqv (M.cut + 4) o.word j * eqv 6 o.bit l *
        (if data M b j i l then (1 : E) else 0) = eqv (M.cut + 4) o.word j * (eqv M.lm o.row i *
          bitsW M o.bit (dword M b (if j / 8 < 2 ^ M.cut then 0 else 1) (j / 8 % 2 ^ M.cut) i
            (j % 8))) := fun j => by
      rw [← bitsW_eq, mul_sum, mul_sum]
      exact sum_congr rfl fun l _ => by unfold data; ring
    simp only [e1]
    rw [show M.cut + 4 = 3 + (M.cut + 1) by omega, sum_eqv_add, sum_pow_succ, sum_comm]
    refine sum_congr rfl fun g hg => ?_
    have hg := mem_range.1 hg
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    have hw : w < 8 := mem_range.1 hw
    change _ * eqv (M.cut + 1) (drop 3 o.word) _ * _ + _ * eqv (M.cut + 1) (drop 3 o.word) _ * _ = _
    rw [eqv_low hg, eqv_high hg, show (2 ^ 3 * g + w) / 8 = g by omega,
      show (2 ^ 3 * g + w) % 8 = w by omega,
      show (2 ^ 3 * (2 ^ M.cut + g) + w) / 8 = 2 ^ M.cut + g by omega,
      show (2 ^ 3 * (2 ^ M.cut + g) + w) % 8 = w by omega, if_pos hg, if_neg (by omega),
      Nat.add_mod_left, Nat.mod_eq_of_lt hg, zW]
    ring
  simp only [e, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_comm

theorem tree4_doomed [Fintype E] {nr np w : ℕ} {κ : ℚ} (d : ℕ → ℕ → ℕ → Bool) (H : ℕ → E)
    (st : E × (ℕ → E)) (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (hp : np ≤ w + 4)
    (hκ : 4 / (Fintype.card E : ℚ) ≤ κ)
    (h : st.1 ≠ ext2 nr np (top (w + 4 - np) (nibbles d H)) st.2) :
    Doomed (ENNReal.ofReal κ) (fun o => o.BitHolds nr w d ∧ o.TableHolds w H) (tree4 nr np w st) :=
  tree4_sound E nr np w κ d H st h3 h2 hp hκ h

variable [Algebra K E]

theorem one_holds (hM : M.Ok) {g : ℕ} (hg : g < 4) (p ww bt : ℕ → E) (y val : E) :
    (M.onC3 (M.region g p ww) (eqv 6 bt) y p val).Holds M.β M.grp b ↔
      regVal M b g p ww bt y = val := M.region_holds hM b hg p ww _ y val

theorem two_holds (hM : M.Ok) (p ww bt : ℕ → E) (y z val : E) :
    (M.onC3 (fun x => M.region 0 p ww x + z * M.region 1 p ww x) (eqv 6 bt) y p val).Holds
      M.β M.grp b ↔ regVal M b 0 p ww bt y + z * regVal M b 1 p ww bt y = val := by
  have h := fun g hg => (one_holds M b hM (g := g) hg p ww bt y _).1
    ((onC3_owes M b (M.region g p ww) (eqv 6 bt) y p _ hM).2 rfl)
  rw [onC3_owes M b _ _ _ _ _ hM, h 0 (by norm_num), h 1 (by norm_num)]
  refine Eq.congr_left ?_
  simp only [mul_sum (range _) _ z, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end MachineA

open Aggregate.Iop.Inner.MachineA in
theorem r6_owes (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
    [CharP E 2] : R6Owes K E := by
  intro M η b px uv hM
  have h3 : 3 ≤ M.lm := hM.sizes.2.2.2.1
  unfold Rm.r6
  refine ⟨fun κ hκ hne => ?_, fun δ h0 hδ h => ?_⟩
  · have hs := tree4_doomed (np := M.cut + 1) (w := M.cut + 4) (data M b) (M.leafH η) (uv + 1, px)
      h3 (by omega) (by omega) (MachineA.small_le hκ (by norm_num))
      (by rw [roots_eq M η b hM]; exact hne)
    generalize tree4 M.lm (M.cut + 1) (M.cut + 4) (uv + 1, px) = p at hs ⊢
    refine Doomed.bind (fun o ho => ?_) hs
    refine doomed_check.2 fun ht v => ?_
    have hb := fun e => ho ⟨(split_eq M b hM o rfl rfl).2 e, ht⟩
    set e₁ : ℕ → E := fun k => if k < M.lm then o.row k
      else if k < M.lr then drop 3 o.word (k - M.lm) else 0
    set T₀ := regVal M b 0 e₁ (eqv 3 o.word) o.bit (drop 3 o.word M.cut)
    set T₁ := regVal M b 1 e₁ (eqv 3 o.word) o.bit (drop 3 o.word M.cut)
    by_cases hv : T₀ ≠ v.1 ∨ T₁ ≠ v.2.1
    · refine doomed_draw_of {y : E | T₀ + y * T₁ = v.1 + y * v.2.1}
        ((chance_line hv).trans (MachineA.small_le hκ (by norm_num))) fun y hy => ?_
      exact doomed_check.2 fun _ => doomed_ret.2 fun hB => hy ((two_holds M b hM _ _ _ _ _ _).1 hB.1)
    · rw [not_or, not_not, not_not] at hv
      refine R3.all_draw fun y => doomed_check.2 fun hc => doomed_ret.2 fun hB => hb ?_
      rw [hv.1, hv.2, (one_holds M b hM (by norm_num) _ _ _ _ _).1 hB.2]
      exact hc
  · have hs := tree4_live (np := M.cut + 1) (w := M.cut + 4) (data M b) (M.leafH η) (uv + 1, px)
      h3 (by omega) (by omega) h0 hδ (by rw [roots_eq M η b hM]; exact h)
    generalize tree4 M.lm (M.cut + 1) (M.cut + 4) (uv + 1, px) = p at hs ⊢
    refine nd_bind (fun o ho => ?_) hs
    refine nd_check ho.2 (nd_send (_, _, _) (nd_draw Set.univ h0
      (by rw [chance_univ]; exact MachineA.lt_one_of hδ) fun y _ =>
        nd_check ((split_eq M b hM o rfl rfl).1 ho.1) fun hd => hd
          ⟨(two_holds M b hM _ _ _ _ _ _).2 rfl, (one_holds M b hM (by norm_num) _ _ _ _ _).2 rfl⟩))

end Aggregate.Iop.Inner
