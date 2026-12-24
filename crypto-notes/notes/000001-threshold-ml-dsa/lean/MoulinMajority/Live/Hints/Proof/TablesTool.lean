import Moulin.Proof.Nonce.TabOps
/-! # Powers of a polynomial by packed arithmetic

The first n coefficients of a polynomial, times 2^P and rounded up or down, are the fields of W bits of one number. A product
of two such numbers holds the coefficients of the product, which a shift and a mask round again. -/
namespace MoulinMajority.Live.Hints.Tables
open Finset Polynomial Moulin.Proof.Nonce.Htab
open Moulin.Proof.Renyi.Tab (low conv S_mul low_eq)

/-- Evaluates x before it is used. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := match x with | 0 => k 0 | n + 1 => k (n + 1)
theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl
/-- The product, cut to e bits, with each field raised by its field of u and then divided by 2^P. -/
def mulR (e P lo u x y : ℕ) : ℕ := force (low (x * y) e + u) fun z => (z - (z &&& lo)) >>> P
/-- A bound on the sum of the fields of a product. -/
def mulB (n P a b : ℕ) : ℕ := max (max a b) (a * b / 2 ^ P + n)
/-- The power e of x under the product f, by squares. -/
def pw (f : ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => x
  | k + 1, e => if e ≤ 1 then x else force (pw f x k (e / 2)) fun h => force (f h h) fun s => if e % 2 = 1 then f s x else s
/-- n fields with the value c. -/
def fill (W n c : ℕ) : ℕ := (2 ^ (W * n) - 1) / (2 ^ W - 1) * c
/-- The value c₀ in field 0, and the value c r in field b r for r below N. -/
def pack (W c₀ : ℕ) (b c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c₀
  | r + 1 => force (pack W c₀ b c r) fun x => x + c r <<< (W * b r)
def mass (c₀ : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c₀
  | r + 1 => force (mass c₀ c r) fun x => x + c r
/-- The table of the power e, rounded up or down. -/
def table (up : Bool) (W n P x e : ℕ) : ℕ :=
  force (fill W n (2 ^ P - 1)) fun lo => force x fun x => pw (mulR (W * n) P lo (bif up then lo else 0)) x 12 e
/-- All sums of fields stay at most C, and products fit. -/
def fits (W n P B e C : ℕ) : Bool := Nat.ble (pw (mulB n P) B 12 e) C && Nat.blt (C * C + 2 ^ P) (2 ^ W) && Nat.ble (C + 2) (2 ^ W) &&
  Nat.blt 0 P && Nat.ble P W && Nat.blt 0 e && Nat.blt e 4096

/-- x holds the coefficients of F below n, times 2^P and rounded up or down, and their sum is at most B. -/
def Holds (up : Bool) (W n P x : ℕ) (F : ℝ[X]) (B : ℕ) : Prop := ∃ a : ℕ → ℕ, x = vsum W n a ∧ ∑ i ∈ range n, a i ≤ B ∧
  ∀ i < n, bif up then F.coeff i * 2 ^ P ≤ a i else (a i : ℝ) ≤ F.coeff i * 2 ^ P
def Nonneg (F : ℝ[X]) : Prop := ∀ i, 0 ≤ F.coeff i
theorem Nonneg.mul {F G : ℝ[X]} (hF : Nonneg F) (hG : Nonneg G) : Nonneg (F * G) := fun i => by
  rw [coeff_mul]; exact sum_nonneg fun p _ => mul_nonneg (hF _) (hG _)
theorem Nonneg.pow {F : ℝ[X]} (hF : Nonneg F) : ∀ e, Nonneg (F ^ e)
  | 0 => fun i => by rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | e + 1 => by rw [pow_succ]; exact (hF.pow e).mul hF

theorem fill_eq {W : ℕ} (hW : 0 < W) (n c : ℕ) : fill W n c = vsum W n fun _ => c := by
  have h : 0 < 2 ^ W - 1 := by have := Nat.one_lt_two_pow hW.ne'; omega
  have e : 2 ^ (W * n) - 1 = vsum W n (fun _ => 1) * (2 ^ W - 1) := by rw [vsum_mul, ← vsum_full]; simp
  rw [fill, e, Nat.mul_div_cancel _ h, vsum_mul]; simp
theorem sum_conv_le (a b : ℕ → ℕ) (n : ℕ) : ∑ i ∈ range n, conv a b i ≤ (∑ i ∈ range n, a i) * ∑ i ∈ range n, b i := by
  unfold conv
  rw [sum_range_diag_flip n fun m k => a m * b k, sum_mul]
  exact sum_le_sum fun m _ => by
    rw [mul_sum]; exact sum_le_sum_of_subset (range_subset_range.2 (Nat.sub_le ..))
theorem sum_div_le (c : ℕ → ℕ) (D n : ℕ) : ∑ i ∈ range n, c i / D ≤ (∑ i ∈ range n, c i) / D := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ]; exact (Nat.add_le_add_right ih _).trans (Nat.div_add_div_le_add_div ..)
theorem mulR_eq {W n P u : ℕ} {a b : ℕ → ℕ} (hW : 0 < W) (hP : P ≤ W) (fit : ∀ i < n, conv a b i + u < 2 ^ W) :
    mulR (W * n) P (vsum W n fun _ => 2 ^ P - 1) (vsum W n fun _ => u) (vsum W n a) (vsum W n b) =
      vsum W n fun i => (conv a b i + u) / 2 ^ P := by
  obtain ⟨R, hR⟩ := S_mul W a b n
  have s (f : ℕ → ℕ) : Moulin.Proof.Renyi.Tab.S W f 0 n = vsum W n f := by simp [Moulin.Proof.Renyi.Tab.S, vsum]
  rw [s, s, s] at hR
  have l : low (vsum W n a * vsum W n b) (W * n) = vsum W n (conv a b) := by
    rw [hR, low_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (vsum_lt fun i hi => by have := fit i hi; omega)]
  rw [mulR, force_eq, l, vsum_add, vsum_and hW fit (lo_fits hP),
    vsum_sub fun i _ => by simp only [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_le _ _,
    vsum_shiftRight fun i _ => by simp only [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.dvd_sub_mod _]
  refine vsum_congr fun i _ => ?_
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  have h1 := Nat.div_add_mod (conv a b i + u) (2 ^ P)
  rw [show conv a b i + u - (conv a b i + u) % 2 ^ P = 2 ^ P * ((conv a b i + u) / 2 ^ P) by omega,
    Nat.mul_div_cancel_left _ (by positivity)]
theorem Holds.mul {up : Bool} {W n P x y A B C : ℕ} {F G : ℝ[X]} (hW : 0 < W) (hP : P ≤ W) (hC : C * C + 2 ^ P < 2 ^ W) (hA : A ≤ C) (hB : B ≤ C)
    (nF : Nonneg F) (nG : Nonneg G) (hx : Holds up W n P x F A) (hy : Holds up W n P y G B) :
    Holds up W n P (mulR (W * n) P (vsum W n fun _ => 2 ^ P - 1) (bif up then vsum W n fun _ => 2 ^ P - 1 else 0) x y) (F * G) (mulB n P A B) := by
  obtain ⟨a, rfl, sa, ha⟩ := hx
  obtain ⟨b, rfl, sb, hb⟩ := hy
  have tot : ∑ i ∈ range n, conv a b i ≤ A * B := (sum_conv_le a b n).trans (Nat.mul_le_mul sa sb)
  have one (i) (hi : i < n) : conv a b i ≤ C * C :=
    (single_le_sum (f := conv a b) (fun _ _ => Nat.zero_le _) (mem_range.2 hi)).trans (tot.trans (Nat.mul_le_mul hA hB))
  have D : (0 : ℝ) < 2 ^ P := by positivity
  have D' : 0 < 2 ^ P := by positivity
  let u := bif up then 2 ^ P - 1 else 0
  have hu : u ≤ 2 ^ P := by cases up <;> simp [u]
  have eu : (bif up then vsum W n fun _ => 2 ^ P - 1 else 0) = vsum W n fun _ => u := by cases up <;> simp [u, vsum]
  refine ⟨fun i => (conv a b i + u) / 2 ^ P, ?_, ?_, fun i hi => ?_⟩
  · rw [eu]; exact mulR_eq hW hP fun i hi => by have := one i hi; omega
  · refine le_trans ?_ (le_max_right _ _)
    calc _ ≤ ∑ i ∈ range n, (conv a b i / 2 ^ P + 1) := sum_le_sum fun i _ => by
          rw [← Nat.add_div_right _ D']; exact Nat.div_le_div_right (by omega)
      _ ≤ _ := by
          rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
          exact Nat.add_le_add_right ((sum_div_le _ _ _).trans (Nat.div_le_div_right tot)) _
  · have e : (F * G).coeff i * 2 ^ P * 2 ^ P = ∑ k ∈ range (i + 1), F.coeff k * 2 ^ P * (G.coeff (i - k) * 2 ^ P) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l => F.coeff k * G.coeff l, sum_mul, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    have c : (conv a b i : ℝ) = ∑ k ∈ range (i + 1), (a k : ℝ) * b (i - k) := by simp [conv]
    cases up
    · simp only [cond_false] at ha hb ⊢
      refine le_of_mul_le_mul_right ?_ D
      rw [e]
      calc _ ≤ (conv a b i : ℝ) := by exact_mod_cast (Nat.div_mul_le_self (conv a b i + u) (2 ^ P)).trans (by simp [u])
        _ ≤ _ := by
          rw [c]
          exact sum_le_sum fun k hk => have := mem_range.1 hk
            mul_le_mul (ha k (by omega)) (hb _ (by omega)) (Nat.cast_nonneg _) (mul_nonneg (nF k) D.le)
    · simp only [cond_true] at ha hb ⊢
      refine le_of_mul_le_mul_right ?_ D
      rw [e]
      calc _ ≤ (conv a b i : ℝ) := by
            rw [c]
            exact sum_le_sum fun k hk => have := mem_range.1 hk
              mul_le_mul (ha k (by omega)) (hb _ (by omega)) (mul_nonneg (nG _) D.le) (Nat.cast_nonneg _)
        _ ≤ _ := by
          have h := Nat.lt_div_mul_add (a := conv a b i + (2 ^ P - 1)) D'
          have : conv a b i ≤ (conv a b i + (2 ^ P - 1)) / 2 ^ P * 2 ^ P := by
            generalize (conv a b i + (2 ^ P - 1)) / 2 ^ P * 2 ^ P = Y at h ⊢
            generalize 2 ^ P = R at h D' ⊢
            omega
          exact_mod_cast this
theorem le_mulB (n P a b : ℕ) : a ≤ mulB n P a b := (le_max_left _ _).trans (le_max_left _ _)
theorem le_pw (n P B : ℕ) : ∀ k e, B ≤ pw (mulB n P) B k e
  | 0, _ => le_rfl
  | k + 1, e => by
    simp only [pw, force_eq]
    split_ifs
    exacts [le_rfl, (le_pw n P B k _).trans ((le_mulB ..).trans (le_mulB ..)), (le_pw n P B k _).trans (le_mulB ..)]
theorem Holds.pw {up : Bool} {W n P x B C : ℕ} {F : ℝ[X]} (hW : 0 < W) (hP : P ≤ W) (hC : C * C + 2 ^ P < 2 ^ W) (nF : Nonneg F)
    (hx : Holds up W n P x F B) : ∀ k e, 0 < e → e < 2 ^ k → pw (mulB n P) B k e ≤ C →
    Holds up W n P (pw (mulR (W * n) P (vsum W n fun _ => 2 ^ P - 1) (bif up then vsum W n fun _ => 2 ^ P - 1 else 0)) x k e) (F ^ e)
      (pw (mulB n P) B k e)
  | 0, e, h0, h1, _ => by omega
  | k + 1, e, h0, h1, hB => by
    simp only [Tables.pw, force_eq] at hB ⊢
    by_cases e1 : e ≤ 1
    · simp only [if_pos e1]; rwa [show e = 1 by omega, pow_one]
    simp only [if_neg e1] at hB ⊢
    have lt : e / 2 < 2 ^ k := by rw [pow_succ] at h1; omega
    by_cases e2 : e % 2 = 1
    · simp only [if_pos e2] at hB ⊢
      have b2 := (le_mulB ..).trans hB
      have b1 := (le_mulB ..).trans b2
      have ih := hx.pw hW hP hC nF k (e / 2) (by omega) lt b1
      have := (ih.mul hW hP hC b1 b1 (nF.pow _) (nF.pow _) ih).mul hW hP hC b2 ((le_pw ..).trans b1) ((nF.pow _).mul (nF.pow _)) nF hx
      rwa [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega] at this
    · simp only [if_neg e2] at hB ⊢
      have b1 := (le_mulB ..).trans hB
      have ih := hx.pw hW hP hC nF k (e / 2) (by omega) lt b1
      have := ih.mul hW hP hC b1 b1 (nF.pow _) (nF.pow _) ih
      rwa [← pow_add, show e / 2 + e / 2 = e by omega] at this
theorem Holds.table {up : Bool} {W n P x B C e : ℕ} {F : ℝ[X]} (nF : Nonneg F) (hx : Holds up W n P x F B) (h : fits W n P B e C = true) :
    ∃ a : ℕ → ℕ, table up W n P x e = vsum W n a ∧ ∑ i ∈ range n, a i + 2 ≤ 2 ^ W ∧ 0 < W ∧
      ∀ i < n, bif up then (F ^ e).coeff i * 2 ^ P ≤ a i else (a i : ℝ) ≤ (F ^ e).coeff i * 2 ^ P := by
  simp only [fits, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨a, ea, sa, ha⟩ := hx.pw (by omega) h5 h2 nF 12 e h6 h7 h1
  exact ⟨a, by rw [Tables.table, force_eq, force_eq, fill_eq (by omega), ea], by omega, by omega, ha⟩

/-- The packed form of a sum of monomials. -/
theorem holds_pack {up : Bool} {W n P c₀ : ℕ} {b c : ℕ → ℕ} {g₀ : ℝ} {g : ℕ → ℝ} (hn : 0 < n)
    (h₀ : bif up then g₀ * 2 ^ P ≤ c₀ else (c₀ : ℝ) ≤ g₀ * 2 ^ P) : ∀ N, (∀ r < N, b r < n) →
    (∀ r < N, bif up then g r * 2 ^ P ≤ c r else (c r : ℝ) ≤ g r * 2 ^ P) →
    Holds up W n P (pack W c₀ b c N) (C g₀ + ∑ r ∈ range N, monomial (b r) (g r)) (mass c₀ c N)
  | 0, _, _ => by
    refine ⟨fun i => if i = 0 then c₀ else 0, ?_, ?_, fun i _ => ?_⟩
    · simp [pack, vsum, hn]
    · simp [mass, hn]
    · by_cases hi : i = 0 <;> cases up <;> simp_all [coeff_C]
  | N + 1, hb, hc => by
    obtain ⟨a, ea, sa, ha⟩ := holds_pack (W := W) hn h₀ N (fun r hr => hb r (by omega)) fun r hr => hc r (by omega)
    have lt := hb N (by omega)
    refine ⟨fun i => a i + if i = b N then c N else 0, ?_, ?_, fun i hi => ?_⟩
    · rw [pack, force_eq, ea, ← vsum_add, Nat.shiftLeft_eq]; simp [vsum, lt]
    · rw [mass, force_eq, sum_add_distrib]; simpa [lt] using sa
    · have h1 := ha i hi; have h2 := hc N (by omega)
      rw [sum_range_succ, ← add_assoc, coeff_add, coeff_monomial, add_mul, Nat.cast_add]
      by_cases e : i = b N
      · subst e; cases up <;> simp only [cond_false, cond_true, if_true] at h1 h2 ⊢ <;> exact add_le_add h1 h2
      · cases up <;> simp only [cond_false, cond_true, if_neg e, if_neg (Ne.symm e)] at h1 h2 ⊢ <;> simpa using h1

/-- **An upper bound on the sum of the first n coefficients.** -/
theorem sum_le {W n P x B C e M : ℕ} {F : ℝ[X]} (nF : Nonneg F) (hx : Holds true W n P x F B)
    (h : (fits W n P B e C && Nat.ble (table true W n P x e % (2 ^ W - 1)) M) = true) : ∑ i ∈ range n, (F ^ e).coeff i ≤ M / 2 ^ P := by
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨a, ea, sa, -, ha⟩ := hx.table nF h.1
  rw [ea, vsum_mod, Nat.mod_eq_of_lt (by omega)] at h
  rw [le_div_iff₀ (by positivity), sum_mul]
  exact (sum_le_sum fun i hi => ha i (mem_range.1 hi)).trans (by exact_mod_cast h.2)
/-- **A lower bound on the sum of the first n coefficients.** -/
theorem le_sum {W n P x B C e M : ℕ} {F : ℝ[X]} (nF : Nonneg F) (hx : Holds false W n P x F B)
    (h : (fits W n P B e C && Nat.ble M (table false W n P x e % (2 ^ W - 1))) = true) : (M : ℝ) / 2 ^ P ≤ ∑ i ∈ range n, (F ^ e).coeff i := by
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨a, ea, sa, -, ha⟩ := hx.table nF h.1
  rw [ea, vsum_mod, Nat.mod_eq_of_lt (by omega)] at h
  rw [div_le_iff₀ (by positivity), sum_mul]
  exact le_trans (by exact_mod_cast h.2) (sum_le_sum fun i hi => ha i (mem_range.1 hi))
/-- No field of x passes M. Fields are under 2^W, so W + 1 bits hold a field plus 2^W - 1 - M. -/
def below (W n x M : ℕ) : Bool := Nat.blt M (2 ^ (W - 1)) && Nat.beq (x &&& fill W n (2 ^ (W - 1))) 0 &&
  Nat.beq ((x + fill W n (2 ^ (W - 1) - 1 - M)) &&& fill W n (2 ^ (W - 1))) 0
theorem vsum_eq_zero {W n : ℕ} {a : ℕ → ℕ} (h : vsum W n a = 0) : ∀ i < n, a i = 0 := fun i hi => by
  have := sum_eq_zero_iff.1 h i (mem_range.2 hi)
  simpa using this
theorem lt_of_and {W y : ℕ} (hW : 0 < W) (hy : y < 2 ^ W) (h : y &&& 2 ^ (W - 1) = 0) : y < 2 ^ (W - 1) := by
  rw [Nat.and_two_pow] at h
  have b : y.testBit (W - 1) = false := by cases e : y.testBit (W - 1) <;> simp_all
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rcases hi.eq_or_lt with e | e
  · rwa [← e]
  · exact Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
/-- **An upper bound on each of the first n coefficients.** -/
theorem coeff_le {W n P x B C e M : ℕ} {F : ℝ[X]} (nF : Nonneg F) (hx : Holds true W n P x F B)
    (h : (fits W n P B e C && force (table true W n P x e) fun t => below W n t M) = true) : ∀ i < n, (F ^ e).coeff i ≤ M / 2 ^ P := by
  rw [Bool.and_eq_true, force_eq] at h
  obtain ⟨a, ea, sa, hW, ha⟩ := hx.table nF h.1
  have fa : Fits W n a := fun i hi => by
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.2 hi); omega
  have two : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have top : Fits W n fun _ => 2 ^ (W - 1) := fun _ _ => by have : 0 < 2 ^ (W - 1) := by positivity
                                                            show 2 ^ (W - 1) < 2 ^ W; omega
  obtain ⟨-, h⟩ := h
  simp only [below, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, ea, fill_eq hW] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [vsum_and hW fa top] at h2
  have small (i) (hi : i < n) := lt_of_and hW (fa i hi) (vsum_eq_zero h2 i hi)
  have fb : Fits W n fun i => a i + (2 ^ (W - 1) - 1 - M) := fun i hi => by have := small i hi; show _ + _ < _; omega
  rw [vsum_add, vsum_and hW fb top] at h3
  intro i hi
  have : a i + (2 ^ (W - 1) - 1 - M) < _ := lt_of_and hW (fb i hi) (vsum_eq_zero h3 i hi)
  rw [le_div_iff₀ (by positivity)]
  exact (ha i hi).trans (by exact_mod_cast (by omega : a i ≤ M))
end MoulinMajority.Live.Hints.Tables
