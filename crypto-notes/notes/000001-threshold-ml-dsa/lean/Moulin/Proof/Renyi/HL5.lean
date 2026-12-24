import Moulin.Proof.Renyi.HSpec
import Moulin.Proof.Renyi.Herm
import Moulin.Proof.Renyi.HermTailE4

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal Nat

namespace Moulin.Proof.Renyi.H.Hl5
open Moulin.Proof.Renyi.HermSpec

structure Row where
  a : ℕ
  s : ℚ
  th : ℚ
  L : ℚ
  t4 : ℚ
  tau : ℚ
  c : ℕ
  Rs : List ℚ
  ns : List ℕ

instance : Inhabited Row := ⟨⟨0, 0, 0, 0, 0, 0, 0, [], []⟩⟩

def wl : List ℚ := [0, 0, 1092283/576460752303423488, 407067/281474976710656, 883059/549755813888, 776093/536870912, 1310687/32768, 1794515/2048, 1198691/128, 1454743/128]
def rows : List Row := [
  ⟨16, 387/32768, 165/131072, 879/128, 813/256, 9555/34359738368, 23, [1, 1, 383/32, 461/32, 515/32, 569/32, 307/16, 653/32, 683/32, 89/4], [0, 0, 118, 176, 225, 282, 336, 388, 432, 477]⟩,
  ⟨32, 2157/131072, 215/131072, 533/64, 417/128, 5817/4294967296, 22, [1, 1, 341/32, 203/16, 461/32, 127/8, 547/32, 589/32, 307/16, 649/32], [0, 0, 127, 183, 240, 296, 348, 410, 450, 510]⟩,
  ⟨46, 1287/65536, 249/131072, 603/64, 849/256, 3669/1073741824, 22, [1, 1, 155/16, 189/16, 429/32, 473/32, 16/1, 545/32, 581/32, 305/16], [0, 0, 124, 187, 244, 300, 356, 407, 468, 521]⟩,
  ⟨58, 721/32768, 265/131072, 657/64, 861/256, 13505/2147483648, 22, [1, 1, 291/32, 45/4, 411/32, 447/32, 123/8, 263/16, 279/16, 18/1], [0, 0, 122, 189, 249, 297, 364, 420, 477, 511]⟩,
  ⟨70, 791/32768, 285/131072, 707/64, 109/32, 11287/1073741824, 21, [1, 1, 277/32, 339/32, 97/8, 213/16, 471/32, 63/4, 267/16, 563/32], [0, 0, 121, 183, 242, 294, 363, 419, 474, 531]⟩,
  ⟨82, 6841/262144, 311/131072, 3015/256, 441/128, 4385/268435456, 21, [1, 1, 137/16, 41/4, 379/32, 427/32, 57/4, 489/32, 517/32, 137/8], [0, 0, 128, 185, 249, 319, 366, 424, 477, 540]⟩,
  ⟨94, 7319/262144, 163/65536, 1595/128, 223/64, 25831/1073741824, 21, [1, 1, 67/8, 319/32, 183/16, 101/8, 55/4, 119/8, 511/32, 265/16], [0, 0, 131, 187, 248, 304, 363, 428, 497, 537]⟩,
  ⟨106, 971/32768, 315/131072, 3357/256, 903/256, 18273/536870912, 21, [1, 1, 8/1, 309/32, 357/32, 25/2, 431/32, 469/32, 497/32, 521/32], [0, 0, 127, 186, 250, 316, 369, 440, 497, 549]⟩,
  ⟨120, 2065/65536, 287/131072, 3541/256, 115/32, 13117/268435456, 21, [1, 1, 8/1, 151/16, 343/32, 12/1, 419/32, 14/1, 479/32, 63/4], [0, 0, 135, 189, 245, 309, 370, 426, 489, 544]⟩,
  ⟨136, 8789/262144, 263/131072, 3741/256, 943/256, 18977/268435456, 22, [1, 1, 59/8, 289/32, 341/32, 373/32, 407/32, 441/32, 29/2, 247/16], [0, 0, 122, 184, 258, 310, 371, 438, 487, 555]⟩,
  ⟨156, 9409/262144, 15/8192, 497/32, 977/256, 28633/268435456, 20, [1, 1, 237/32, 9/1, 329/32, 91/8, 49/4, 427/32, 113/8, 239/16], [0, 0, 132, 196, 257, 316, 368, 439, 494, 555]⟩,
  ⟨180, 10103/262144, 213/131072, 2121/128, 513/128, 5571/33554432, 21, [1, 1, 225/32, 275/32, 315/32, 349/32, 12/1, 409/32, 109/8, 115/8], [0, 0, 128, 192, 253, 312, 380, 432, 493, 551]⟩,
  ⟨215, 2759/65536, 185/131072, 4601/256, 1111/256, 19111/67108864, 20, [1, 1, 215/32, 8/1, 297/32, 85/8, 23/2, 393/32, 105/8, 111/8], [0, 0, 128, 182, 246, 324, 381, 436, 500, 561]⟩,
  ⟨265, 12247/262144, 155/131072, 5071/256, 1259/256, 2297/4194304, 20, [1, 1, 203/32, 251/32, 143/16, 10/1, 43/4, 371/32, 199/16, 419/32], [0, 0, 127, 195, 254, 320, 370, 432, 499, 555]⟩,
  ⟨335, 13765/262144, 505/524288, 177/8, 379/64, 2427/2097152, 20, [1, 1, 191/32, 29/4, 133/16, 151/16, 41/4, 11/1, 371/32, 399/32], [0, 0, 127, 188, 248, 321, 380, 439, 489, 568]⟩,
  ⟨435, 245/4096, 397/524288, 401/16, 1987/256, 2845/1048576, 22, [1, 1, 179/32, 55/8, 8/1, 141/16, 307/32, 325/32, 43/4, 185/16], [0, 0, 128, 194, 264, 321, 382, 429, 482, 560]⟩,
  ⟨560, 8893/131072, 315/524288, 7247/256, 1369/128, 13137/2097152, 21, [1, 1, 85/16, 101/16, 235/32, 65/8, 283/32, 39/4, 327/32, 347/32], [0, 0, 132, 187, 254, 312, 371, 453, 499, 564]⟩,
  ⟨680, 4899/65536, 263/524288, 1991/64, 227/16, 12669/1048576, 20, [1, 1, 81/16, 6/1, 223/32, 249/32, 271/32, 295/32, 39/4, 41/4], [0, 0, 133, 188, 254, 318, 378, 450, 505, 560]⟩]

def ln2 : ℚ := 6931471808 / 10 ^ 10
def c64 : ℚ := 1015748 / 10 ^ 6
def Row.R (r : Row) (k : ℕ) : ℚ := r.Rs.getD (k / 2) 1
def Row.n (r : Row) (k : ℕ) : ℕ := r.ns.getD (k / 2) 0
def w (k : ℕ) : ℚ := if k % 2 = 0 then wl.getD (k / 2) 0 else 0
def Row.E1 (r : Row) : ℚ :=
  3 * r.th + 105 * r.th ^ 2 / 2 + r.th ^ 3 * 10395 / 6 / (1 - 72 * r.th) ^ 7 + (r.L - 6) * (4 / 5) / 2 ^ r.c

def Row.OK (r : Row) : Prop :=
  0 ≤ r.s ∧ 0 ≤ r.th ∧ 6 ≤ r.L ∧ 72 * r.th < 1 ∧ 0 ≤ r.tau ∧
  (r.a + 1 : ℕ) * ln2 ≤ 84480 * r.s ^ 2 ∧ (r.a + 18 : ℕ) * ln2 ≤ r.L ^ 2 / 2 ∧
  r.c * ln2 ≤ 18 - 1296 * r.th ∧ r.c * ln2 ≤ r.L ^ 2 / 2 - r.th * r.L ^ 4 ∧
  r.a * ln2 ≤ r.th * 84480 * r.t4 - 84480 * r.E1 ∧
  (∀ k ∈ range 19, 0 < r.R k ∧
    r.R k ^ 2 * (2 * r.s + 2 * r.s ^ 2) / 2 + r.R k ^ 4 * r.t4 / (6 * 84480) ≤ (r.n k : ℚ) / 64 ∨ w k = 0 ∧ 0 < r.R k) ∧
  ∑ k ∈ range 19, 84480 * w k / r.R k ^ k * c64 ^ r.n k ≤ r.tau

instance (r : Row) : Decidable r.OK := by unfold Row.OK; infer_instance

def row (i : ℕ) : Row := rows.getD i default

theorem rows_ok : ∀ i ∈ range 18, (row i).OK := by decide +kernel

theorem tau_nonneg (i : ℕ) : 0 ≤ (row i).tau := by
  by_cases h : i < 18
  · exact (rows_ok i (mem_range.2 h)).2.2.2.2.1
  · have : rows.length ≤ i := by have : rows.length = 18 := by decide
                                 omega
    simp [row, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; rfl

theorem total_ok : (row 0).tau ^ 20 + ∑ i ∈ range 17, 3 / 2 ^ (row i).a * (row (i + 1)).tau ^ 20
    + 1 / 2 ^ 180 * (1 / 2 ^ 226) ≤ (1 / 2 ^ 19 : ℚ) ^ 20 := by decide +kernel

lemma exp_neg_le {t : ℝ} {m : ℕ} (h : (m : ℝ) * (ln2 : ℝ) ≤ t) : Real.exp (-t) ≤ 1 / 2 ^ m := by
  have h2 : Real.log 2 ≤ (ln2 : ℝ) := by
    have := Real.log_two_lt_d9; unfold ln2; push_cast; linarith
  have : Real.exp (-t) ≤ Real.exp (-(m * Real.log 2)) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m)
    linarith
  rw [Real.exp_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)] at this
  rw [Real.exp_neg, one_div]; exact this

lemma exp_le_c64 {t : ℝ} {n : ℕ} (h : t ≤ (n : ℝ) / 64) : Real.exp t ≤ (c64 : ℝ) ^ n := by
  have h1 : Real.exp (1 / 64) ≤ (c64 : ℝ) := by
    have := Real.exp_bound' (x := 1 / 64) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    refine this.trans ?_
    unfold c64
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  calc Real.exp t ≤ Real.exp (n * (1 / 64)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (1 / 64) ^ n := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 n

lemma E4_le (r : Row) (h : r.OK) : E4 r.th r.L ≤ 1 + (r.E1 : ℝ) := by
  obtain ⟨-, h2, h3, h4, -, -, -, h8, h9, -⟩ := h
  have h2' : (0 : ℝ) ≤ r.th := by exact_mod_cast h2
  have h3' : (6 : ℝ) ≤ r.L := by exact_mod_cast h3
  have h4' : (72 : ℝ) * r.th < 1 := by exact_mod_cast h4
  have h8' : (r.c : ℝ) * (ln2 : ℝ) ≤ 18 - 1296 * r.th := by exact_mod_cast h8
  have h9' : (r.c : ℝ) * (ln2 : ℝ) ≤ (r.L : ℝ) ^ 2 / 2 - r.th * (r.L : ℝ) ^ 4 := by exact_mod_cast h9
  have hb := herm_e4bound r.th 6 r.L 3 h2' (by norm_num) h3' (by linarith)
  refine hb.trans ?_
  set u : ℝ := 1 - 72 * r.th with hu
  have hu0 : 0 < u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have e1 : (1 : ℝ) - 2 * r.th * 6 ^ 2 = u := by rw [hu]; ring
  have hs : u ≤ √u := Real.le_sqrt_of_sq_le (by nlinarith)
  have a1 : Real.exp (r.th * 6 ^ 4 - 6 ^ 2 / 2) ≤ 1 / 2 ^ r.c := by
    have := exp_neg_le h8'; convert this using 2; ring
  have a2 : Real.exp (r.th * (r.L : ℝ) ^ 4 - (r.L : ℝ) ^ 2 / 2) ≤ 1 / 2 ^ r.c := by
    have := exp_neg_le h9'; convert this using 2; ring
  have a3 := mul_le_mul_of_nonneg_left (max_le a1 a2)
    (show (0 : ℝ) ≤ (r.L - 6) * (4 / 5) by nlinarith)
  have a4 : (r.th : ℝ) ^ 3 * 10395 / 6 / (u ^ 6 * √u) ≤ (r.th : ℝ) ^ 3 * 10395 / 6 / u ^ 7 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc u ^ 7 = u ^ 6 * u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have e2 : (r.E1 : ℝ) = 3 * r.th + 105 * (r.th : ℝ) ^ 2 / 2 + (r.th : ℝ) ^ 3 * 10395 / 6 / u ^ 7
      + (r.L - 6) * (4 / 5) * (1 / 2 ^ r.c) := by
    unfold Row.E1; push_cast; rw [hu]; ring
  rw [e1, e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.doubleFactorial, Nat.factorial] at a3 a4 ⊢
  linarith

lemma mass_le (r : Row) (h : r.OK) :
    2 * Real.exp (-(84480 * (r.s : ℝ) ^ 2)) + 2 * (84480 : ℕ) * Real.exp (-(r.L : ℝ) ^ 2 / 2)
      + Real.exp (-(r.th * (84480 : ℕ) * r.t4)) * E4 r.th r.L ^ 84480 ≤ 3 / 2 ^ r.a := by
  have hE := E4_le r h
  obtain ⟨-, -, -, -, -, h6, h7, -, -, h10, -⟩ := h
  have h6' : ((r.a + 1 : ℕ) : ℝ) * (ln2 : ℝ) ≤ 84480 * (r.s : ℝ) ^ 2 := by exact_mod_cast h6
  have h7' : ((r.a + 18 : ℕ) : ℝ) * (ln2 : ℝ) ≤ (r.L : ℝ) ^ 2 / 2 := by exact_mod_cast h7
  have h10' : (r.a : ℝ) * (ln2 : ℝ) ≤ r.th * 84480 * r.t4 - 84480 * r.E1 := by exact_mod_cast h10
  have a1 := exp_neg_le h6'
  have a2 := exp_neg_le h7'
  have a3 := exp_neg_le h10'
  have hE0 : 0 ≤ E4 r.th r.L := integral_nonneg fun _ => (Real.exp_pos _).le
  have a4 : E4 r.th r.L ^ 84480 ≤ Real.exp (84480 * r.E1) := by
    have : E4 r.th r.L ≤ Real.exp r.E1 := hE.trans (by linarith [Real.add_one_le_exp (r.E1 : ℝ)])
    have h2 := pow_le_pow_left₀ hE0 this 84480
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at h2
  have a5 : Real.exp (-(r.th * (84480 : ℕ) * r.t4)) * E4 r.th r.L ^ 84480 ≤ 1 / 2 ^ r.a := by
    refine (mul_le_mul_of_nonneg_left a4 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine le_trans (le_of_eq ?_) a3
    congr 1; push_cast; ring
  have hp : (0 : ℝ) < 2 ^ r.a := by positivity
  have b1 : 2 * Real.exp (-(84480 * (r.s : ℝ) ^ 2)) ≤ 1 / 2 ^ r.a := by
    have : (1 : ℝ) / 2 ^ (r.a + 1) = 1 / 2 ^ r.a / 2 := by rw [pow_succ]; field_simp
    linarith
  have b2 : 2 * (84480 : ℕ) * Real.exp (-(r.L : ℝ) ^ 2 / 2) ≤ 1 / 2 ^ r.a := by
    have e : (1 : ℝ) / 2 ^ (r.a + 18) = 1 / 2 ^ r.a / 262144 := by rw [pow_add]; field_simp; norm_num
    have e' : -(r.L : ℝ) ^ 2 / 2 = -((r.L : ℝ) ^ 2 / 2) := by ring
    have : (0 : ℝ) < 1 / 2 ^ r.a := by positivity
    rw [e']; push_cast; linarith
  have : (3 : ℝ) / 2 ^ r.a = 1 / 2 ^ r.a + 1 / 2 ^ r.a + 1 / 2 ^ r.a := by ring
  linarith

lemma w_nonneg : ∀ k ∈ range 19, 0 ≤ w k := by decide +kernel

lemma level_le (r : Row) (h : r.OK) (d : ℕ → ℝ) (hd : ∀ k ∈ range 19, |d k| * √(k ! : ℝ) ≤ w k) :
    ∑ k ∈ range 19, l5 84480 (d k) k (r.R k)
      (2 * √(84480 * (r.s : ℝ) ^ 2 / (84480 : ℕ)) + 2 * (84480 * (r.s : ℝ) ^ 2) / (84480 : ℕ)) r.t4 ≤ r.tau := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, h11, h12⟩ := h
  have h1' : (0 : ℝ) ≤ r.s := by exact_mod_cast h1
  have e : 2 * √(84480 * (r.s : ℝ) ^ 2 / (84480 : ℕ)) + 2 * (84480 * (r.s : ℝ) ^ 2) / (84480 : ℕ)
      = 2 * r.s + 2 * (r.s : ℝ) ^ 2 := by
    have : 84480 * (r.s : ℝ) ^ 2 / (84480 : ℕ) = (r.s : ℝ) ^ 2 := by push_cast; ring
    rw [this, Real.sqrt_sq h1']; push_cast; ring
  rw [e]
  have h12' : ∑ k ∈ range 19, 84480 * (w k : ℝ) / (r.R k : ℝ) ^ k * (c64 : ℝ) ^ r.n k ≤ r.tau := by
    exact_mod_cast h12
  refine (sum_le_sum fun k hk => ?_).trans h12'
  have hw : (0 : ℝ) ≤ w k := by exact_mod_cast w_nonneg k hk
  have hdk := hd k hk
  have h0 : 0 ≤ |d k| * √(k ! : ℝ) := by positivity
  unfold l5
  rcases h11 k hk with ⟨hR, ht⟩ | ⟨hz, hR⟩
  · have hR' : (0 : ℝ) < r.R k := by exact_mod_cast hR
    have ht' : (r.R k : ℝ) ^ 2 * (2 * r.s + 2 * (r.s : ℝ) ^ 2) / 2
        + (r.R k : ℝ) ^ 4 * r.t4 / (6 * (84480 : ℕ)) ≤ (r.n k : ℝ) / 64 := by
      have := (Rat.cast_le (K := ℝ)).2 ht
      push_cast at this ⊢
      exact this
    have hx := exp_le_c64 ht'
    calc _ = 84480 * (|d k| * √(k ! : ℝ)) / (r.R k : ℝ) ^ k * Real.exp ((r.R k : ℝ) ^ 2 *
          (2 * r.s + 2 * (r.s : ℝ) ^ 2) / 2 + (r.R k : ℝ) ^ 4 * r.t4 / (6 * (84480 : ℕ))) := by
          push_cast; ring
      _ ≤ _ := by gcongr
  · have hz' : (w k : ℝ) = 0 := by exact_mod_cast hz
    have : |d k| * √(k ! : ℝ) = 0 := le_antisymm (hz' ▸ hdk) h0
    have e2 : ((84480 : ℕ) : ℝ) * |d k| * √(k ! : ℝ) = 0 := by rw [mul_assoc, this, mul_zero]
    rw [e2, hz']; simp

lemma R_pos (r : Row) (h : r.OK) : ∀ k ∈ range 19, (0 : ℝ) < r.R k := fun k hk => by
  rcases h.2.2.2.2.2.2.2.2.2.2.1 k hk with ⟨hR, -⟩ | ⟨-, hR⟩ <;> exact_mod_cast hR

lemma w_ok : ∀ j ∈ Icc 2 9, ubq j * ((2 * j)! : ℚ) ≤ w (2 * j) ^ 2 := by decide +kernel

lemma d_le {d : ℕ → ℝ} (hd : DBH d) : ∀ k ∈ range 19, |d k| * √(k ! : ℝ) ≤ w k := by
  intro k hk
  have hw : (0 : ℝ) ≤ w k := by exact_mod_cast w_nonneg k hk
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hj : j ≤ 9 := by have := mem_range.1 hk; omega
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · interval_cases j
      · simpa [hd.d0] using hw
      · simpa [hd.d2] using hw
    · have h1 := hd.le j h2 (by omega)
      have h3 : (ubq j : ℝ) * ((2 * j)! : ℝ) ≤ (w (2 * j) : ℝ) ^ 2 := by
        exact_mod_cast w_ok j (mem_Icc.2 ⟨h2, hj⟩)
      apply le_of_sq_le_sq _ hw
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h3
  · simpa [hd.odd _ ⟨j, rfl⟩] using hw

theorem p20 {ι : Type} [Fintype ι] [DecidableEq ι] (hH : Fintype.card ι = 84480)
    {d : ℕ → ℝ} (hd : DBH d) {U : Matrix ι ι ℝ} (hU : Flat U)
    (h30 : nrm (γ ι) 30 (Num.P20 d U) ≤ 1 / 2 ^ 9) : nrm (γ ι) 20 (Num.P20 d U) ≤ 1 / 2 ^ 19 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have ok : ∀ i ≤ 17, (row i).OK := fun i hi => rows_ok i (mem_range.2 (by omega))
  have key := herm_l5_lp d U hU (range 19) 20 30 (by norm_num) (by norm_num) 17
    (fun i k => (row i).R k) (fun i => 84480 * ((row i).s : ℝ) ^ 2) (fun i => (row i).th)
    (fun i => (row i).L) (fun i => (row i).t4) (fun i => (row i).tau) (fun i => 3 / 2 ^ (row i).a)
    (fun i hi => R_pos _ (ok i hi)) (fun i _ => by positivity)
    (fun i hi => by exact_mod_cast (ok i hi).2.1)
    (fun i hi => by
      have : (6 : ℝ) ≤ (row i).L := by exact_mod_cast (ok i hi).2.2.1
      linarith)
    (fun i => by exact_mod_cast tau_nonneg i)
    (fun i hi => by rw [hH]; exact level_le _ (ok i hi) d (d_le hd))
    (fun i hi => by rw [hH]; exact mass_le _ (ok i hi))
  set I30 : ℝ := ∫ y, |∑ k ∈ range 19, FrK d U 1 k y| ^ (30 : ℝ) ∂γ ι with hI
  have I0 : 0 ≤ I30 := integral_nonneg fun _ => by positivity
  have h30' : I30 ^ (1 / 30 : ℝ) ≤ 1 / 2 ^ 9 := h30
  have f1 : I30 ^ (20 / 30 : ℝ) ≤ 1 / 2 ^ 180 := by
    have : I30 ^ (20 / 30 : ℝ) = (I30 ^ (1 / 30 : ℝ)) ^ 20 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul I0]; norm_num
    rw [this]
    calc _ ≤ ((1 : ℝ) / 2 ^ 9) ^ 20 := pow_le_pow_left₀ (by positivity) h30' 20
      _ = _ := by norm_num
  have f2 : ((3 : ℝ) / 2 ^ (row 17).a) ^ (1 - 20 / 30 : ℝ) ≤ 1 / 2 ^ 226 := by
    have ha : (row 17).a = 680 := by decide
    have : (3 : ℝ) / 2 ^ 680 ≤ (1 / 2 ^ 226) ^ 3 := by
      rw [show (680 : ℕ) = 226 * 3 + 2 from rfl, pow_add, pow_mul, one_div, inv_pow]
      have : (0 : ℝ) < (2 ^ 226) ^ 3 := by positivity
      generalize ((2 : ℝ) ^ 226) ^ 3 = z at this
      rw [div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ this.ne']; norm_num
    rw [ha]
    calc _ ≤ (((1 : ℝ) / 2 ^ 226) ^ 3) ^ (1 - 20 / 30 : ℝ) :=
          Real.rpow_le_rpow (by positivity) this (by norm_num)
      _ = _ := by
          rw [show (1 - 20 / 30 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have tot : ((row 0).tau : ℝ) ^ 20 + ∑ i ∈ range 17, 3 / 2 ^ (row i).a * ((row (i + 1)).tau : ℝ) ^ 20
      + 1 / 2 ^ 180 * (1 / 2 ^ 226) ≤ (1 / 2 ^ 19 : ℝ) ^ 20 := by
    have := (Rat.cast_le (K := ℝ)).2 total_ok
    push_cast at this
    exact this
  have f3 := mul_le_mul f1 f2 (by positivity) (by positivity)
  have e20 : ∀ x : ℝ, x ^ (20 : ℝ) = x ^ 20 := fun x => by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have fin : ∫ y, |Num.P20 d U y| ^ (20 : ℝ) ∂γ ι ≤ (1 / 2 ^ 19 : ℝ) ^ 20 := by
    refine key.trans (le_trans ?_ tot)
    simp only [e20]
    linarith
  unfold nrm
  calc _ ≤ ((1 / 2 ^ 19 : ℝ) ^ 20) ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) fin (by norm_num)
    _ = _ := by
        rw [show (1 / 20 : ℝ) = ((20 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

end Moulin.Proof.Renyi.H.Hl5
