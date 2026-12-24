import Graupel.Proof.GNormSpec
import Graupel.Proof.Rejection.Herm
import Graupel.Proof.Rejection.HermTailE4
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal Nat

namespace Mldsa.LawG.At120.Hl5
open Mldsa.LawG.HermSpec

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

def wl : List ℚ := [0, 0, 1931713/144115188075855872, 555511/1125899906842624, 48411/134217728, 266751/2097152, 1159143/262144, 748579/8192, 529351/512, 552479/64]
def rows : List Row := [
  ⟨16, 393/16384, 71/32768, 853/128, 217/64, 1115/268435456, 21, [1, 1, 267/32, 10/1, 91/8, 197/16, 421/32, 14/1, 237/16, 247/16], [0, 0, 118, 175, 233, 279, 325, 376, 430, 475]⟩,
  ⟨32, 8761/262144, 87/32768, 2089/256, 461/128, 8755/536870912, 21, [1, 1, 237/32, 141/16, 317/32, 11/1, 379/32, 101/8, 429/32, 449/32], [0, 0, 127, 183, 235, 295, 347, 400, 458, 508]⟩,
  ⟨46, 1307/32768, 189/65536, 1187/128, 241/64, 4885/134217728, 20, [1, 1, 215/32, 8/1, 149/16, 321/32, 11/1, 379/32, 101/8, 211/16], [0, 0, 124, 178, 245, 287, 350, 411, 473, 521]⟩,
  ⟨58, 11715/262144, 407/131072, 2593/256, 997/256, 16775/268435456, 20, [1, 1, 51/8, 125/16, 71/8, 319/32, 339/32, 179/16, 191/16, 403/32], [0, 0, 125, 190, 248, 317, 361, 406, 467, 525]⟩,
  ⟨70, 12851/262144, 103/32768, 699/64, 515/128, 13149/134217728, 20, [1, 1, 191/32, 117/16, 135/16, 37/4, 41/4, 347/32, 23/2, 12/1], [0, 0, 120, 182, 245, 297, 369, 416, 472, 518]⟩,
  ⟨82, 6947/131072, 49/16384, 373/32, 1069/256, 19495/134217728, 18, [1, 1, 47/8, 57/8, 8/1, 289/32, 79/8, 337/32, 45/4, 95/8], [0, 0, 126, 187, 238, 306, 369, 423, 487, 547]⟩,
  ⟨94, 14865/262144, 359/131072, 1581/128, 35/8, 3451/16777216, 18, [1, 1, 183/32, 109/16, 8/1, 35/4, 77/8, 325/32, 341/32, 361/32], [0, 0, 128, 183, 255, 307, 375, 420, 465, 525]⟩,
  ⟨106, 493/8192, 333/131072, 1665/128, 295/64, 18881/67108864, 17, [1, 1, 43/8, 53/8, 31/4, 273/32, 37/4, 317/32, 341/32, 355/32], [0, 0, 120, 184, 254, 310, 367, 424, 495, 539]⟩,
  ⟨120, 2097/32768, 19/8192, 879/64, 631/128, 26299/67108864, 17, [1, 1, 171/32, 207/32, 119/16, 265/32, 9/1, 153/16, 163/16, 347/32], [0, 0, 127, 187, 249, 311, 370, 420, 480, 548]⟩,
  ⟨136, 17851/262144, 69/32768, 3717/256, 1369/256, 9257/16777216, 17, [1, 1, 167/32, 201/32, 115/16, 255/32, 279/32, 299/32, 159/16, 331/32], [0, 0, 129, 188, 248, 307, 370, 428, 487, 530]⟩,
  ⟨156, 19109/262144, 247/131072, 1977/128, 1523/256, 13571/16777216, 17, [1, 1, 79/16, 6/1, 109/16, 31/4, 271/32, 145/16, 307/32, 163/16], [0, 0, 124, 185, 239, 312, 375, 432, 487, 553]⟩,
  ⟨180, 10259/131072, 219/131072, 1055/64, 433/64, 2547/2097152, 18, [1, 1, 77/16, 191/32, 53/8, 15/2, 129/16, 279/32, 37/4, 155/16], [0, 0, 127, 197, 244, 315, 366, 431, 488, 538]⟩,
  ⟨215, 11207/131072, 47/32768, 2291/128, 2095/256, 4291/2097152, 18, [1, 1, 145/32, 89/16, 205/32, 113/16, 123/16, 133/16, 285/32, 301/32], [0, 0, 124, 188, 251, 307, 366, 431, 498, 559]⟩,
  ⟨265, 12437/131072, 79/65536, 5053/256, 677/64, 4051/1048576, 17, [1, 1, 17/4, 83/16, 191/32, 213/32, 233/32, 251/32, 265/32, 71/8], [0, 0, 122, 183, 244, 306, 368, 430, 482, 558]⟩,
  ⟨335, 27955/262144, 509/524288, 353/16, 1889/128, 16903/2097152, 19, [1, 1, 4/1, 39/8, 179/32, 201/32, 219/32, 117/16, 63/8, 131/16], [0, 0, 123, 184, 244, 310, 371, 426, 498, 541]⟩,
  ⟨435, 31845/262144, 201/262144, 3201/128, 2857/128, 9975/524288, 18, [1, 1, 15/4, 145/32, 171/32, 23/4, 101/16, 219/32, 231/32, 241/32], [0, 0, 125, 184, 259, 301, 366, 434, 486, 532]⟩,
  ⟨560, 18061/131072, 317/524288, 7235/256, 551/16, 11965/262144, 19, [1, 1, 113/32, 137/32, 157/32, 43/8, 189/32, 199/32, 53/8, 225/32], [0, 0, 128, 190, 252, 305, 372, 415, 475, 540]⟩,
  ⟨680, 19899/131072, 33/65536, 497/16, 781/16, 24221/262144, 19, [1, 1, 53/16, 4/1, 73/16, 5/1, 11/2, 187/32, 25/4, 209/32], [0, 0, 126, 186, 244, 296, 362, 412, 476, 524]⟩]

def ln2 : ℚ := 6931471808 / 10 ^ 10
def c64 : ℚ := 1015748 / 10 ^ 6
def Row.R (r : Row) (k : ℕ) : ℚ := r.Rs.getD (k / 2) 1
def Row.n (r : Row) (k : ℕ) : ℕ := r.ns.getD (k / 2) 0
def w (k : ℕ) : ℚ := if k % 2 = 0 then wl.getD (k / 2) 0 else 0
def Row.E1 (r : Row) : ℚ :=
  3 * r.th + 105 * r.th ^ 2 / 2 + r.th ^ 3 * 10395 / 6 / (1 - 72 * r.th) ^ 7 + (r.L - 6) * (4 / 5) / 2 ^ r.c

def Row.OK (r : Row) : Prop :=
  0 ≤ r.s ∧ 0 ≤ r.th ∧ 6 ≤ r.L ∧ 72 * r.th < 1 ∧ 0 ≤ r.tau ∧
  (r.a + 1 : ℕ) * ln2 ≤ 20480 * r.s ^ 2 ∧ (r.a + 16 : ℕ) * ln2 ≤ r.L ^ 2 / 2 ∧
  r.c * ln2 ≤ 18 - 1296 * r.th ∧ r.c * ln2 ≤ r.L ^ 2 / 2 - r.th * r.L ^ 4 ∧
  r.a * ln2 ≤ r.th * 20480 * r.t4 - 20480 * r.E1 ∧
  (∀ k ∈ range 19, 0 < r.R k ∧
    r.R k ^ 2 * (2 * r.s + 2 * r.s ^ 2) / 2 + r.R k ^ 4 * r.t4 / (6 * 20480) ≤ (r.n k : ℚ) / 64 ∨ w k = 0 ∧ 0 < r.R k) ∧
  ∑ k ∈ range 19, 20480 * w k / r.R k ^ k * c64 ^ r.n k ≤ r.tau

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
    + 1 / 2 ^ 140 * (1 / 2 ^ 226) ≤ (1 / 2 ^ 16 : ℚ) ^ 20 := by decide +kernel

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
    2 * Real.exp (-(20480 * (r.s : ℝ) ^ 2)) + 2 * (20480 : ℕ) * Real.exp (-(r.L : ℝ) ^ 2 / 2)
      + Real.exp (-(r.th * (20480 : ℕ) * r.t4)) * E4 r.th r.L ^ 20480 ≤ 3 / 2 ^ r.a := by
  have hE := E4_le r h
  obtain ⟨-, -, -, -, -, h6, h7, -, -, h10, -⟩ := h
  have h6' : ((r.a + 1 : ℕ) : ℝ) * (ln2 : ℝ) ≤ 20480 * (r.s : ℝ) ^ 2 := by exact_mod_cast h6
  have h7' : ((r.a + 16 : ℕ) : ℝ) * (ln2 : ℝ) ≤ (r.L : ℝ) ^ 2 / 2 := by exact_mod_cast h7
  have h10' : (r.a : ℝ) * (ln2 : ℝ) ≤ r.th * 20480 * r.t4 - 20480 * r.E1 := by exact_mod_cast h10
  have a1 := exp_neg_le h6'
  have a2 := exp_neg_le h7'
  have a3 := exp_neg_le h10'
  have hE0 : 0 ≤ E4 r.th r.L := integral_nonneg fun _ => (Real.exp_pos _).le
  have a4 : E4 r.th r.L ^ 20480 ≤ Real.exp (20480 * r.E1) := by
    have : E4 r.th r.L ≤ Real.exp r.E1 := hE.trans (by linarith [Real.add_one_le_exp (r.E1 : ℝ)])
    have h2 := pow_le_pow_left₀ hE0 this 20480
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at h2
  have a5 : Real.exp (-(r.th * (20480 : ℕ) * r.t4)) * E4 r.th r.L ^ 20480 ≤ 1 / 2 ^ r.a := by
    refine (mul_le_mul_of_nonneg_left a4 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine le_trans (le_of_eq ?_) a3
    congr 1; push_cast; ring
  have hp : (0 : ℝ) < 2 ^ r.a := by positivity
  have b1 : 2 * Real.exp (-(20480 * (r.s : ℝ) ^ 2)) ≤ 1 / 2 ^ r.a := by
    have : (1 : ℝ) / 2 ^ (r.a + 1) = 1 / 2 ^ r.a / 2 := by rw [pow_succ]; field_simp
    linarith
  have b2 : 2 * (20480 : ℕ) * Real.exp (-(r.L : ℝ) ^ 2 / 2) ≤ 1 / 2 ^ r.a := by
    have e : (1 : ℝ) / 2 ^ (r.a + 16) = 1 / 2 ^ r.a / 65536 := by rw [pow_add]; field_simp; norm_num
    have e' : -(r.L : ℝ) ^ 2 / 2 = -((r.L : ℝ) ^ 2 / 2) := by ring
    have : (0 : ℝ) < 1 / 2 ^ r.a := by positivity
    rw [e']; push_cast; linarith
  have : (3 : ℝ) / 2 ^ r.a = 1 / 2 ^ r.a + 1 / 2 ^ r.a + 1 / 2 ^ r.a := by ring
  linarith

lemma w_nonneg : ∀ k ∈ range 19, 0 ≤ w k := by decide +kernel

lemma level_le (r : Row) (h : r.OK) (d : ℕ → ℝ) (hd : ∀ k ∈ range 19, |d k| * √(k ! : ℝ) ≤ w k) :
    ∑ k ∈ range 19, l5 20480 (d k) k (r.R k)
      (2 * √(20480 * (r.s : ℝ) ^ 2 / (20480 : ℕ)) + 2 * (20480 * (r.s : ℝ) ^ 2) / (20480 : ℕ)) r.t4 ≤ r.tau := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, h11, h12⟩ := h
  have h1' : (0 : ℝ) ≤ r.s := by exact_mod_cast h1
  have e : 2 * √(20480 * (r.s : ℝ) ^ 2 / (20480 : ℕ)) + 2 * (20480 * (r.s : ℝ) ^ 2) / (20480 : ℕ)
      = 2 * r.s + 2 * (r.s : ℝ) ^ 2 := by
    have : 20480 * (r.s : ℝ) ^ 2 / (20480 : ℕ) = (r.s : ℝ) ^ 2 := by push_cast; ring
    rw [this, Real.sqrt_sq h1']; push_cast; ring
  rw [e]
  have h12' : ∑ k ∈ range 19, 20480 * (w k : ℝ) / (r.R k : ℝ) ^ k * (c64 : ℝ) ^ r.n k ≤ r.tau := by
    exact_mod_cast h12
  refine (sum_le_sum fun k hk => ?_).trans h12'
  have hw : (0 : ℝ) ≤ w k := by exact_mod_cast w_nonneg k hk
  have hdk := hd k hk
  have h0 : 0 ≤ |d k| * √(k ! : ℝ) := by positivity
  unfold l5
  rcases h11 k hk with ⟨hR, ht⟩ | ⟨hz, hR⟩
  · have hR' : (0 : ℝ) < r.R k := by exact_mod_cast hR
    have ht' : (r.R k : ℝ) ^ 2 * (2 * r.s + 2 * (r.s : ℝ) ^ 2) / 2
        + (r.R k : ℝ) ^ 4 * r.t4 / (6 * (20480 : ℕ)) ≤ (r.n k : ℝ) / 64 := by
      have := (Rat.cast_le (K := ℝ)).2 ht
      push_cast at this ⊢
      exact this
    have hx := exp_le_c64 ht'
    calc _ = 20480 * (|d k| * √(k ! : ℝ)) / (r.R k : ℝ) ^ k * Real.exp ((r.R k : ℝ) ^ 2 *
          (2 * r.s + 2 * (r.s : ℝ) ^ 2) / 2 + (r.R k : ℝ) ^ 4 * r.t4 / (6 * (20480 : ℕ))) := by
          push_cast; ring
      _ ≤ _ := by gcongr
  · have hz' : (w k : ℝ) = 0 := by exact_mod_cast hz
    have : |d k| * √(k ! : ℝ) = 0 := le_antisymm (hz' ▸ hdk) h0
    have e2 : ((20480 : ℕ) : ℝ) * |d k| * √(k ! : ℝ) = 0 := by rw [mul_assoc, this, mul_zero]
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

theorem p20 {ι : Type} [Fintype ι] [DecidableEq ι] (hH : Fintype.card ι = 20480)
    {d : ℕ → ℝ} (hd : DBH d) {U : Matrix ι ι ℝ} (hU : Flat U)
    (h30 : nrm (gaussian ι) 30 (Num.P20 d U) ≤ 1 / 2 ^ 7) : nrm (gaussian ι) 20 (Num.P20 d U) ≤ 1 / 2 ^ 16 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have ok : ∀ i ≤ 17, (row i).OK := fun i hi => rows_ok i (mem_range.2 (by omega))
  have key := herm_l5_lp d U hU (range 19) 20 30 (by norm_num) (by norm_num) 17
    (fun i k => (row i).R k) (fun i => 20480 * ((row i).s : ℝ) ^ 2) (fun i => (row i).th)
    (fun i => (row i).L) (fun i => (row i).t4) (fun i => (row i).tau) (fun i => 3 / 2 ^ (row i).a)
    (fun i hi => R_pos _ (ok i hi)) (fun i _ => by positivity)
    (fun i hi => by exact_mod_cast (ok i hi).2.1)
    (fun i hi => by
      have : (6 : ℝ) ≤ (row i).L := by exact_mod_cast (ok i hi).2.2.1
      linarith)
    (fun i => by exact_mod_cast tau_nonneg i)
    (fun i hi => by rw [hH]; exact level_le _ (ok i hi) d (d_le hd))
    (fun i hi => by rw [hH]; exact mass_le _ (ok i hi))
  set I30 : ℝ := ∫ y, |∑ k ∈ range 19, FrK d U 1 k y| ^ (30 : ℝ) ∂gaussian ι with hI
  have I0 : 0 ≤ I30 := integral_nonneg fun _ => by positivity
  have h30' : I30 ^ (1 / 30 : ℝ) ≤ 1 / 2 ^ 7 := h30
  have f1 : I30 ^ (20 / 30 : ℝ) ≤ 1 / 2 ^ 140 := by
    have : I30 ^ (20 / 30 : ℝ) = (I30 ^ (1 / 30 : ℝ)) ^ 20 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul I0]; norm_num
    rw [this]
    calc _ ≤ ((1 : ℝ) / 2 ^ 7) ^ 20 := pow_le_pow_left₀ (by positivity) h30' 20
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
      + 1 / 2 ^ 140 * (1 / 2 ^ 226) ≤ (1 / 2 ^ 16 : ℝ) ^ 20 := by
    have := (Rat.cast_le (K := ℝ)).2 total_ok
    push_cast at this
    exact this
  have f3 := mul_le_mul f1 f2 (by positivity) (by positivity)
  have e20 : ∀ x : ℝ, x ^ (20 : ℝ) = x ^ 20 := fun x => by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have fin : ∫ y, |Num.P20 d U y| ^ (20 : ℝ) ∂gaussian ι ≤ (1 / 2 ^ 16 : ℝ) ^ 20 := by
    refine key.trans (le_trans ?_ tot)
    simp only [e20]
    linarith
  unfold nrm
  calc _ ≤ ((1 / 2 ^ 16 : ℝ) ^ 20) ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) fin (by norm_num)
    _ = _ := by
        rw [show (1 / 20 : ℝ) = ((20 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

end Mldsa.LawG.At120.Hl5
