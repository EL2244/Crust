import Graupel.Proof.TwoUpFit
import Graupel.Proof.UpElseRow
/-! # Flat Graupel: errors under integer matrices -/
noncomputable section
namespace Graupel.Flat.Shift
open Classical Finset Function Common
open Graupel.Proof
open Common.Negacyclic (divNat_pair modNat_pair)
variable {n m : ℕ} {x : Fin m → ZQ} {r r' : Fin m → ℝ} {cap a s : ℝ}

/-- The value is r within b, modulo 1. -/
def Close (x : ZQ) (r b : ℝ) : Prop := ∃ e, |e| ≤ b ∧ EqModOne x (r + e)
namespace Close
variable {x y : ZQ} {r t b c : ℝ}
theorem mono (h : Close x r b) (l : b ≤ c) : Close x r c := let ⟨e, he, a⟩ := h; ⟨e, he.trans l, a⟩
theorem add (h : Close x r b) (h' : Close y t c) : Close (x + y) (r + t) (b + c) := let ⟨e, he, a⟩ := h; let ⟨f, hf, a'⟩ := h'
  ⟨e + f, (abs_add_le _ _).trans (add_le_add he hf), (a.add a').shift 0 (by push_cast; ring)⟩
theorem times (h : Close x r b) (z : ℤ) (hz : |(z : ℝ)| ≤ c) : Close (z * x) (z * r) (c * b) := let ⟨e, he, a⟩ := h
  ⟨z * e, by rw [abs_mul]; exact mul_le_mul hz he (abs_nonneg _) ((abs_nonneg _).trans hz), (a.times z).shift 0 (by push_cast; ring)⟩
theorem shift (h : Close x r b) (z : ℤ) (e : t = r + z) : Close x t b := let ⟨f, hf, a⟩ := h
  ⟨f, hf, a.shift z (by rw [e]; ring)⟩
theorem sum {ι : Type} (I : Finset ι) {x : ι → ZQ} {r : ι → ℝ} (h : ∀ i ∈ I, Close (x i) (r i) b) :
    Close (∑ i ∈ I, x i) (∑ i ∈ I, r i) (#I * b) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [EqModOne]⟩
  | insert a I ha ih =>
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha]
    exact ((h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))).mono (by push_cast; linarith)
theorem neg (h : Close x r b) : Close (-x) (-r) b := by simpa using h.times (-1) (c := 1) (by simp)
end Close
theorem within_each (h : Within x r cap) (c : 0 ≤ cap) (i) : Close (x i) (r i) cap := let ⟨e, he, a⟩ := h
  ⟨e i, abs_le_of_sq_le_sq ((single_le_sum (f := fun i => e i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans he) c, a i⟩
theorem within_of_each (h : ∀ i, Close (x i) (r i) cap) (hs : (m : ℝ) ≤ s ^ 2) : Within x r (s * cap) := by
  choose e he a using h
  refine ⟨e, (sum_le_card_nsmul _ _ (cap ^ 2) fun i _ => sq_le_sq' (abs_le.1 (he i)).1 (abs_le.1 (he i)).2).trans ?_, a⟩
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
theorem within_shift (h : Within x r cap) (e : ∀ i, ∃ z : ℤ, r' i = r i + z) : Within x r' cap := let ⟨f, hf, a⟩ := h
  ⟨f, hf, fun i => let ⟨z, hz⟩ := e i; (a i).shift z (by rw [hz]; ring)⟩
theorem within_append (h : Within x r cap) : Within (Fin.append (0 : Fin n → ZQ) x) (Fin.append (0 : Fin n → ℝ) r) cap := by
  obtain ⟨e, he, a⟩ := h
  refine ⟨Fin.append 0 e, by simpa [Fin.sum_univ_add] using he, fun i => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [EqModOne]
  · simpa using a i
theorem within_matrix (A : Fin n → Fin m → ℤ) (h : Within x r cap) (hA : ∀ i j, |(A i j : ℝ)| ≤ a) (hs : (n * m : ℝ) ≤ s ^ 2) :
    Within (fun i => ∑ j, A i j * x j) (fun i => ∑ j, A i j * r j) (a * s * cap) := by
  obtain ⟨e, he, c⟩ := h
  refine ⟨fun i => ∑ j, A i j * e j, (sum_le_card_nsmul _ _ (m * a ^ 2 * cap ^ 2) fun i _ => ?_).trans ?_, fun i => ?_⟩
  · refine (sum_mul_sq_le_sq_mul_sq _ _ e).trans (mul_le_mul ?_ he (by positivity) (by positivity))
    refine (sum_le_card_nsmul _ _ (a ^ 2) fun j _ => sq_le_sq' (abs_le.1 (hA i j)).1 (abs_le.1 (hA i j)).2).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg a) (sq_nonneg cap))
    linarith [mul_pow (a * s) cap 2, mul_pow a s 2, show (a * s * cap) ^ 2 = s ^ 2 * (a ^ 2 * cap ^ 2) by ring]
  · exact (EqModOne.sum univ fun j _ => (c j).times (A i j)).shift 0 (by simp only [mul_add, sum_add_distrib]; push_cast; ring)

/-- The entries of a row of polynomials as a matrix on coefficients. -/
def signed (a : Fin n → Fin 256 → ℤ) (k : Fin 256) (j : Fin (n * 256)) : ℤ :=
  if j.modNat ≤ k then a j.divNat (k - j.modNat) else -a j.divNat (k - j.modNat)
theorem sum_ringMul {S : Type} [CommRing S] (a : Fin n → Fin 256 → ℤ) (v : Vec n S) (k : Fin 256) :
    ∑ c, ringMul (fun e => (a c e : S)) v c k = ∑ j, (signed a k j : S) * v j := by
  rw [Up.sum_rows]
  simp only [ringMul, signed, divNat_pair, modNat_pair, Int.cast_ite, Int.cast_neg]
theorem signed_le {N : ℕ} [NeZero N] (a : Fin n → Fin 256 → ZMod N) (k j) :
    |(signed (fun c e => (a c e).valMinAbs) k j : ℝ)| ≤ (N / 2 : ℕ) := by
  have one (y : ZMod N) : |(y.valMinAbs : ℝ)| ≤ (N / 2 : ℕ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_le]; exact y.natAbs_valMinAbs_le
  unfold signed; split_ifs
  · exact one _
  · rw [Int.cast_neg, abs_neg]; exact one _
/-- A residue over its modulus is any integer of its class over the modulus, up to an integer. -/
theorem val_div (N : ℕ) [NeZero N] (z : ℤ) : ∃ w : ℤ, ((z : ZMod N).val : ℝ) / N = z / N + w := by
  refine ⟨-(z / N), ?_⟩
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have := congrArg (Int.cast : ℤ → ℝ) ((ZMod.val_intCast (n := N) z).trans (Int.emod_def z N))
  push_cast at this ⊢
  rw [this]; field_simp; ring
/-- The integer nearest to Q u / N, over Q, is u / N within 1 / Q. -/
theorem rounded (N u : ℕ) (h : 0 < N) : Close ((2 * Q * u + N) / (2 * N) : ℕ) (u / N) (1 / realQ) := by
  set w : ℕ := (2 * Q * u + N) / (2 * N) with hw
  have t0 : (0 : ℝ) < N := by exact_mod_cast h
  have Q0 : 0 < realQ := by norm_num [realQ]
  refine ⟨w / realQ - u / N, ?_, (Up.aims_nat w).shift 0 (by push_cast; ring)⟩
  have h1 : (2 * N * w : ℝ) ≤ 2 * realQ * u + N := by rw [Up.q6]; exact_mod_cast Nat.mul_div_le _ _
  have h2 : (2 * realQ * u + N : ℝ) < 2 * N * (w + 1) := by
    rw [Up.q6]; exact_mod_cast Nat.lt_mul_div_succ _ (by omega)
  rw [show w / realQ - u / N = (w - realQ * u / N) / realQ by field_simp, abs_div, abs_of_pos Q0]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) Q0.le
  · have : realQ * u / N ≤ w + 1 := by rw [div_le_iff₀ t0]; nlinarith
    linarith
  · have : w - 1 ≤ realQ * u / N := by rw [le_div_iff₀ t0]; nlinarith
    linarith
end Graupel.Flat.Shift
