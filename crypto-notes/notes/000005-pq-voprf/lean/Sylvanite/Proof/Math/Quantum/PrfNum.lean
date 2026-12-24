import Sylvanite.Spec.Math.Quantum.PrfNum
import Sylvanite.Proof.Math.Quantum.PrfMain
import Sylvanite.Proof.Math.Quantum.OmuNum
import Sylvanite.Proof.Math.Quantum.KeyGenOmu
import Sylvanite.Spec.Final.QClaims
/-!
Lemmas for the closed-form error of pseudorandomness in the QROM: numeric bounds, the bound `guess_closed'`, and
`PrfHyp`, the facts about a suite that the closed bound uses.
-/
open ENNReal
namespace Sylvanite
open Quantum Suite Seeding

/-- `rt x ≤ y / 2^b` when `x ≤ y² n / 2^a` and `n ≤ 2^(a - 2b)`. -/
theorem rt_le_pow {x : ℝ≥0∞} (y n : ℝ≥0∞) (a b c : ℕ) (h : x ≤ y ^ 2 * (n * (2 ^ a)⁻¹))
    (hn : n ≤ 2 ^ c) (e : b * 2 + c = a) : rt x ≤ y * (2 ^ b)⁻¹ := by
  refine rt_le_of_le_sq (h.trans ?_)
  rw [mul_pow, ← ENNReal.inv_pow (n := 2), ← pow_mul]
  gcongr
  exact two_pow_inv_le _ c hn e

theorem small_closed (x : ℝ≥0∞) {T : ℕ} (h : 1 ≤ T) :
    rt (x + (T ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24) + T / 2 ^ num(digestBits - 18) + 1 / 2 ^ 207) + 256 * ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹)) +
      T / 2 ^ num(digestBits / 2 - 11) ≤ rt x + (1 / 2 ^ 103 + T / 2 ^ num(digestBits / 2 - 12) + T ^ 2 / 2 ^ num(fpBits / 2 - 12)) := by
  have h1 : (1 : ℝ≥0∞) ≤ T := by exact_mod_cast h
  have a : rt ((T : ℝ≥0∞) ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24)) ≤ T ^ 2 * (2 ^ num(fpBits / 2 - 12))⁻¹ :=
    rt_le_pow _ 1 num(fpBits / 2 * 2 - 24) num(fpBits / 2 - 12) 0 (by
      rw [one_mul, div_eq_mul_inv, ← pow_mul]; gcongr; norm_num) (by norm_num) rfl
  have b : rt ((T : ℝ≥0∞) / 2 ^ num(digestBits - 18)) ≤ T * (2 ^ num(digestBits / 2 - 9))⁻¹ :=
    rt_le_pow _ 1 num(digestBits - 18) num(digestBits / 2 - 9) 0 (by
      rw [one_mul, div_eq_mul_inv]; gcongr; exact le_self_pow₀ h1 two_ne_zero) (by norm_num) rfl
  have c : rt (1 / 2 ^ 207 + 256 * ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹)) ≤ 1 * (2 ^ 103)⁻¹ :=
    rt_le_pow _ 2 207 103 1 (by
      rw [one_pow, one_mul, one_div, two_mul, ← mul_assoc]; gcongr
      exact two_pow_inv_le _ 49 (by norm_num) rfl) (by norm_num) rfl
  have d : ((2 : ℝ≥0∞) ^ num(digestBits / 2 - 9))⁻¹ + (2 ^ num(digestBits / 2 - 11))⁻¹ ≤ (2 ^ num(digestBits / 2 - 12))⁻¹ := by
    refine le_trans (add_le_add (b := (2 ^ num(digestBits / 2 - 11))⁻¹) (ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)) le_rfl) ?_
    rw [← two_mul]; exact two_pow_inv_le _ 1 (by norm_num) rfl
  calc _ = rt (x + ((T : ℝ≥0∞) ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24) + (T / 2 ^ num(digestBits - 18) +
        (1 / 2 ^ 207 + 256 * ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹))))) + T / 2 ^ num(digestBits / 2 - 11) := by congr 2; ring
    _ ≤ rt x + (T ^ 2 * (2 ^ num(fpBits / 2 - 12))⁻¹ + (T * (2 ^ num(digestBits / 2 - 9))⁻¹ + 1 * (2 ^ 103)⁻¹)) + T / 2 ^ num(digestBits / 2 - 11) := by
        grw [rt_add_le x, rt_add_le (_ / 2 ^ num(fpBits / 2 * 2 - 24)), rt_add_le (_ / 2 ^ num(digestBits - 18)), a, b, c]
    _ = rt x + (1 / 2 ^ 103 + T * ((2 ^ num(digestBits / 2 - 9))⁻¹ + (2 ^ num(digestBits / 2 - 11))⁻¹) + T ^ 2 / 2 ^ num(fpBits / 2 - 12)) := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ _ := by rw [div_eq_mul_inv (T : ℝ≥0∞)]; gcongr

namespace Final.QPrf
open Suite.QPrf Points

theorem guess_closed' {S : Suite} {w : ℝ≥0∞} (hw : w ≤ (2 ^ num(fpBits - 1))⁻¹)
    (hl : 2 ^ num(digestBits) ≤ S.P.l * (5 * 2 ^ num(digestBits - level - 3))) (two : Bool) {n q qE qV T : ℕ}
    (hT : q + qE + qV + (qE * S.P.nMain + 1) ≤ T) :
    guessErr S (64 * w) two n q qE qV ≤ (if two then (T : ℝ≥0∞) / n else 1) * (2 ^ num(level))⁻¹ +
      T ^ 3 * (512 * (2 ^ num(fpBits - 1))⁻¹) := by
  have hl' : (S.P.l : ℝ≥0∞)⁻¹ ≤ (2 ^ num(level))⁻¹ :=
    ENNReal.inv_le_inv.2 (by exact_mod_cast (by omega : 2 ^ num(level) ≤ S.P.l))
  refine add_le_add ?_ ?_
  · cases two
    · simpa using hl'
    · simp only [if_true]; gcongr; omega
  · grw [clashErr, hw, (by exact_mod_cast hT : ((q + qE + qV + (qE * S.P.nMain + 1) : ℕ) : ℝ≥0∞) ≤ T)]
    exact le_of_eq (by ring)

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

theorem zero_K2 : (⟨0, 0, 0, 0, 0, 0⟩ : P.KeyCoins).K2 := fun i => by
  have h : P.short 0 = 0 := by
    simp only [Params.short, ZMod.val_zero]; simp
    exact mul_eq_zero_of_right _ (Neg.coeff.injective (by simp [Pi.zero_def]))
  have g : (⟨0, 0, 0, 0, 0, 0⟩ : P.KeyCoins).G' = 0 := by
    ext a b; simp [Params.KeyCoins.G', Params.PkWit.K, Params.PkWit.diag, Params.KeyCoins.wit, h]
  rw [g]
  simp [Neg.nsqV, Neg.nsq, sq_nonneg]

include T in
theorem standIn_decrypts (π) : Decrypts (standIn (C := C) (N := N) π) :=
  keysDecrypt (S := C.suite N) T.noWrap _ rfl zero_K2

set_option maxRecDepth 8000 in
theorem after_le {u z q e v n : ℕ} (hz : z ≤ 2 ^ 43)
    (h : q + 2 ^ 9 * (e + 1) + 2 * v + 2 ^ 43 * (u + 1) ≤ n) : u * z + (q + e) + 256 ≤ n := by
  have := Nat.mul_le_mul_left u hz
  generalize 2 ^ 43 = y at *
  nlinarith

set_option maxRecDepth 8000 in
theorem counts_le {u q e v n a b : ℕ} (hs : 2 * a + b ≤ 511)
    (h : q + 2 ^ 9 * (e + 1) + 2 * v + 2 ^ 43 * (u + 1) ≤ n) :
    (e * a + (b + 1)) ^ 2 ≤ n ^ 3 ∧ q + e + e + v + (e * a + 1) ≤ n ∧ 1 ≤ n ∧ e ≤ n ∧ u + 1 ≤ n ∧
      q + 2 ^ 9 * e + 2 * v + 2 ^ 43 * (u + 1) + 2 ≤ n ∧ a ≤ 256 := by
  have : e * a ≤ e * 256 := Nat.mul_le_mul_left _ (by omega)
  have h' : u + 1 ≤ 2 ^ 43 * (u + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  generalize 2 ^ 43 * (u + 1) = y at *
  refine ⟨(Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The facts about a suite that the closed bound uses. -/
structure PrfHyp (Xk : (C.suite N).pk.Sim) (Y : PMF Xk.Z) (rs : P.MatA → PMF (C.suite N).H.RA)
    (K cc cv : ℕ) : Prop where
  key : ∃ r c a cp cv', (C.suite N).OmuNums r c K cv ∧ QKeyHyp Xk Y rs cp cv' deltaPk (maskLoss c)
    (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ∧ P.keyTries * (cp + 1) ≤ 2 ^ 41 ∧ a ≠ 0 ∧
    (C.suite N).KeyRate (2 ^ 41) a ∧ ∀ x, x / a = ENNReal.ofReal r * x
  spread : (C.suite N).H.Spread (Consts.wideMax P) (64 * Consts.wideMax P)
  fold : ∀ e, 0 < e → e < 2 ^ P.f → Nat.Coprime e P.l
  seed : (Fintype.card (C.suite N).H.Seed : ℝ≥0∞) = 2 ^ num(digestBits)
  kid : Fintype.card (C.suite N).H.Kid = 2 ^ num(digestBits)
  cc : cc ≤ 32
  cpk : 256 * (3 * T.cpk + 8) + 1 ≤ 2 ^ 43
  ε : T.ε = (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹
  fresh : (typ T).FreshCore T.model (1 / 2 ^ num(digestBits - 23))

end Final.QPrf
end Sylvanite
