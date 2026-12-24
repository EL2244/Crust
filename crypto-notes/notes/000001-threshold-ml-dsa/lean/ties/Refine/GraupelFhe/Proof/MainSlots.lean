import Refine.GraupelFhe.Proof.Weights
import Refine.GraupelFhe.Proof.Each
/-! # Slots of the main ring, and their read-outs -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow

/-- Slot m of the element of the main ring with the parts y, modulo prime i. -/
def mainSlot (i : ℕ) (y : Fin 4 → RQ) (m : ℕ) : ZMod (prime i) :=
  ∑ b : Fin 4, (root i ^ 39424) ^ 2 ^ (m / 15360 + b.val) * slotOf i (m % 15360) (limbOf i (y b))
theorem MainSlots.res {v : List U32} {y : Fin 4 → RQ} (h : MainSlots v y) {i : ℕ} (hi : i < 6) :
    Res (chunk 61440 i v) 61440 fun m => 2 ^ 32 * mainSlot i y m :=
  res_chunk (by rw [h.1]; omega) fun m hm => by
    have := h.2 i hi (m / 15360) (by omega) (m % 15360) (by omega)
    rwa [show 61440 * i + 15360 * (m / 15360) + m % 15360 = 61440 * i + m by omega] at this

theorem mainSlot_phase {i : ℕ} (hi : i < 6) (h2 : (2 ^ 32 : ZMod (prime i)) * (2 ^ 32)⁻¹ = 1) (c0 c1 : Fin 4 → RQ) (σ : RQ)
    (first : Bool) (m : ℕ) :
    2 ^ 32 * mainSlot i c1 m * (2 ^ 32 * slotOf i (m % 15360) (limbOf i σ)) * (2 ^ 32)⁻¹ +
      (if first then 2 ^ 32 * mainSlot i c0 m else 0) = 2 ^ 32 * mainSlot i (fun b => c1 b * σ + if first then c0 b else 0) m := by
  obtain ⟨ev, -, -, e⟩ := exists_slot i hi (m % 15360)
  simp only [mainSlot, ← e, map_add, map_mul, Fin.sum_univ_four]
  cases first
  · simp only [Bool.false_eq_true, if_false, map_zero]
    linear_combination (2 ^ 32 * ev σ * ((root i ^ 39424) ^ 2 ^ (m / 15360 + (0 : Fin 4).val) * ev (c1 0) +
      (root i ^ 39424) ^ 2 ^ (m / 15360 + (1 : Fin 4).val) * ev (c1 1) + (root i ^ 39424) ^ 2 ^ (m / 15360 + (2 : Fin 4).val) * ev (c1 2) +
      (root i ^ 39424) ^ 2 ^ (m / 15360 + (3 : Fin 4).val) * ev (c1 3))) * h2
  · simp only [if_true]
    linear_combination (2 ^ 32 * ev σ * ((root i ^ 39424) ^ 2 ^ (m / 15360 + (0 : Fin 4).val) * ev (c1 0) +
      (root i ^ 39424) ^ 2 ^ (m / 15360 + (1 : Fin 4).val) * ev (c1 1) + (root i ^ 39424) ^ 2 ^ (m / 15360 + (2 : Fin 4).val) * ev (c1 2) +
      (root i ^ 39424) ^ 2 ^ (m / 15360 + (3 : Fin 4).val) * ev (c1 3))) * h2

/-- Coefficient k of row r of the 240 rows of coefficients. -/
def mainRow (i : ℕ) (y : Fin 4 → RQ) (r k : ℕ) : ZMod (prime i) := limbOf i (y (Fin.ofNat 4 (r / 60))) (256 * (r % 60) + k)
theorem mainSlot_rows (i : ℕ) (y : Fin 4 → RQ) (s j : ℕ) (hj : j < 256) : mainSlot i y (s * 256 + j) = ∑ r ∈ range 240,
    (root i ^ 39424) ^ 2 ^ (s / 60 + r / 60) * (root i ^ 28160) ^ 3 ^ (s / 10 % 6 + r / 10 % 6) *
      (root i ^ 17920) ^ 2 ^ (s % 10 + r % 10) * rowValue (root i ^ 385) (mainRow i y r) j := by
  rw [show 240 = 4 * 60 from rfl, sum_range_mul, Finset.sum_range, mainSlot]
  refine sum_congr rfl fun b _ => ?_
  have hb := b.isLt
  rw [slotOf_eq, wholeValue, valueAt_split, show range 60 = range (6 * 10) from rfl, sum_range_mul, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.1 ha
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have := mem_range.1 hc
  rw [show (60 * b.val + (10 * a + c)) / 60 = b.val by omega, show (60 * b.val + (10 * a + c)) / 10 % 6 = a by omega,
    show (60 * b.val + (10 * a + c)) % 10 = c by omega, show (s * 256 + j) / 15360 = s / 60 by omega,
    show (s * 256 + j) % 15360 % 256 = j by omega, show (s * 256 + j) % 15360 / 2560 = s / 10 % 6 by omega,
    show (s * 256 + j) % 15360 / 256 % 10 = s % 10 by omega, pow_add 3, pow_add 2 (s % 10), pow_mul, pow_mul, rowValue]
  have e (k : ℕ) : mainRow i y (60 * b.val + (10 * a + c)) k = limbOf i (y b) (2560 * a + 256 * c + k) := by
    rw [mainRow, show (60 * b.val + (10 * a + c)) / 60 = b.val by omega,
      show 256 * ((60 * b.val + (10 * a + c)) % 60) + k = 2560 * a + 256 * c + k by omega]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt hb)
  simp only [e]
  ring
theorem dual_read {i : ℕ} {W : ℕ → ZMod (prime i)} {w : ℕ → ℤ} (h : Dual i W w) (y : Fin 4 → RQ) (j : ℕ) (hj : j < 256) :
    ∑ s ∈ range 240, W s * (2 ^ 32 * mainSlot i y (s * 256 + j)) =
      2 ^ 32 * rowValue (root i ^ 385) (fun k => ∑ r ∈ range 240, (w r : ZMod (prime i)) * mainRow i y r k) j := by
  simp only [mainSlot_rows i y _ j hj, mul_sum]
  rw [sum_comm, sum_congr rfl fun r hr => (show _ = 2 ^ 32 * (w r * rowValue (root i ^ 385) (mainRow i y r) j) by
    rw [← h r (mem_range.1 hr), sum_mul, mul_sum]; exact sum_congr rfl fun s _ => by ring)]
  simp only [rowValue, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The ciphertext that holds polynomial n of a block. -/
def sourceOf (n : ℕ) : ℕ := (nonceSource (n / 11 % 7) (Fin.ofNat 11 n)).1
theorem nonceAt_limb {i : ℕ} (hi : i < 6) (y : Fin 8 → RQ) (n k : ℕ) (hk : k < 256) :
    (((nonceAt y (256 * n + k)).val : ℕ) : ZMod (prime i)) =
      ∑ r ∈ range 240, (weightAt n r : ZMod (prime i)) * mainRow i (fun b => y (Fin.ofNat 8 (4 * sourceOf n + b.val))) r k := by
  have e1 : Fin.ofNat 7 ((256 * n + k) / 2816) = Fin.ofNat 7 (n / 11) := by congr 1; omega
  rw [down_val hi, nonceAt, e1, readNonce, LinearMap.pi_apply, show 240 = 4 * 60 from rfl, sum_range_mul, Finset.sum_range]
  simp only [LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun t _ => ?_
  have ha := a.isLt
  have ht := t.isLt
  have e2 : (⟨(Fin.ofNat (5 * 256 + 6 * 256) (256 * n + k)).val / 256, by omega⟩ : Fin 11) = Fin.ofNat 11 n :=
    Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have e3 : Fin.ofNat 4 ((60 * a.val + t.val) / 60) = a := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  rw [e2, weightAt, mainRow, e3, show (60 * a.val + t.val) % 60 = t.val by omega, limbOf, down_val hi, coefficient,
    dif_pos (by omega), LinearMap.smul_apply, smul_eq_mul, map_mul, map_intCast]
  refine congrArg (fun x => _ * down i hi x) (congrArg (coefficients _) (Fin.ext ?_))
  simp only [Fin.val_ofNat]
  omega

end Refine.GraupelFhe
