import Refine.RimeEarned.Statement.Tests
import Refine.RimeCapped.Witness.Session.Numbers
/-! # A sample of the key check that passes the filters, and its energy on a piece that is constant in each part -/
namespace Refine.RimeEarned.Witness.Keys
open Finset Fips204 RimeCapped
open RimeCapped.Witness (cosAt cosines cosine_eq)
set_option maxRecDepth 100000

/-- The bytes of a block, and the places of 1 and of -1 in its value c'. -/
def termBytes : Bytes := [174, 178, 99, 208, 15, 184, 0, 0, 153, 162, 55, 206, 173, 129, 183, 93, 125, 96, 187, 205, 31, 210, 10, 129,
  192, 66, 97, 57, 91, 173, 144, 174, 163, 216, 49, 18, 21, 193, 80, 183, 149, 119, 89, 39, 158, 154, 61, 206, 158, 16, 89, 2, 236,
  247, 48, 35]
def termCoef (i : ℕ) : ℤ := (if (0x200080200200c004100080108c000000400000041400000044060000000a0800 : ℕ).testBit i then 1 else 0) -
  if (0x580200080080002010040080042000401000002400200080100011100400008 : ℕ).testBit i then 1 else 0
def termValue : R := .ofFn fun i => termCoef i
theorem terms_eq : terms 48 (first (termBytes.getD · 0) 136) = some termValue := by decide +kernel
theorem co_term {i : ℕ} (h : i < 256) : co termValue i = termCoef i := by simp [co, termValue, h]
theorem term_passes {ρ : Row} (hs : 1152 ≤ ρ.sq) (hp : 55296 ≤ ρ.peak) : Passes ρ termValue := by
  refine ⟨le_trans ?_ (Int.ofNat_le.2 hs), fun t h => le_trans ?_ hp⟩
  · have key : ∑ j ∈ Ico 1 128, (∑ a ∈ range 256, termCoef a * if j ≤ a then termCoef (a - j) else -termCoef (256 + a - j)) ^ 2 ≤
        ((1152 : ℕ) : ℤ) := by decide +kernel
    refine le_of_eq_of_le (sum_congr rfl fun j hj => congrArg (· ^ 2) (sum_congr rfl fun a ha => ?_)) key
    rw [mem_range] at ha; rw [mem_Ico] at hj
    rw [co_term ha, turn]
    split
    · rw [co_term (by omega)]
    · rw [co_term (by omega)]
  · have key : ∀ t < 128, (((∑ i ∈ range 256, termCoef i * cosAt cosines (i * (2 * t + 1) % 512)).natAbs + 49) ^ 2 +
      ((∑ i ∈ range 256, termCoef i * cosAt cosines ((i * (2 * t + 1) + 384) % 512)).natAbs + 49) ^ 2) >>> 40 + 1 ≤ 55296 := by
      decide +kernel
    have e (i : Fin 256) : termValue.get i = termCoef i := by simp [termValue, Vector.get]; rfl
    refine le_of_eq_of_le ?_ (key t h)
    rw [Spec, Whiteout.spectrum, ← Fin.sum_univ_eq_sum_range (fun i => termCoef i * cosAt cosines (i * (2 * t + 1) % 512)),
      ← Fin.sum_univ_eq_sum_range (fun i => termCoef i * cosAt cosines ((i * (2 * t + 1) + 384) % 512))]
    simp only [e, cosine_eq, Fin.val_ofNat, Nat.mod_eq_of_lt h]
theorem sets_some {ρ : Row} (hk : ρ.k = 6) (hm : ρ.m = 34) : (sets ρ (List.replicate 408 0)).isSome := by
  unfold sets; rw [hk, hm]; decide +kernel
/-- The sum of row j of the matrix of the product by c'. -/
def across (j : ℕ) : ℤ := ∑ b ∈ range 256, if b ≤ j then termCoef (j - b) else -termCoef (256 + j - b)
theorem across_squares : ∑ j ∈ range 256, across j ^ 2 = 1228 := by decide +kernel
theorem times_const {x : ℕ → ℤ} {v : ℤ} {p : ℕ} (h : ∀ b < 256, x (256 * (p / 256) + b) = v) : times termValue x p = v * across (p % 256) := by
  have : p % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [times, across, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  rw [h b hb, mul_comm, turn]
  split
  · rw [co_term (by omega)]
  · rw [co_term (by omega)]
theorem sum_rows (k : ℕ) : ∑ p ∈ range (256 * k), across (p % 256) ^ 2 = k * 1228 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_congr rfl (g := fun j => across j ^ 2) fun j hj => by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hj)], across_squares]
    push_cast; ring
theorem energy_le (ρ : Row) (hl : ρ.l = 5) (hk : ρ.k = 6) (hb : ρ.bW ≤ ρ.bB ∧ ρ.bA ≤ ρ.bB) {x : ℕ → ℤ} {u v : ℤ}
    (h : ∀ p < 2816, x p = if p < 1280 then u else v) (I) :
    ρ.energy (times termValue x) I ≤ ρ.b1 * (u ^ 2 * (5 * 1228)) + ρ.bB * v ^ 2 * (6 * 1228) := by
  have e1 : ∑ p ∈ range 1280, times termValue x p ^ 2 = u ^ 2 * (5 * 1228) := by
    rw [show (5 : ℤ) * 1228 = (5 : ℕ) * 1228 from rfl, ← sum_rows, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    rw [times_const (v := u) fun b hb => by rw [h _ (by omega), if_pos (by omega)], mul_pow]
  have e2 : ∑ p ∈ range 1536, (ρ.weight I p : ℤ) * times termValue x (1280 + p) ^ 2 ≤ ρ.bB * v ^ 2 * (6 * 1228) := by
    rw [show (6 : ℤ) * 1228 = (6 : ℕ) * 1228 from rfl, ← sum_rows, mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [mem_range] at hp
    rw [times_const (v := v) fun b hb => by rw [h _ (by omega), if_neg (by omega)], mul_pow, show (1280 + p) % 256 = p % 256 by omega,
      mul_assoc]
    refine mul_le_mul_of_nonneg_right (Int.ofNat_le.2 ?_) (by positivity)
    unfold Row.weight; split_ifs <;> omega
  rw [Row.energy, Row.nP, hl, hk, e1]
  exact add_le_add le_rfl e2
/-- Each sample is c' with some places, if F gives the block above under AGAIN and zeros under CHECK. -/
theorem sample_some {φ : Fns} {ρ : Row} (hk : ρ.k = 6) (hm : ρ.m = 34) (ht : ρ.P.tau = 49) (hs : 1152 ≤ ρ.sq) (hp : 55296 ≤ ρ.peak)
    (h₁ : ∀ k c l, φ.block k 19 c l = first (termBytes.getD · 0) 136) (h₂ : ∀ k c l, φ.block k 16 c l = List.replicate 136 0) :
    ∃ I, ∀ k l s, sample φ ρ k l s = some (termValue, I) := by
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (sets_some hk hm)
  refine ⟨I, fun k l s => ?_⟩
  have e : ((List.range 3).flatMap fun _ => List.replicate 136 (0 : Fin 256)) = List.replicate 408 0 := by decide +kernel
  have f {α : Type} (f : ℕ → Option α) (n : ℕ) (x : α) (h : f 0 = some x) : (List.range (n + 1)).findSome? f = some x := by
    rw [List.range_succ_eq_map, List.findSome?_cons, h]
  simp only [sample, h₁, h₂, ht, Nat.reduceSub, terms_eq, e, hI]
  rw [f _ 255 termValue (Option.filter_eq_some_iff.2 ⟨rfl, by exact @decide_eq_true _ (_) (term_passes hs hp)⟩)]
  rfl
end Refine.RimeEarned.Witness.Keys
