import Graupel.Proof.NoiseSlotRules
noncomputable section
namespace Graupel.Proof.Noise.Slots.OneHot
open Finset Graupel.Proof.Rows
open Graupel (Spot maskSpot)

def bit (σ : Spot → ℤ) (s : Spot) : ℤ := σ s * σ (partner 0 s)
def Picks (g : Fin 3) (s : Slot) : Prop :=
  s.1 = 0 ∧ ∃ k : Fin 7, k.val / 3 = g ∧ ∃ i : Fin 12, i.val < 5 ∧ maskSpot k i false = s.2
instance (g s) : Decidable (Picks g s) := by unfold Picks; infer_instance
def kept (n : Spot → ℤ) (g : Fin 3) (s : Slot) : ℤ := if Picks g s then n s.2 else 0
def group (n : Spot → ℤ) (g : Fin 3) (s : Slot) : ℤ := kept n g (s.1 + 2 * g, s.2.1, rotate s.2.2 (2 * g))
def run (n : Slot → ℤ) (s : Slot) : ℤ := ∑ d ∈ range 32, n (s.1, s.2.1, rotate s.2.2 d)
def hop (a : Fin 256) (i : Fin 5) : Fin 256 := if i.val < 4 then rotate a (32 * i) else a + 128
theorem mask_top : ∀ (k : Fin 7) (i : Fin 5), ((maskSpot k 0 false).1, rotate ⟨32 * i + 31, by omega⟩ (2 * (k / 3))) =
    maskSpot k (i.castLE (by norm_num)) false := by decide +kernel
theorem picks_iff {k : Fin 7} {z : Fin 3} (hz : z.val = k / 3) (a : Fin 256) (g : Fin 3) :
    Picks g (z + 2 * g, (maskSpot k 0 false).1, rotate a (2 * g)) ↔ g = z ∧ a.val % 32 = 31 ∧ a.val < 160 := by
  refine (and_congr_left' ((by decide : ∀ z g : Fin 3, z + 2 * g = 0 ↔ g = z) z g)).trans (and_congr_right ?_)
  rintro rfl
  refine ⟨fun ⟨k', hk, i, hi, e⟩ => ?_, fun h => ⟨k, hz.symm, ⟨a / 32, by omega⟩, by simp only; omega, ?_⟩⟩
  · have := congrArg (·.2.val) ((mask_top k' ⟨i, hi⟩).trans e)
    simp only [rotate] at this; omega
  · refine (mask_top k ⟨a / 32, by omega⟩).symm.trans (Prod.ext rfl (Fin.ext ?_))
    simp only [rotate]; omega
theorem run_row (n : Spot → ℤ) {k : Fin 7} {s : Slot} (hk : OnRow k s) (ha : s.2.2.val < 32) (i : Fin 5) :
    run (∑ g, group n g) (s.1, s.2.1, hop s.2.2 i) = n (maskSpot k (i.castLE (by norm_num)) false) := by
  obtain ⟨z, q, a⟩ := s
  obtain ⟨hz, hq⟩ := hk
  simp only at hz hq ha
  subst hq
  have val : (hop a i).val = a + 32 * i := by
    unfold hop
    split_ifs <;> simp only [rotate, Fin.val_add, show ((128 : Fin 256) : ℕ) = 128 from rfl] <;> omega
  have row (b : Fin 256) : (∑ g, group n g) (z, (maskSpot k 0 false).1, b) =
      if b.val % 32 = 31 ∧ b.val < 160 then n ((maskSpot k 0 false).1, rotate b (2 * (k / 3))) else 0 := by
    simp only [Finset.sum_apply, group, kept, picks_iff hz b, ite_and, sum_ite_eq', mem_univ, if_true, hz]
  have top : rotate (hop a i) (31 - a) = ⟨32 * i + 31, by omega⟩ := Fin.ext (by simp only [rotate, val]; omega)
  rw [run]
  refine (sum_eq_single_of_mem (31 - a.val) (mem_range.2 (by omega)) fun d hd other => ?_).trans ?_
  · refine (row _).trans (if_neg ?_)
    have := mem_range.1 hd
    simp only [rotate, val]; omega
  · refine (row _).trans ?_
    simp only [top]
    rw [if_pos (by omega)]
    exact congrArg n (mask_top k i)

def digit (b : ℤ) : ℕ := ((1 - b) / 2).toNat
theorem top_five (t : Fin 12 → ℕ) (h : ∀ i, t i ≤ 1) : let n := (∑ i, t i * 2 ^ (11 - i.val)) / 128
    n = 16 * t 0 + 8 * t 1 + 4 * t 2 + 2 * t 3 + t 4 ∧ n < 32 := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
  have := h 6; have := h 7; have := h 8; have := h 9; have := h 10; have := h 11
  simp [Fin.sum_univ_succ]
  omega
def half (a : ℕ) (i : Fin 5) (b : ℤ) : ℤ := (if a / 2 ^ (4 - i.val) % 2 = 0 then 385 else 384) * b + 385
theorem five_halves : ∀ a < 32, ∀ b0 ∈ [1, -1], ∀ b1 ∈ [1, -1], ∀ b2 ∈ [1, -1], ∀ b3 ∈ [1, -1], ∀ b4 ∈ [1, -1],
    ((half a 0 b0 * half a 1 b1 * (half a 2 b2 * half a 3 b3) * half a 4 b4 : ℤ) : ZP) =
      ((if a = 16 * digit b0 + 8 * digit b1 + 4 * digit b2 + 2 * digit b3 + digit b4 then 1 else 0 : ℤ) : ZP) := by
  decide +kernel
def Inside (s : Slot) : Prop := s.2.2.val < 32 ∧ ∃ k, OnRow k s
open Classical in
def factorAt (y : Slot → ℤ) (i : Fin 5) (s : Slot) : ℤ :=
  if Inside s then half s.2.2 i (y (s.1, s.2.1, hop s.2.2 i)) else 0
theorem product {σ : Spot → ℤ} (hσ : Signed σ) (s : Slot) : let c := factorAt (run (∑ g, group (bit σ) g))
    (((c 0 * c 1 * (c 2 * c 3) * c 4) s : ℤ) : ZP) = hotAt σ s := by
  have sign (s) : bit σ s ∈ [1, -1] := by
    rcases hσ s with a | a <;> rcases hσ (partner 0 s) with b | b <;> simp [bit, a, b]
  have small (s) : digit (bit σ s) ≤ 1 := (by decide : ∀ b ∈ [1, -1], digit b ≤ 1) _ (sign s)
  have top (k) := top_five (fun i => digit (bit σ (maskSpot k i false))) fun _ => small _
  have index (k) : indexOf σ k = ∑ i : Fin 12, digit (bit σ (maskSpot k i false)) * 2 ^ (11 - i.val) := by
    simp only [indexOf, (by decide +kernel : ∀ k i, maskSpot k i true = partner 0 (maskSpot k i false))]; rfl
  simp only [← index] at top
  by_cases h : Inside s
  · obtain ⟨ha, k, hk⟩ := id h
    simp only [Pi.mul_apply, factorAt, if_pos h, run_row _ hk ha]
    refine (five_halves _ ha _ (sign _) _ (sign _) _ (sign _) _ (sign _) _ (sign _)).trans (congrArg _ ?_)
    by_cases e : s.2.2.val = indexOf σ k / 128
    · exact (if_pos (e.trans (top k).1)).trans (Eq.symm (if_pos ⟨k, hk, e⟩))
    · refine (if_neg fun x => e (x.trans (top k).1.symm)).trans (Eq.symm (if_neg ?_))
      rintro ⟨k', hk', e'⟩
      exact e ((by decide +kernel : ∀ k k' : Fin 7, k'.val / 3 = k.val / 3 → (maskSpot k' 0 false).1 = (maskSpot k 0 false).1 →
        k' = k) k k' (hk'.1.symm.trans hk.1) (hk'.2.symm.trans hk.2) ▸ e')
  · simp only [Pi.mul_apply, factorAt, if_neg h, mul_zero]
    rw [hotAt, if_neg fun ⟨k, hk, e⟩ => h ⟨e ▸ (top k).2, k, hk⟩]

def bitFactor : U := 1 / gone 14 1 * (1 / gone 14 1) / gone 13 1
def lastFactor : U := let g := bitFactor / gone 12 1; g * g / gone 11 1 * (g * g / gone 11 1) / gone 10 1 * g / gone 9 2
theorem last_factor : HotFactor lastFactor := by
  let d : U := (gone 14 1 ^ 2 * gone 13 1 * gone 12 1) ^ 5 * gone 11 1 ^ 2 * gone 10 1 * gone 9 2
  let e : U := gone 14 2 * gone 14 2 * gone 12 2 * gone 9 2
  have hd : lastFactor * d = 1 := Additive.ofMul.injective (by
    simp only [lastFactor, bitFactor, d, ofMul_mul, ofMul_div, ofMul_pow, ofMul_one]; abel)
  have he : xFactor * e = unitOf 16 := by rw [xFactor, signFactor, div_div, div_mul_cancel]
  have k : (769 : ZMod P4) ∣ e - 259 * 7 ^ 3 * 16 * d := ⟨290577192, by
    simp only [d, e, Units.val_mul, Units.val_pow_eq_pow_val, gone_coe]; decide +kernel⟩
  refine (Units.dvd_mul_right (u := d * e)).1 (k.trans (dvd_of_eq ?_))
  have hd := congrArg Units.val hd
  have he := congrArg Units.val he
  rw [unitOf_coe (by norm_num), Nat.cast_ofNat, Units.val_mul] at he
  rw [Units.val_mul, Units.val_one] at hd
  rw [Units.val_mul d e]
  linear_combination -(e : ZMod P4) * hd + 259 * 7 ^ 3 * (d : ZMod P4) * he
end Graupel.Proof.Noise.Slots.OneHot
