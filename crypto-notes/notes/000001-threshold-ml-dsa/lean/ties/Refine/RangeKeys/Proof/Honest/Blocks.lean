import Refine.Nilas.Witness.Signs
import Refine.RangeKeys.Proof.Base
/-! # Streams on which the sampler draws a given short vector -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust
open Refine.Nilas (first base thresholds used drawnVec word128)
open Refine.Nilas.Signs (word_first inside)

/-- A number of 16 bytes on which the table sampler gives v. -/
def code (v : ℤ) : ℕ := 2 * thresholds[v.natAbs]! + if v < 0 then 1 else 0
theorem base_code {v : ℤ} (h : v.natAbs ≤ 4) : base (code v % 256 ^ 16) = v := by
  have all : ∀ k ∈ List.range 9, base (code ((k : ℕ) - 4) % 256 ^ 16) = (k : ℕ) - 4 := by decide +kernel
  have := all (v + 4).toNat (List.mem_range.2 (by omega))
  rwa [show (((v + 4).toNat : ℕ) : ℤ) - 4 = v by omega] at this
/-- In each polynomial, the first of u layers gives the values f, and the other layers give 0. -/
def layered (u : ℕ) (f : ℕ → ℤ) (p : ℕ) : Fin 256 :=
  Fin.ofNat 256 (code (if p % (4096 * u) < 4096 then f (256 * (p / (4096 * u)) + p % (4096 * u) / 16) else 0) / 256 ^ (p % 16))
theorem drawn_layered {s : ℕ → Fin 256} {n a N : ℕ} {w : Fin 6 → ℤ} {f : ℕ → ℤ} (h0 : w 0 = 1) (hu : 0 < used w)
    (hf : ∀ i, (f i).natAbs ≤ 4) (hs : ∀ p < 4096 * used w * n, s (a + p) = layered (used w) f p) (hN : a + 4096 * used w * n ≤ N) :
    drawnVec n w (first s N) a = fun i => f i.val := funext fun i => by
  have hi := i.isLt
  have block : ∀ m < used w, base (word128 (first s N) (a + 4096 * used w * (i.val / 256) + 4096 * m + 16 * (i.val % 256))) =
      if m = 0 then f i.val else 0 := fun m hm => by
    have top := inside (a := 0) (N := 4096 * used w * n) (by omega) hi hm
    have e : (fun b : Fin 16 => s (a + 4096 * used w * (i.val / 256) + 4096 * m + 16 * (i.val % 256) + b)) =
        fun b : Fin 16 => Fin.ofNat 256 (code (if m = 0 then f i.val else 0) / 256 ^ (b : ℕ)) := funext fun b => by
      have hb := b.isLt
      have lt : 4096 * m + 16 * (i.val % 256) + b.val < 4096 * used w := by omega
      have md : (4096 * used w * (i.val / 256) + (4096 * m + 16 * (i.val % 256) + b.val)) % (4096 * used w) =
        4096 * m + 16 * (i.val % 256) + b.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
      have dv : (4096 * used w * (i.val / 256) + (4096 * m + 16 * (i.val % 256) + b.val)) / (4096 * used w) = i.val / 256 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, Nat.add_zero]
      have m16 : (4096 * used w * (i.val / 256) + (4096 * m + 16 * (i.val % 256) + b.val)) % 16 = b.val := by
        rw [Nat.mul_assoc]; omega
      rw [show a + 4096 * used w * (i.val / 256) + 4096 * m + 16 * (i.val % 256) + b.val =
        a + (4096 * used w * (i.val / 256) + (4096 * m + 16 * (i.val % 256) + b.val)) by omega, hs _ (by omega), layered, md, dv, m16]
      by_cases c : m = 0
      · rw [if_pos c, if_pos (by omega), show 256 * (i.val / 256) + (4096 * m + 16 * (i.val % 256) + b.val) / 16 = i.val by omega]
      · rw [if_neg c, if_neg (by omega)]
    rw [word_first s (inside hN hi hm), e, ← Nilas.le, nilas_le, number_le, base_code (by split; exacts [hf _, by decide])]
  simp only [drawnVec, Refine.Nilas.drawn]
  rw [Finset.sum_eq_single 0 (fun m hm c => by rw [block m (Finset.mem_range.1 hm), if_neg c, mul_zero])
    fun c => absurd (Finset.mem_range.2 hu) c, block 0 hu, if_pos rfl]
  exact (congrArg (· * _) h0).trans (one_mul _)
/-- A vector read at any place, with 0 past its end. -/
def spread {n : ℕ} (v : Fin n → ℤ) (i : ℕ) : ℤ := if h : i < n then v ⟨i, h⟩ else 0
/-- The stream that gives the pair x under weights with u₁ and u₂ layers. -/
def giving (u₁ u₂ : ℕ) (x : Pair) (p : ℕ) : Fin 256 :=
  if p < 4096 * u₁ * 5 then layered u₁ (spread x.1) p else layered u₂ (spread x.2) (p - 4096 * u₁ * 5)
theorem drawn_giving {w₁ w₂ : Fin 6 → ℤ} (h₁ : w₁ 0 = 1 ∧ 0 < used w₁) (h₂ : w₂ 0 = 1 ∧ 0 < used w₂) {x : Pair}
    (hx : size x.1 ≤ 4 ∧ size x.2 ≤ 4) : let s := first (giving (used w₁) (used w₂) x) (4096 * used w₁ * 5 + 4096 * used w₂ * 6)
    (drawnVec 5 w₁ s 0, drawnVec 6 w₂ s (4096 * used w₁ * 5)) = x := by
  have sm : ∀ {n : ℕ} {v : Fin n → ℤ}, size v ≤ 4 → ∀ i, (spread v i).natAbs ≤ 4 := fun h i => by
    unfold spread; split
    exacts [size_le_iff.1 h _, by decide]
  refine Prod.ext ((drawn_layered h₁.1 h₁.2 (sm hx.1) (fun p hp => ?_) (by omega)).trans (funext fun i => dif_pos i.isLt))
    ((drawn_layered h₂.1 h₂.2 (sm hx.2) (fun p _ => ?_) le_rfl).trans (funext fun i => dif_pos i.isLt))
  · rw [Nat.zero_add, giving, if_pos hp]
  · rw [giving, if_neg (by omega), Nat.add_sub_cancel_left]

end Refine.RangeKeys.Honest
