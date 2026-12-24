import Ml87.Pingo.Proof.Base.Relation.Batch
import Ml87.Pingo.Proof.Base.Relation.SoundSpec
-- A copy of `Pingo.Relation.Proof.Integers`, cut to what is used here.
/-! # What the equations say over the integers -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores

theorem nonneg_of_squares {n : ℕ} {x : ℤ} {g : Fin n → ℤ} (h : 4 * x + 1 = ∑ j, g j ^ 2) : 0 ≤ x := by
  have : 0 ≤ ∑ j, g j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  omega

theorem between {x y : ℤ} (hy : 0 ≤ y) (h : 0 ≤ x * (y - x)) : 0 ≤ x ∧ x ≤ y := by
  constructor <;> by_contra! c <;> nlinarith

theorem bit_of_sq {x : ℤ} (h : x ^ 2 = x) : x = 0 ∨ x = 1 := by
  have : x * (x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  exacts [.inl h, .inr (by omega)]

theorem sum_e {R : Type} [CommRing R] (s : Shared R) : ∑ l, s.e l = 1 := by
  rw [Fin.sum_univ_succ]; simp [Shared.e]

theorem one_hot {n : ℕ} {e : Fin n → ℤ} (h : ∀ l, e l = 0 ∨ e l = 1) (hs : ∑ l, e l = 1) :
    ∃ l, ∀ l', e l' = if l' = l then 1 else 0 := by
  obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have h1 : e l = 1 := (h l).resolve_left hl
  refine ⟨l, fun l' => ?_⟩
  split_ifs with c
  · rw [c, h1]
  · rw [← add_sum_erase _ _ (mem_univ l), h1, add_eq_left,
      sum_eq_zero_iff_of_nonneg fun j _ => by rcases h j with a | a <;> omega] at hs
    exact hs l' (mem_erase.2 ⟨c, mem_univ _⟩)

theorem Names.lastRank {s : Shared ℤ} {l : Fin 16} (h : Names s l) : s.lastRank = start l - 1 := by
  simp [Shared.lastRank, h _]

theorem Names.lastRadius {s : Shared ℤ} {l : Fin 16} (h : Names s l) : s.lastRadius = ends l := by
  simp [Shared.lastRadius, h _]

theorem Names.unique {s : Shared ℤ} {l l' : Fin 16} (h : Names s l) (h' : Names s l') : l = l' := by
  have a := h l; have b := h' l
  by_contra c
  rw [if_pos rfl] at a; rw [if_neg c] at b; omega

theorem start_mem : ∀ l : Fin 16, 1 ≤ start l ∧ start l ≤ 2 ^ 32 := by decide +kernel

theorem ends_mem : ∀ l : Fin 16, 63636 ≤ ends l ∧ ends l ≤ 98377 := by decide +kernel

theorem sqrt_eq {N x : ℤ} (h1 : 0 ≤ N - x ^ 2) (h2 : 0 ≤ 2 * x - (N - x ^ 2)) : x = Int.sqrt N := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by omega)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ N by nlinarith)
  rw [Int.sqrt_natCast, Nat.cast_inj, Nat.eq_sqrt']
  constructor <;> zify <;> nlinarith

theorem integers_holds : Integers := fun r P s h => by
  obtain ⟨l, hl⟩ := one_hot (fun l => bit_of_sq (h (.r2 l))) (sum_e s)
  have hl : Names s l := hl
  have h3 := nonneg_of_squares (h .r3)
  have h4 := nonneg_of_squares (h .r4)
  have h5 := nonneg_of_squares (h .r5)
  have h6 := nonneg_of_squares (h .r6)
  have hs := start_mem l
  have he := ends_mem l
  rw [hl.lastRank] at h3
  rw [hl.lastRadius] at h4
  have r3 := between (by omega) h3
  have hr : s.rank P = Scores.rank (s.leaf .u) P.shift := by
    simp only [Shared.rank, Scores.rank, ranks, Int.cast_id] at r3 ⊢
    push_cast
    omega
  have key := h5
  rw [sum_key] at h5 h6
  have pad : s.later .pad = padOf r P.c s.kappa := sqrt_eq (by simpa [Shared.kc, sub_sub] using h5) (by
    simp only [Shared.kc] at h6; linarith)
  have bits (j) : s.beta j = s.sums j % 2 := by
    have := bit_of_sq (h (.r10 j))
    simp only [Shared.beta] at this ⊢
    omega
  refine ⟨l, ?_, hl, ⟨hr, by omega⟩, between (by omega) h4, by nlinarith [sq_nonneg (s.later .pad)],
    ⟨by rw [Shared.key, keyOf, pad]; rfl, by omega⟩, bits, ?_, ?_⟩
  · have := nonneg_of_squares (h .r1)
    omega
  · have z : (8192 : Score) = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ 13)
    simp only [Shared.score, bits]
    push_cast
    rw [z, ZMod.natCast_zmod_val, zero_mul, sub_zero]
  · have := h .r9
    simp only [left, right] at this
    nlinarith [sq_nonneg (s.later .y1), sq_nonneg (s.later .y2)]

end Pingo.Relation
