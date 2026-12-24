import Refine.Pingo.Statement.Rows
import Refine.Pingo.Proof.Base
/-! # Constants and tables -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar

theorem DIM_val : params.DIM.val = 257 := by simp [params.DIM]
theorem FOLD_val : params.FOLD.val = 19 := by simp [params.FOLD]
theorem LEAF_val : params.LEAF.val = 258 := by simp [params.LEAF]
theorem LATER_val : params.LATER.val = 53 := by simp [params.LATER]
theorem KAPPA_val : params.KAPPA.val = 128 := by simp [params.KAPPA]
theorem SHELLS_val : params.SHELLS.val = 16 := by simp [params.SHELLS]
theorem SCORE_BITS_val : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
theorem RANK_BITS_val : params.RANK_BITS.val = 32 := by simp [params.RANK_BITS]
theorem STEP_BITS_val : params.STEP_BITS.val = 43 := by simp [params.STEP_BITS]
theorem KAPPA_SIZE_val : params.KAPPA_SIZE.val = 14 := by simp [params.KAPPA_SIZE]
theorem LN2_val : params.LN2_WIDE.val = 58966440806378323534486035691038621100 := by simp [params.LN2_WIDE]
theorem at_vals : params.at.U.val = 257 ∧ params.at.WRAP.val = 258 ∧ params.at.SHELL.val = 259 ∧ params.at.RADIUS.val = 274 ∧
    params.at.PAD.val = 275 ∧ params.at.PRODUCT.val = 276 ∧ params.at.GAP.val = 277 ∧ params.at.HALVES.val = 278 ∧
    params.at.CARRY.val = 291 ∧ params.at.SQUARES.val = 292 := by
  simp [params.at.U, params.at.WRAP, params.at.SHELL, params.at.RADIUS, params.at.PAD, params.at.PRODUCT, params.at.GAP,
    params.at.HALVES, params.at.CARRY, params.at.SQUARES]
@[step] theorem ENTRIES_spec : params.ENTRIES ⦃ r => r.val = 311 ⦄ := by
  have := LEAF_val; have := LATER_val
  unfold params.ENTRIES; step*
@[step] theorem MOST_ATTEMPTS_spec : params.MOST_ATTEMPTS ⦃ r => r.val = 2 ^ 16 ⦄ := by
  have : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  unfold params.MOST_ATTEMPTS; step as ⟨r, e⟩
  rw [e]; simp only [Usize.size, Usize.numBits, Nat.shiftLeft_eq]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
theorem set_get {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (v : T) (j : ℕ) (hi : i.val < N.val) :
    (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := by
  split_ifs with h
  · subst h; simp_lists
  · simp_lists

/-- The sizes of the 311 entries, as one list. -/
def sizeList : List ℕ := List.replicate 257 9 ++ [31] ++ List.replicate 16 0 ++ [15, 19, 57, 63] ++ List.replicate 14 0 ++
  [9, 9, 9, 31, 16, 16, 16, 15, 15, 15, 11, 11, 11, 11, 11, 11, 63, 32, 33]
theorem sizeList_entry : ∀ e : Relation.Entry, sizeList[e.index]! = e.size := by decide +kernel
theorem sizeList_le : ∀ k ∈ sizeList, k ≤ 63 := by decide +kernel
theorem sizeList_sum : sizeList.sum = ∑ e : Relation.Entry, e.size := by decide +kernel

@[step] theorem sizes_spec : params.SIZES ⦃ s => nats s.val = sizeList ⦄ := by
  obtain ⟨a1, -, -, a2, a3, a4, a5, -, -, a6⟩ := at_vals
  have hd := DIM_val
  unfold params.SIZES params.sizes
  have l0 : params.sizes_loop0 (Array.repeat 311#usize 0#u8) 0#usize ⦃ r => ∀ j < 311, (r.val[j]!).val = if j < 257 then 9 else 0 ⦄ := by
    unfold params.sizes_loop0
    refine loop.spec_decr_nat (fun s => 257 - s.2.val) (fun s => s.2.val ≤ 257 ∧ ∀ j < 311, (s.1.val[j]!).val = if j < s.2.val then 9 else 0)
      _ _ _ ?_ ⟨by simp, fun j hj => by rw [Array.repeat_val, List.getElem!_replicate _ (by exact hj)]; rfl⟩
    rintro ⟨o, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold params.sizes_loop0.body
    split
    · step as ⟨a, ha⟩
      step as ⟨k, hk⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rw [ha, hk, set_get _ _ _ _ (by scalar_tac)]
      have := h2 j hj
      split_ifs at this ⊢ <;> first | rfl | exact this | omega
    · simp only [spec_ok]
      have : i.val = 257 := by scalar_tac
      simpa [this] using h2
  step with l0 as ⟨o1, h1⟩
  step as ⟨o2, h2⟩
  step as ⟨o3, h3⟩
  step as ⟨o4, h4⟩
  step as ⟨o5, h5⟩
  step as ⟨o6, h6⟩
  have e6 : ∀ j < 311, (o6.val[j]!).val = if j < 292 then sizeList[j]! else 0 := by
    intro j hj
    have t : ∀ j < 311, (if j < 292 then sizeList[j]! else 0) = if j = 277 then 63 else if j = 276 then 57 else if j = 275 then 19 else
      if j = 274 then 15 else if j = 257 then 31 else if j < 257 then 9 else 0 := by decide +kernel
    rw [t j hj, h6, h5, h4, h3, h2, ← h1 j hj]
    rw [set_get _ _ _ _ (by simp [a5]), set_get _ _ _ _ (by simp [a4]), set_get _ _ _ _ (by simp [a3]), set_get _ _ _ _ (by simp [a2]),
      set_get _ _ _ _ (by simp [a1]), a1, a2, a3, a4, a5]
    split_ifs <;> rfl
  unfold params.sizes_loop1
  refine loop.spec_decr_nat (fun s => 19 - s.2.val) (fun s => s.2.val ≤ 19 ∧ ∀ j < 311, (s.1.val[j]!).val = if j < 292 + s.2.val then sizeList[j]! else 0)
    _ _ _ ?_ ⟨by simp, by simpa using e6⟩
  rintro ⟨o, i⟩ ⟨g1, g2⟩
  dsimp only at g1 g2 ⊢
  unfold params.sizes_loop1.body
  split
  · step as ⟨x, hx⟩
    step as ⟨p, hp⟩
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    have hi : i.val < 19 := by scalar_tac
    have vx : x.val = sizeList[292 + i.val]! := by
      have t : ∀ n < 19, ([9#u8, 9#u8, 9#u8, 31#u8, 16#u8, 16#u8, 16#u8, 15#u8, 15#u8, 15#u8, 11#u8, 11#u8, 11#u8, 11#u8, 11#u8,
        11#u8, 63#u8, 32#u8, 33#u8][n]!).val = sizeList[292 + n]! := by decide +kernel
      rw [hx, ← t _ hi, getElem!_pos _ _ (by simpa using hi)]; rfl
    refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
    rw [ha, hk, set_get _ _ _ _ (by scalar_tac), hp, a6]
    have := g2 j hj
    split_ifs at this ⊢ <;> first | exact this | omega | (subst_vars; exact vx)
  · simp only [spec_ok]
    have : i.val = 19 := by scalar_tac
    refine List.ext_getElem (by rw [nats_length, o.property]; decide +kernel) fun j h1 h2 => ?_
    have hj : j < 311 := by simpa using h1
    have := g2 j hj
    rw [if_pos (by omega), getElem!_pos o.val _ (by simpa using hj), getElem!_pos sizeList _ h2] at this
    simpa [nats] using this

theorem size128i : I128.size = 2 ^ 128 := by simp [I128.size, I128.numBits]
/-- The centre of the entry at a place. -/
def centreAt (i : ℕ) : ℤ := if i = 257 then 2 ^ 31 else if i = 274 then 2 ^ 16 else if i = 275 then 2 ^ 19 else if i = 291 then 1 else 0
theorem centreAt_entry : ∀ e : Relation.Entry, centreAt e.index = e.centre := by decide +kernel
@[step] theorem centre_spec (i : Usize) : params.centre i ⦃ c => c.val = centreAt i.val ⦄ := by
  obtain ⟨a1, -, -, a2, a3, -, -, -, a4, -⟩ := at_vals
  have := RANK_BITS_val
  unfold params.centre centreAt
  simp only [UScalar.eq_equiv, a1, a2, a3, a4]
  split_ifs
  · step as ⟨k, hk⟩
    step as ⟨r, e⟩
    rw [e, show k.val = 31 by omega, size128i]; rfl
  · step as ⟨r, e⟩; rw [e, size128i]; rfl
  · step as ⟨r, e⟩; rw [e, size128i]; rfl
  · simp
  · simp

@[step] theorem tails_spec : params.TAILS ⦃ s => ∀ l < 16, (s.val[l]!).val = Scores.start l ⦄ := by
  unfold params.TAILS
  step*
  intro l hl
  interval_cases l <;> simp [*, Scores.start, U64.size, U64.numBits, Nat.shiftLeft_eq]
theorem ends_val : ∀ l < 16, (params.ENDS.val[l]!).val = Scores.ends l := by
  unfold params.ENDS; decide +kernel

theorem tabled : Tabled := by
  refine ⟨spec_mono sizes_spec fun s h e => ?_, fun e i hi => spec_mono (centre_spec i) fun c h => ?_, KAPPA_SIZE_val, tails_spec,
    ends_val, ?_, ?_, by rw [names.KAPPA_SIZES, Array.repeat_val, nats, List.map_replicate, KAPPA_SIZE_val]; rfl⟩
  · have l : ∀ e : Relation.Entry, e.index < 311 := by decide +kernel
    rw [← sizeList_entry, ← h, getElem!_pos _ _ (by simpa using l e), getElem!_pos _ _ (by simpa using l e)]; simp [nats]
  · rw [h, hi, centreAt_entry]
  · unfold coin.THRESHOLDS; decide +kernel
  · unfold coin.ALIASES; decide +kernel

end Refine.Pingo
