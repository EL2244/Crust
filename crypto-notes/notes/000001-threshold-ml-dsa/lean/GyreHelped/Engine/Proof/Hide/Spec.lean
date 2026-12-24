import GyreHelped.Engine.Proof.Hide.Low
import GyreHelped.Engine.Proof.Hide.Walk
import GyreHelped.Engine.Proof.Check.FoldComplete
/-! # The check's folds, by number

The folds of the check for a count of pairs: for each, whether it is the last, its count of chunks `K`, its first base node `lo`,
its count of entries, the place of its masks on the check's tape and the place of its first cover. Their masks and coins lie in
order on the tape, after the first coin; the last fold's two random chunks stand just before its masks, and the degree test's
mask after its coin. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide

/-- One fold, by the check's numbers. -/
structure Spec where (last : Bool) (K lo len i off : ℕ)
instance : Inhabited Spec := ⟨⟨true, 1, 0, 0, 0, 0⟩⟩
/-- The folds from the tape's place `i` and the covers' place `off`, on `len` entries, with at most `fuel` folds. -/
def specs (cs : ℕ) : ℕ → ℕ → ℕ → ℕ → List Spec
  | 0, _, _, _ => []
  | fuel + 1, i, off, len => if 16 < len then
      ⟨false, 16, 1, len, i, off⟩ :: specs cs fuel (i + 16 * (foldShown 16 1).length + cs)
        (off + 16 * (foldShown 16 1).length) ((len + 15) / 16)
    else [⟨true, max len 1, 0, len, i + 32, off⟩]

/-- The count of shown nodes of a fold. -/
def Spec.sh (s : Spec) : ℕ := (foldShown s.K s.lo).length
theorem length_foldShown (K lo : ℕ) (hK : 1 ≤ K) (hlo : lo ≤ 1) : (foldShown K lo).length = 2 * K - 2 * lo := by
  rw [foldShown, shown_eq (by omega) (by omega)]
  simp; omega

/-- The folds that the check of `pairs` pairs makes, with `cs` sharings to a coin. -/
def allSpecs (cs pairs : ℕ) : List Spec := specs cs 8 cs 0 pairs

theorem specs_succ_open {cs fuel i off len : ℕ} (h : 16 < len) : specs cs (fuel + 1) i off len =
    ⟨false, 16, 1, len, i, off⟩ :: specs cs fuel (i + 16 * (foldShown 16 1).length + cs)
      (off + 16 * (foldShown 16 1).length) ((len + 15) / 16) := by
  rw [specs, if_pos h]
theorem specs_succ_last {cs fuel i off len : ℕ} (h : ¬ 16 < len) : specs cs (fuel + 1) i off len =
    [⟨true, max len 1, 0, len, i + 32, off⟩] := by
  rw [specs, if_neg h]

/-- Each fold's places: its masks start at or after `i` (32 after for the last), and each lies after the masks and coin of the
ones before. -/
theorem specs_mem {cs : ℕ} : ∀ (fuel i off len : ℕ) (s : Spec), s ∈ specs cs fuel i off len → i ≤ s.i ∧ off ≤ s.off ∧
    1 ≤ s.K ∧ s.K ≤ 16 ∧ s.lo ≤ 1 ∧ (s.last = false → s.K = 16 ∧ s.lo = 1) ∧ (s.last = true → s.lo = 0)
  | 0, i, off, len, s, h => by simp [specs] at h
  | fuel + 1, i, off, len, s, h => by
    by_cases hl : 16 < len
    · rw [specs_succ_open hl] at h
      rcases List.mem_cons.1 h with rfl | h
      · simp
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := specs_mem fuel _ _ _ s h
        exact ⟨by omega, by omega, h3, h4, h5, h6, h7⟩
    · rw [specs_succ_last hl] at h
      simp only [List.mem_singleton] at h; subst h
      dsimp only
      exact ⟨by omega, le_rfl, le_max_right _ _, max_le (by omega) (by norm_num), by norm_num, fun h => absurd h (by decide),
        fun _ => rfl⟩

/-! ## The folds in closed form -/

/-- The entries of fold `k` from `len`. -/
def lenIt (len : ℕ) : ℕ → ℕ
  | 0 => len
  | k + 1 => (lenIt len k + 15) / 16

theorem specs_length_pos (cs : ℕ) : ∀ fuel i off len, 1 ≤ fuel → 1 ≤ (specs cs fuel i off len).length
  | 0, _, _, _, h => by omega
  | fuel + 1, i, off, len, _ => by unfold specs; split_ifs <;> simp

/-- Fold `k` in closed form: open folds of 16 chunks while more than 16 entries are left, then the last fold, with the tape's
and the covers' places growing by a block per open fold. -/
theorem specs_getD (cs : ℕ) : ∀ fuel i off len k, k < (specs cs fuel i off len).length →
    (specs cs fuel i off len).getD k default =
      if 16 < lenIt len k then ⟨false, 16, 1, lenIt len k, i + k * (16 * 30 + cs), off + k * (16 * 30)⟩
      else ⟨true, max (lenIt len k) 1, 0, lenIt len k, i + k * (16 * 30 + cs) + 32, off + k * (16 * 30)⟩
  | 0, i, off, len, k, h => by simp [specs] at h
  | fuel + 1, i, off, len, k, h => by
    have h30 : (foldShown 16 1).length = 30 := length_foldShown 16 1 (by norm_num) le_rfl
    by_cases h16 : 16 < len
    · rw [specs_succ_open h16] at h ⊢
      cases k with
      | zero => simp [lenIt, h16]
      | succ k =>
        simp only [List.length_cons] at h
        rw [List.getD_cons_succ, specs_getD cs fuel _ _ _ k (by omega)]
        have e : lenIt ((len + 15) / 16) k = lenIt len (k + 1) := by
          clear h; induction k with
          | zero => rfl
          | succ k ih => simp only [lenIt] at ih ⊢; rw [ih]
        rw [e, h30]
        split_ifs <;> congr 1 <;> ring
    · rw [specs_succ_last h16] at h ⊢
      simp only [List.length_singleton, Nat.lt_one_iff] at h
      subst h
      simp [lenIt, h16]

/-- With at most `16^fuel` entries, the last of the folds is a last fold. -/
theorem specs_last (cs : ℕ) : ∀ fuel i off len, 1 ≤ fuel → len ≤ 16 ^ fuel →
    ¬ 16 < lenIt len ((specs cs fuel i off len).length - 1)
  | 0, _, _, _, h, _ => by omega
  | fuel + 1, i, off, len, _, hlen => by
    by_cases h16 : 16 < len
    · rw [specs_succ_open h16, List.length_cons, Nat.add_sub_cancel]
      have hX : len ≤ 16 * 16 ^ fuel := by rw [pow_succ] at hlen; linarith
      have hfuel : 1 ≤ fuel := by
        by_contra h0; push_neg at h0; interval_cases fuel; simp at hX; omega
      have ih := specs_last cs fuel (i + 16 * (foldShown 16 1).length + cs) (off + 16 * (foldShown 16 1).length)
        ((len + 15) / 16) hfuel ((Nat.div_le_iff_le_mul_add_pred (by norm_num)).2 (by omega))
      have hpos := specs_length_pos cs fuel (i + 16 * (foldShown 16 1).length + cs) (off + 16 * (foldShown 16 1).length)
        ((len + 15) / 16) hfuel
      have e : ∀ k, lenIt ((len + 15) / 16) k = lenIt len (k + 1) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih' => simp only [lenIt] at ih' ⊢; rw [ih']
      rw [e] at ih
      rwa [show (specs cs fuel (i + 16 * (foldShown 16 1).length + cs) (off + 16 * (foldShown 16 1).length)
        ((len + 15) / 16)).length - 1 + 1 = (specs cs fuel (i + 16 * (foldShown 16 1).length + cs)
        (off + 16 * (foldShown 16 1).length) ((len + 15) / 16)).length by omega] at ih
    · rw [specs_succ_last h16]; simpa [lenIt] using h16

/-- The folds before the last are open. -/
theorem specs_open (cs : ℕ) : ∀ fuel i off len k, k + 1 < (specs cs fuel i off len).length → 16 < lenIt len k
  | 0, _, _, _, _, h => by simp [specs] at h
  | fuel + 1, i, off, len, k, h => by
    by_cases h16 : 16 < len
    · rw [specs_succ_open h16, List.length_cons] at h
      cases k with
      | zero => exact h16
      | succ k =>
        have ih := specs_open cs fuel (i + 16 * (foldShown 16 1).length + cs) (off + 16 * (foldShown 16 1).length)
          ((len + 15) / 16) k (by omega)
        have e : ∀ k, lenIt ((len + 15) / 16) k = lenIt len (k + 1) := by
          intro k; induction k with
          | zero => rfl
          | succ k ih' => simp only [lenIt] at ih' ⊢; rw [ih']
        rwa [e] at ih
    · rw [specs_succ_last h16] at h; simp at h

theorem schedule_length (cs : ℕ) : ∀ fuel i off len, (scheduleTo fuel len).length = (specs cs fuel i off len).length
  | 0, _, _, _ => rfl
  | fuel + 1, i, off, len => by
    unfold scheduleTo specs
    split_ifs
    · simp only [List.length_cons]; congr 1; exact schedule_length cs fuel _ _ _
    · rfl

end Hide
end GyreHelped.Engine
