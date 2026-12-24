import MoulinHelped.Adaptive.Proof.PackedSolveForm
import MoulinHelped.Adaptive.Proof.PackedSolvePlan
/-! # The move of the outputs of a packed batch -/
open Moulin MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Packed.Solve
open Classical Finset Shared.Games Moulin.Proof
open MoulinHelped.Adaptive.Packed.Redraw
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {total : OutputShares}

theorem nonceMove_live (h3 : Test t γ 3) {τ g : ℕ} (hτ : τ < t.attempts) (hg : g < 2816) :
    nonceMove t γ total (2816 * candidateOf t (γ 3) τ + g) = total (.nonce τ) g := by
  have len := lives_length (t := t) (r := γ 3) h3
  have e : candidateOf t (γ 3) τ = (lives t (γ 3))[τ]'(by omega) := by rw [live_eq, List.getD_eq_getElem]
  have d := div_mod_of (a := candidateOf t (γ 3) τ) hg
  simp only [nonceMove, d.1, d.2]
  rw [if_pos (e ▸ List.getElem_mem _), e, (lives_nodup t _).idxOf_getElem]
theorem nonceMove_audited {a g : ℕ} (ha : a ∈ (γ 3).audited) (hg : g < 2816) : nonceMove t γ total (2816 * a + g) = 0 := by
  simp only [nonceMove, (div_mod_of (a := a) hg).1]
  exact if_neg fun h => (mem_lives.1 h).2 ha
variable (hS : Sized t)
include hS
theorem tieOf_tieAt (x : ℕ) {s : ℕ} (hs : s < t.slots) : tieOf t (tieAt t x s) = (x, s) := by
  have a := div_mod_of (a := t.slots * (x / width t) + s) (Nat.mod_lt x (width_pos hS))
  have b := div_mod_of (a := x / width t) hs
  simp only [tieOf, tieAt, a.1, a.2, b.1, b.2, Nat.div_add_mod]
theorem outMove_cx {n : ℕ} (h : n < 2816 * t.candidates) : (outMove t γ total (cxAt t n)).1 = (nonceMove t γ total n).1 := by
  have lt := cx_lt hS h; have p := cx_parts hS n
  have d := div_mod_of (a := n / 256) (Nat.mod_lt (n % 256) (c_pos hS))
  simp only [outMove]
  rw [if_pos lt.2, cxAt, tieOf_tieAt hS _ p.1, if_pos lt.1, d.1, d.2, Nat.div_add_mod, if_pos (Nat.mod_lt _ (by omega)), Nat.div_add_mod]
theorem outMove_noise {j s : ℕ} (hj : j < 242 * attemptGroups t) (hs : s < t.slots) :
    tieAt t (11 * polysPerUnit t * t.candidates + j) s < rest t true ∧
    (outMove t γ total (tieAt t (11 * polysPerUnit t * t.candidates + j) s)).1 = (total (.noise (t.slots * (j / 242) + s)) (j % 121)).1 := by
  have lt := tieAt_lt hS (x := 11 * polysPerUnit t * t.candidates + j) (by have := tied_le hS; omega) hs
  refine ⟨lt, ?_⟩
  simp only [outMove]
  rw [if_pos lt, tieOf_tieAt hS _ hs, if_neg (by simp), Nat.add_sub_cancel_left]
omit hS in
/-- The sizes of the outputs mod P. -/
def sizeP (t : Task G) (γ : ℕ → Broadcast G) : Output → ℕ
  | .keyMask => 2816 | .macKeys => t.macCount.1 | .nonce τ => if (coinOf t γ τ).isSome then 2816 else 0 | .cross τ => if (coinOf t γ τ).isSome then 256 else 0
  | .noise τ => if (coinOf t γ τ).isSome then 121 else 0 | _ => 0
omit hS in
theorem cell_add (n : ℕ) (y : Fp) (v : Dealt) : (cell true n + y • (1 : Affine)) v = v true n + y := by
  show v true n + y * 1 = _
  rw [mul_one]
/-- Kept values that move by outMove move the outputs by total. -/
theorem outs_move (sh : Shaped t γ) (h3 : Test t γ 3) (hR : ∀ z k, sizeP t γ z ≤ k → (total z k).1 = 0) {U : Dealt}
    (hU : ∀ n < top t true, U true n = (outMove t γ total n).1)
    (hV : ∀ n < t.macCount.1, U true (mid t + n) = (outMove t γ total (mid t + n)).1) (hU' : ∀ n, (count t true).1 ≤ n → U true n = 0) (z : Output) (k : ℕ) :
    (outs t γ).shared z k U - (outs t γ).shared z k 0 = (total z k).1 := by
  have tp : top t true = rest t true + 2816 + 256 * t.attempts := rfl
  have off (h : sizeP t γ z ≤ k) (e : (outs t γ).shared z k = 0) : (outs t γ).shared z k U - (outs t γ).shared z k 0 = (total z k).1 := by
    rw [e, hR z k h]; exact sub_self _
  have few {τ : ℕ} (h : (coinOf t γ τ).isSome) : τ < t.attempts := by
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h
    exact (coin_form hS sh hf).1
  cases z with
  | keyMask =>
    by_cases lt : k < 2816
    · have e : (outs t γ).shared .keyMask k = cell true (rest t true + k) := if_pos lt
      rw [e]
      show U true (rest t true + k) - 0 = _
      rw [sub_zero, hU _ (by omega)]
      simp only [outMove]
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · exact off (not_lt.1 lt) (if_neg lt)
  | nonce τ =>
    by_cases c : (coinOf t γ τ).isSome
    swap
    · exact off (by simp [sizeP, c]) (if_neg c)
    by_cases lt : k < 2816
    swap
    · exact off (by simp only [sizeP, if_pos c]; omega) ((if_pos c).trans (if_neg lt))
    have e : (outs t γ).shared (.nonce τ) k = nonceCoeffs t (γ 3) τ k := if_pos c
    obtain ⟨p, hp, hv⟩ := nx_cx hS (γ 3) τ lt
    have l := (Redraw.live_lt h3 (few c)).1
    have n : 2816 * candidateOf t (γ 3) τ + k < 2816 * t.candidates := by omega
    rw [e, hv, hv, hU' p hp, hU _ (by have := (cx_lt hS n).2; omega), outMove_cx hS n, nonceMove_live h3 (few c) lt]
    simp
  | cross τ =>
    by_cases c : (coinOf t γ τ).isSome ∧ k < 256
    swap
    · exact off (by simp only [sizeP]; split_ifs with h; exacts [not_lt.1 fun l => c ⟨h, l⟩, Nat.zero_le _]) (if_neg c)
    have e : (outs t γ).shared (.cross τ) k = cell true (rest t true + (2816 + 256 * τ + k)) + ((γ 7).sum (256 * τ + k)).1 • 1 := if_pos c
    have := few c.1; have := c.2
    rw [e, cell_add, cell_add, hU _ (by omega)]
    simp only [outMove]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show rest t true + (2816 + 256 * τ + k) - (rest t true + 2816) = 256 * τ + k by omega,
      (div_mod_of c.2).1, (div_mod_of c.2).2]
    simp
  | noise τ =>
    rcases c : coinOf t γ τ with _ | f
    · exact off (by simp [sizeP, c]) (by simp only [outs, c]; rfl)
    obtain ⟨-, j, hj, lt, hn⟩ := coin_form hS sh c
    obtain ⟨y, hy⟩ := hn k
    have e : (outs t γ).shared (.noise τ) k = f k := by simp only [outs, c]; rfl
    split_ifs at hy with l
    swap
    · exact off (by simp [sizeP, c]; omega) (e.trans hy)
    have k0 : 0 < t.slots := by have := hS.sizes.2.1; omega
    have m := outMove_noise (γ := γ) (total := total) hS (j := 121 * j + k) (by omega) (Nat.mod_lt τ k0)
    rw [e, hy, cell_add, cell_add, hU _ (by omega), m.2, show (121 * j + k) / 242 = τ / t.slots by omega, Nat.div_add_mod,
      show (121 * j + k) % 121 = k by omega]
    simp
  | macKeys =>
    by_cases lt : k < t.macCount.1
    · have e : (outs t γ).shared .macKeys k = cell true (mid t + k) := if_pos lt
      have := top_true (t := t)
      rw [e]
      show U true (mid t + k) - 0 = _
      rw [sub_zero, hV _ lt]
      simp only [outMove]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    · exact off (not_lt.1 lt) (if_neg lt)
  | _ => exact off (Nat.zero_le _) rfl
end MoulinHelped.Adaptive.Packed.Solve
