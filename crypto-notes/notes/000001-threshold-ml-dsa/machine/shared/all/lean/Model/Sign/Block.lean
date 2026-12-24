import Model.Sign.VecSum
import Model.Sign.Hadamard
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind

def wt : List Int := [3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430]
def wt' : List Int := [102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440]

def IsSign (s : Int) : Prop := s = 1 ∨ s = -1
def IsBit (b : Int) : Prop := b = 0 ∨ b = 1

/-- ⟨w, sg⟩ over the 14 places. -/
def ip14 (w : List Int) (sg : Nat → Int) : Int := sumTo 14 (fun r => w.getD r 0 * sg r)

/-- specs/moulin-signing.md, section 4.1, step 1: let nb_j be the sum of 7 bits. -/
def nbOf (b : Nat → Int) : Int := sumTo 7 b

/-- specs/moulin-signing.md, section 4.1, step 2: [en_j] = ½⟨wt, sg_j⟩ + ½⟨wt', sg_j⟩ ⋅ nb_j, over the integers. -/
def en (sg : Nat → Int) (nb : Int) : Int := ip14 wt sg / 2 + ip14 wt' sg / 2 * nb

theorem nb_range {b : Nat → Int} (hb : ∀ i, i < 7 → IsBit (b i)) : 0 ≤ nbOf b ∧ nbOf b ≤ 7 := by
  have h : ∀ i, i < 7 → 0 ≤ b i ∧ b i ≤ 1 := fun i hi => by rcases hb i hi with e | e <;> omega
  have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega); have := h 3 (by omega)
  have := h 4 (by omega); have := h 5 (by omega); have := h 6 (by omega)
  simp only [nbOf, sumTo]; omega

theorem ip14_wt (sg : Nat → Int) : ip14 wt sg =
    3619 * sg 0 - 315 * sg 1 + 3996 * sg 2 - 16632 * sg 3 + 12137 * sg 4 - 2316 * sg 5 - 488 * sg 6 +
    2319 * sg 7 - 309 * sg 8 + 406 * sg 9 - 1354 * sg 10 - 8323 * sg 11 - 446 * sg 12 - 3430 * sg 13 := by
  simp only [ip14, sumTo, wt, List.getD_cons_zero, List.getD_cons_succ]; omega

theorem ip14_wt' (sg : Nat → Int) : ip14 wt' sg =
    102 * sg 0 + 745 * sg 1 + 99 * sg 2 + 3126 * sg 3 - 2489 * sg 4 + 877 * sg 5 + 569 * sg 6 +
    242 * sg 7 + 746 * sg 8 + 718 * sg 9 + 851 * sg 10 + 1997 * sg 11 + 727 * sg 12 + 1440 * sg 13 := by
  simp only [ip14, sumTo, wt', List.getD_cons_zero, List.getD_cons_succ]; omega

theorem signs_as_bits {sg : Nat → Int} (hs : ∀ r, r < 14 → IsSign (sg r)) :
    ∃ t : Nat → Int, ∀ r, r < 14 → sg r = 2 * t r - 1 ∧ 0 ≤ t r ∧ t r ≤ 1 :=
  ⟨fun r => (sg r + 1) / 2, fun r hr => by rcases hs r hr with e | e <;> simp only [e] <;> omega⟩

theorem ip14_even {sg : Nat → Int} (hs : ∀ r, r < 14 → IsSign (sg r)) :
    2 * (ip14 wt sg / 2) = ip14 wt sg ∧ 2 * (ip14 wt' sg / 2) = ip14 wt' sg := by
  obtain ⟨t, ht⟩ := signs_as_bits hs
  rw [ip14_wt, ip14_wt', (ht 0 (by omega)).1, (ht 1 (by omega)).1, (ht 2 (by omega)).1, (ht 3 (by omega)).1,
    (ht 4 (by omega)).1, (ht 5 (by omega)).1, (ht 6 (by omega)).1, (ht 7 (by omega)).1, (ht 8 (by omega)).1,
    (ht 9 (by omega)).1, (ht 10 (by omega)).1, (ht 11 (by omega)).1, (ht 12 (by omega)).1,
    (ht 13 (by omega)).1]
  omega

attribute [local instance] Semiring.natCast Ring.intCast in
theorem en_eq_field {sg : Nat → Int} (hs : ∀ r, r < 14 → IsSign (sg r)) (nb : Int) :
    (1 / 2 : FP) * ((ip14 wt sg : Int) : FP) + (1 / 2 : FP) * ((ip14 wt' sg : Int) : FP) * ((nb : Int) : FP) =
    ((en sg nb : Int) : FP) := by
  obtain ⟨h1, h2⟩ := ip14_even hs
  unfold en
  generalize ip14 wt sg / 2 = u at *
  generalize ip14 wt' sg / 2 = v at *
  rw [← h1, ← h2, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_mul,
    show ((2 : Int) : FP) = 2 from Ring.intCast_ofNat 2]
  have := two_ne_zero_P
  grind

theorem en_bound {sg : Nat → Int} (hs : ∀ r, r < 14 → IsSign (sg r)) {nb : Int} (h0 : 0 ≤ nb) (h7 : nb ≤ 7) :
    -33843 ≤ en sg nb ∧ en sg nb ≤ 33843 := by
  obtain ⟨h1, h2⟩ := ip14_even hs
  have h : ∀ r, r < 14 → -1 ≤ sg r ∧ sg r ≤ 1 := fun r hr => by rcases hs r hr with e | e <;> omega
  have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega); have := h 3 (by omega)
  have := h 4 (by omega); have := h 5 (by omega); have := h 6 (by omega); have := h 7 (by omega)
  have := h 8 (by omega); have := h 9 (by omega); have := h 10 (by omega); have := h 11 (by omega)
  have := h 12 (by omega); have := h 13 (by omega)
  have hn : nb = 0 ∨ nb = 1 ∨ nb = 2 ∨ nb = 3 ∨ nb = 4 ∨ nb = 5 ∨ nb = 6 ∨ nb = 7 := by omega
  have key : -67686 ≤ ip14 wt sg + ip14 wt' sg * nb ∧ ip14 wt sg + ip14 wt' sg * nb ≤ 67686 := by
    clear h1 h2
    rw [ip14_wt, ip14_wt']
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> omega
  unfold en
  generalize ip14 wt sg / 2 = u at h1 ⊢
  generalize ip14 wt' sg / 2 = v at h2 ⊢
  rw [← h1, ← h2, Int.mul_assoc] at key
  omega

open Had (H44 H256 Hmix Hmix_hadamard)

/-- specs/moulin-signing.md, section 4.1, step 3: [x'] = (H_44 ⊗ H_256)[en]. -/
def xMixed (e : Nat → Int) (k : Nat) : Int := sumTo 11264 (fun l => Hmix k l * e l)

/-- specs/moulin-signing.md, section 4.1, step 4: Multiply each coordinate of x' by one more fresh sign. -/
def xBlock (outer e : Nat → Int) (k : Nat) : Int := outer k * xMixed e k

def wAt (nb : Int) (r : Nat) : Int := wt.getD r 0 + wt'.getD r 0 * nb

theorem two_en {sg : List Int} (hl : sg.length = 14) (hs : ∀ x ∈ sg, IsSign x) (nb : Int) :
    2 * en (sg.getD · 0) nb = ipL (wAt nb) sg := by
  have hs' : ∀ r, r < 14 → IsSign (sg.getD r 0) := fun r hr => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hs _ (List.getElem_mem _)
  obtain ⟨h1, h2⟩ := ip14_even hs'
  have e : ipL (wAt nb) sg = ip14 wt (sg.getD · 0) + ip14 wt' (sg.getD · 0) * nb := by
    rw [ipL_eq, hl, ip14, ip14, ← sumTo_mul_right, ← sumTo_add]
    exact sumTo_congr (fun i _ => by unfold wAt; grind)
  rw [e]; unfold en
  generalize ip14 wt (sg.getD · 0) / 2 = u at *
  generalize ip14 wt' (sg.getD · 0) / 2 = v at *
  rw [← h1, ← h2]; grind

theorem isum_eq_sumTo (f : Nat → Int) (n : Nat) : Had.isum f n = sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Had.isum, ih, sumTo_succ]

def srcNonce (b r j : Nat) : Nat := 11264 * (22 * b + r) + j
def srcCoin (K a i : Nat) : Nat := 61952 * K + 764 * a + i

end Sig
