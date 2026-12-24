-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagDrawLoc`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagDrawMean
import MoulinHelped.Adaptive.Static.Proof.Fast.TagDrawMember
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C : Crowd G} {i : Party G}
  {d : Transcript G} {n n' : Noise G} {k : ℕ} {v u : Vals}

def blindOf (y N : ℕ → Elt) (r : Elt) (R : Vals) : Elt :=
  N 6 - wide (fitSum (5960, 2704) r (cat (5912, 2608) R (row (update (fun k => y k - N k) 6 0))))
def gapOf (N : ℕ → Elt) (tk v₀ r l₀ l₁ A B : Elt) (R : Vals) : Elt := N 4 + l₀ * (r * v₀) + l₁ * tk + A * B - combineBy r (tagAt R)
def locOf (T : Loc → ℕ → Elt) (mk : Prop) [Decidable mk] (d₃ d₄ d₅ : Bool) (N : ℕ → Elt) (u : Loc) (tk v₀ r l₀ l₁ y : Elt) (R : Vals) : Loc :=
  let A := if d₃ then tk + N 0 else u 0; let B := if d₃ then r * v₀ + N 1 else u 1
  let B' := if d₄ then gapOf N tk v₀ r l₀ l₁ A B R else u 3
  let g := if d₅ then split (y + B') (u 2) (N 5) else u 2
  ![A, B, g, B', if mk then 0 else if d₃ then blindOf (T ![A, B, g, B', 0, 0, 0, 0]) N r R else u 4, 0, tk, v₀]
theorem loc_of (s : State G) (C : Crowd G) (n : Noise G) : loc s C Γ n = let d := coinDigest s C
    locOf (testRow C Γ) (C.t.receivers = ∅) (drew s C.no 3).isSome (drew s C.no 4).isSome (drew s C.no 5).isSome (element (notes s C.no))
      (nth n C.no) (nth n C.keyNo 6) (nth n C.keyNo 7) C.r (element (C.l d) 0) (element (C.l d) 1) (C.y d)
      (recGap (nth n C.keyNo 6) (nth n C.keyNo 7) (first s C d)) := rfl
theorem blindOf_add (y N : ℕ → Elt) (r : Elt) (R : Vals) (hv : cut (64, 128) v = v) (h : fitSum (5960, 2704) r (cat (5912, 2608) 0 v) = 0) :
    blindOf y (fun k => N k + element v k) r R = blindOf y N r R := by
  have e : row (update (fun k => y k - N k) 6 0) + row (Pi.single 6 (element v 6)) = row (update (fun k => y k - (N k + element v k)) 6 0) + v := by
    conv_rhs => rw [← hv, ← row_element, row_element, hv, ← hv, ← row_element, ← row_add, row_element, hv]
    rw [← row_add]
    refine row_congr fun k _ => ?_
    by_cases c : k = 6
    · simp [c]
    · rw [update_of_ne c, update_of_ne c, Pi.single_eq_of_ne c]; ring
  have f (x x' : Vals) : wide (fitSum (5960, 2704) r (cat (5912, 2608) R (x + x'))) =
      wide (fitSum (5960, 2704) r (cat (5912, 2608) R x)) + wide (fitSum (5960, 2704) r (cat (5912, 2608) 0 x')) := by
    rw [← wide_add, ← fitSumL_apply, ← fitSumL_apply, ← fitSumL_apply, ← map_add, ← cat_add, add_zero]
  have := congrArg (fun x => wide (fitSum (5960, 2704) r (cat (5912, 2608) R x))) e
  simp only [f, h, wide_zero, add_zero, fit_tail r (cut_single le_rfl _), wide_narrow, element_row _ (show 6 < 8 by decide),
    Pi.single_eq_same] at this
  rw [blindOf, blindOf, ← this]; ring

theorem nth_row {no : ℕ} (lt : no < G.maxRuns) (n : Noise G) : nth n no = n ⟨no, lt⟩ := by rw [nth_eq, dif_pos lt]
theorem nth_set {no : ℕ} (lt : no < G.maxRuns) (x : Loc) : nth (update n ⟨no, lt⟩ x) no = x := by rw [nth_row lt, update_self]
theorem near_set {no : ℕ} (lt : no < G.maxRuns) {x : Loc} (h : ∀ c : Fin 8, 5 ≤ c.val → x c = n ⟨no, lt⟩ c) : Near no n (update n ⟨no, lt⟩ x) := by
  refine ⟨fun m hm => ?_, fun c hc => by rw [nth_set, h c hc, nth_row lt]⟩
  rw [nth_eq, nth_eq]; split_ifs
  exacts [update_of_ne (fun e => hm (congrArg Fin.val e)) .., rfl]

variable (hG : G.Ok) (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) (ht : Tests C) (re : s.Reached C i d) (st : C.at d = C.lag k)
  (hk : k ∈ Icc 3 5) (un : drew s C.no k = none)
include hG good hC ht re st hk un in
theorem loc_drawn (hc : element v C.coinAt = 0) (n : Noise G) : let s' := drawnState w s C d k v
    loc s' (turned v C) Γ n = locOf (testRow C Γ) (C.t.receivers = ∅) (drew s' C.no 3).isSome (drew s' C.no 4).isSome (drew s' C.no 5).isSome
      (fun m => element (notes s C.no) m + element v m) (nth n C.no) (nth n C.keyNo 6) (nth n C.keyNo 7) C.r
      (element ((turned v C).l d) 0) (element ((turned v C).l d) 1) ((turned v C).y d)
      (recGap (nth n C.keyNo 6) (nth n C.keyNo 7) (first s C d)) := by
  have rep := rep_coin hG good.well.tidy hC ht re (st ▸ lag_lt (by decide) (mem_Icc.1 hk).1)
  have rep' : (turned v C).rep (coinDigest s C) 1 = (turned v C).rep d 1 := rep
  intro s'
  rw [loc_of]
  show locOf (testRow C Γ) (C.t.receivers = ∅) _ _ _ (element (notes s' C.no)) _ _ _ _ (element ((turned v C).l (coinDigest s C)) 0)
    (element ((turned v C).l (coinDigest s C)) 1) ((turned v C).y (coinDigest s C)) (recGap _ _ (first s' (turned v C) (coinDigest s C))) = _
  rw [l_congr rep', y_congr rep', first_drawn hG (good.ok hC) ht (by have := mem_Icc.1 hk; omega) rep, first_congr rep,
    turned_r hG (good.ok hC) ht hc, notes_drawn hk un, Pi.add_apply, Pi.single_eq_same, funext (element_add _ _)]
  rfl
include hG good hC ht re st hk in
theorem loc_here (near : Near C.no n n') : loc s C Γ n' = locOf (testRow C Γ) (C.t.receivers = ∅) (drew s C.no 3).isSome (drew s C.no 4).isSome
    (drew s C.no 5).isSome (element (notes s C.no)) (nth n' C.no) (nth n C.keyNo 6) (nth n C.keyNo 7) C.r (element (C.l d) 0)
    (element (C.l d) 1) (C.y d) (recGap (nth n C.keyNo 6) (nth n C.keyNo 7) (first s C d)) := by
  have rep := rep_coin hG good.well.tidy hC ht re (st ▸ lag_lt (by decide) (mem_Icc.1 hk).1)
  rw [loc_of]
  dsimp only
  rw [l_congr rep, y_congr rep, first_congr rep, near.high _ (c := 6) (by decide), near.high _ (c := 7) (by decide)]
theorem coin_noted (ht : Tests C) (hk : k = 3 ∨ k = 4 ∨ k = 5) (r : Elt) (e u : Vals) :
    element (noted (C.t.receivers ≠ ∅) k r e u) C.coinAt = 0 := by
  refine noted_off _ hk r e u six_le.2 (fun h => ?_) (by have := (six_le (C := C)).1; split_ifs <;> omega)
  rcases ht.cases with ⟨ρ, m⟩ | ⟨S, y, ρ, m⟩
  · exact not_not.2 (new_make m)
  · rw [Crowd.coinAt, m] at h; cases h
theorem noted_at (hand : Prop) (hk : k = 3 ∨ k = 4) (r : Elt) (e u : Vals) {m : ℕ} (h : if k = 3 then m < 2 ∨ m = 6 ∧ hand else m = 4) :
    element (noted hand k r e u) m = element u m := by
  have : element (picked hand k e u) m = element u m := by
    rw [element_picked _ _ _ _ (by split_ifs at h <;> omega)]
    rcases hk with rfl | rfl <;> simp_all
  rcases hk with rfl | rfl
  · rw [noted, if_neg fun c => c.2 rfl, this]
  · rw [(element_noted r hand (by decide) e u (by simp at h; omega)).1, this]
theorem noted_five (hand : Prop) (r : Elt) (e u : Vals) : element (noted hand 5 r e u) 5 =
    (if Dirty4 e then (element u 5).1 else 0, if Dirty8 e then (element u 5).2 else 0) := by
  rw [(element_noted r hand (by decide) e u (by decide)).1, element_picked _ _ _ _ (by decide)]; simp
theorem fit_noted (h : C.t.receivers ≠ ∅) (hk : k = 4 ∨ k = 5) (r : Elt) (e u : Vals) :
    fitSum (5960, 2704) r (cat (5912, 2608) 0 (noted (C.t.receivers ≠ ∅) k r e u)) = 0 := by
  rw [eq_true h]; exact more_noted r hk e u
def lessOf (T : Loc → ℕ → Elt) (z : Loc) (tk v₀ r : Elt) (R : Vals) (a b : Elt) : Elt :=
  -blindOf (T ![tk + a, r * v₀ + b, z 2, z 3, 0, 0, 0, 0]) (fun m => if m = 0 then a else if m = 1 then b else 0) r R
def three (z : Loc) (a b c : Elt) : Loc := ![a, b, z 2, z 3, c, z 5, z 6, z 7]
theorem locOf_three (T : Loc → ℕ → Elt) (mk : Prop) [Decidable mk] {N N' : ℕ → Elt} (z : Loc) (tk v₀ r l₀ l₁ y l₀' l₁' y' : Elt) (R : Vals) {a b c : Elt}
    (h0 : N' 0 = a) (h1 : N' 1 = b) (h6 : ¬ mk → N' 6 = c) (h : ∀ m < 8, 2 ≤ m → m ≠ 6 → N' m = 0) :
    locOf T mk true false false N' z tk v₀ r l₀' l₁' y' R =
      locOf T mk false false false N (three z (tk + a) (r * v₀ + b) (c - lessOf T z tk v₀ r R a b)) tk v₀ r l₀ l₁ y R := by
  simp only [locOf, if_true, Bool.false_eq_true, if_false, three, h0, h1, Matrix.cons_val]
  by_cases m : mk
  · simp only [if_pos m]
  · simp only [if_neg m, lessOf, blindOf, h6 m]
    rw [row_congr (y := update (fun k => T ![tk + a, r * v₀ + b, z 2, z 3, 0, 0, 0, 0] k - if k = 0 then a else if k = 1 then b else 0) 6 0)
      fun k hk => ?_]
    · simp
    · by_cases c : k = 6
      · rw [c, update_self, update_self]
      · rw [update_of_ne c, update_of_ne c]
        split_ifs with c0 c1
        exacts [by rw [c0, h0], by rw [c1, h1], by rw [h k hk (by omega) c]]
theorem locOf_four (T : Loc → ℕ → Elt) (mk : Prop) [Decidable mk] (N : ℕ → Elt) (z : Loc) (tk v₀ r l₀ l₁ y y' : Elt) (R : Vals) (hv : cut (64, 128) v = v)
    (h0 : element v 0 = 0) (h1 : element v 1 = 0) (hf : ¬ mk → fitSum (5960, 2704) r (cat (5912, 2608) 0 v) = 0) :
    locOf T mk true true false (fun m => N m + element v m) z tk v₀ r l₀ l₁ y' R = locOf T mk true false false N
      (update z 3 (gapOf N tk v₀ r l₀ l₁ (tk + N 0) (r * v₀ + N 1) R + element v 4)) tk v₀ r l₀ l₁ y R := by
  have e : gapOf (fun m => N m + element v m) tk v₀ r l₀ l₁ (tk + N 0) (r * v₀ + N 1) R =
      gapOf N tk v₀ r l₀ l₁ (tk + N 0) (r * v₀ + N 1) R + element v 4 := by simp only [gapOf]; ring
  simp only [locOf, if_true, Bool.false_eq_true, if_false, h0, h1, add_zero, e, update_self, update_of_ne (show (2 : Fin 8) ≠ 3 by decide)]
  by_cases m : mk
  · simp only [if_pos m]
  · simp only [if_neg m, blindOf_add _ _ _ _ hv (hf m)]
theorem locOf_five (T : Loc → ℕ → Elt) (mk : Prop) [Decidable mk] (N : ℕ → Elt) (z : Loc) (tk v₀ r l₀ l₁ y : Elt) (R : Vals) (hv : cut (64, 128) v = v)
    (h0 : element v 0 = 0) (h1 : element v 1 = 0) (h4 : element v 4 = 0) (h5 : N 5 = 0)
    (hf : ¬ mk → fitSum (5960, 2704) r (cat (5912, 2608) 0 v) = 0) :
    locOf T mk true true true (fun m => N m + element v m) z tk v₀ r l₀ l₁ y R = locOf T mk true true false N
      (update z 2 (split (y + gapOf N tk v₀ r l₀ l₁ (tk + N 0) (r * v₀ + N 1) R) (z 2) (element v 5))) tk v₀ r l₀ l₁ y R := by
  have e : gapOf (fun m => N m + element v m) tk v₀ r l₀ l₁ (tk + N 0) (r * v₀ + N 1) R =
      gapOf N tk v₀ r l₀ l₁ (tk + N 0) (r * v₀ + N 1) R := by simp only [gapOf, h4, add_zero]
  simp only [locOf, if_true, Bool.false_eq_true, if_false, h0, h1, h5, add_zero, zero_add, e, update_self]
  by_cases m : mk
  · simp only [if_pos m]
  · simp only [if_neg m, blindOf_add _ _ _ _ hv (hf m)]
end MoulinHelped.Adaptive.Tags
