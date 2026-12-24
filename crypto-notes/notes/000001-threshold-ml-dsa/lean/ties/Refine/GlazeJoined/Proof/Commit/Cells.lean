import Refine.GlazeJoined.Proof.Commit.Loops
/-! # The sizes in numbers, and the columns of the commitment -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Reads many sample part Sized)

structure Sizes.Facts (S : Sizes) : Prop where
  (wide : S.wide = 4) (layer : S.layer = 17 + S.points) (points : 5 ≤ S.points ∧ S.points ≤ 6) (degree : S.degree = 48 + 2 * S.points)
  (down : S.down + S.points = 19) (mixes : S.mixes ≤ 6) (columns : S.columns = 1 + S.rows + 4 * S.mixes)
  (fit : S.columns ≤ S.layers * S.across ∧ S.layers * S.across ≤ 128) (rows : S.rows ≤ 76) (across : 0 < S.across ∧ S.across ≤ 37)
  (layers : S.layers ≤ 3) (lines : S.lines = S.layers * S.layer ∧ S.lines ≤ 69) (span : S.span = S.across + S.positions)
  (positions : 0 < S.positions ∧ S.positions ≤ 26) (tests : S.tests ≤ 19) (hash : 0 < S.hash ∧ S.hash ≤ 64) (nodes : S.mostNodes ≤ 400)
theorem Fine.facts {S : Sizes} (f : Fine S) : S.Facts := by
  rcases f with rfl | rfl | rfl | rfl <;> constructor <;> decide +kernel
theorem first_eq {S : Sizes} (f : S.Facts) (k : ℕ) : S.first k = 1 + S.rows + 4 * k := by rw [Sizes.first, f.wide]
theorem split_at {L : ℕ} (g r : ℕ) (h : r < L) : (g * L + r) / L = g ∧ (g * L + r) % L = r :=
  ⟨by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero], by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
theorem at_iff {L : ℕ} (p g r : ℕ) (h : r < L) : p = g * L + r ↔ p / L = g ∧ p % L = r :=
  ⟨fun e => e ▸ split_at g r h, fun e => by rw [← e.1, ← e.2, mul_comm, Nat.div_add_mod]⟩
theorem below {L n g r : ℕ} (hg : g < n) (h : r < L) : g * L + r < n * L := by nlinarith

/-- The value that hides cut c at place i. -/
def hid (cuts : List (List F)) (c i : ℕ) : F := (cuts.getD c []).getD i 0
/-- Entry r of column c among W columns of the polynomial a, whose last column lies D lower. -/
def cell (W D : ℕ) (a : List F) (cuts : List (List F)) (c r : ℕ) : F :=
  let low := if c + 1 < W then 0 else D
  (if low ≤ r ∧ (r < 17 ∨ c + 1 = W) then a.getD (17 * c + r - low) 0 else 0) +
    (if c + 1 < W ∧ 17 ≤ r then hid cuts c (r - 17) else 0) - if 1 ≤ c ∧ low ≤ r then hid cuts (c - 1) (r - low) else 0
theorem getD_push (y : List F) (x : F) (i : ℕ) : (y ++ [x]).getD i 0 = y.getD i 0 + if i = y.length then x else 0 := by
  rcases lt_trichotomy i y.length with h | rfl | h
  · rw [List.getD_append _ _ _ _ h, if_neg h.ne, add_zero]
  · simp [List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h.le, if_neg h.ne', add_zero]
theorem getD_last {α : Type} (x : List α) (y d : α) (c : ℕ) : (x ++ [y]).getD c d = if c = x.length then y else x.getD c d := by
  rcases lt_trichotomy c x.length with h | rfl | h
  · rw [List.getD_append _ _ _ _ h, if_neg h.ne]
  · simp [List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h.le, if_neg h.ne']
theorem cell_open (W D a xs) : cell W D a (xs ++ [[]]) = cell W D a xs := by
  have : hid (xs ++ [[]]) = hid xs := by
    funext c i
    rw [hid, getD_last, hid]
    split
    · rw [List.getD_eq_default xs _ (by omega)]
    · rfl
  funext c r; simp only [cell, this]
theorem cell_push (W D a) (xs : List (List F)) (ys : List F) (x : F) (h : xs.length + 1 < W) (c r : ℕ) :
    cell W D a (xs ++ [ys ++ [x]]) c r = cell W D a (xs ++ [ys]) c r + (if c = xs.length ∧ r = 17 + ys.length then x else 0) -
      if c = xs.length + 1 ∧ r = (if xs.length + 2 < W then 0 else D) + ys.length then x else 0 := by
  have e (c i : ℕ) : hid (xs ++ [ys ++ [x]]) c i = hid (xs ++ [ys]) c i + if c = xs.length ∧ i = ys.length then x else 0 := by
    simp only [hid, getD_last]
    split
    · rw [getD_push]; simp [*]
    · simp [*]
  simp only [cell, e]
  generalize hid (xs ++ [ys]) = u
  have a1 : (if c + 1 < W ∧ 17 ≤ r then u c (r - 17) + if c = xs.length ∧ r - 17 = ys.length then x else 0 else 0) =
      (if c + 1 < W ∧ 17 ≤ r then u c (r - 17) else 0) + if c = xs.length ∧ r = 17 + ys.length then x else 0 := by
    split
    · congr 1; exact if_congr (by omega) rfl rfl
    · rw [if_neg (by omega), add_zero]
  generalize hl : (if c + 1 < W then 0 else D) = low
  have a2 : (if 1 ≤ c ∧ low ≤ r then u (c - 1) (r - low) + if c - 1 = xs.length ∧ r - low = ys.length then x else 0 else 0) =
      (if 1 ≤ c ∧ low ≤ r then u (c - 1) (r - low) else 0) +
        if c = xs.length + 1 ∧ r = (if xs.length + 2 < W then 0 else D) + ys.length then x else 0 := by
    by_cases q : c = xs.length + 1
    · subst q
      rw [hl]
      split
      · congr 1; exact if_congr (by omega) rfl rfl
      · rw [if_neg (by omega), add_zero]
    · rw [if_neg (c := c = xs.length + 1 ∧ _) (fun z => q z.1), add_zero]
      split
      · rw [if_neg (by omega), add_zero]
      · rfl
  rw [a1, a2]; ring
theorem cell_one (a : List F) (r : ℕ) : cell 1 0 a [] 0 r = a.getD r 0 := by simp [cell]

variable (S : Sizes) (P : List (List F))
/-- Entry r of column g, for the polynomials P in a row. -/
def colOf (cuts : List (List (List F))) (g r : ℕ) : F :=
  if g ≤ S.rows then (P.getD g []).getD r 0 else if S.columns ≤ g then 0 else
    cell 4 S.down (P.getD (S.rows + 1 + (g - 1 - S.rows) / 4) []) (cuts.getD ((g - 1 - S.rows) / 4) []) ((g - 1 - S.rows) % 4) r
theorem column_eq (f : S.Facts) (x : Sealed) (h : x.rows.length = S.rows + 1) : x.column S = colOf S (x.rows ++ x.masks) x.cuts := by
  funext g r
  simp only [Sealed.column, colOf, f.wide]
  split
  · rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), h, Nat.add_sub_cancel_left]; rfl
/-- The columns with all cuts so far, and zeros from column n on. -/
def upTo (cuts : List (List (List F))) (n g r : ℕ) : F := if g < n then colOf S P cuts g r else 0
theorem colOf_push (cuts y g r) (h : g < 1 + S.rows + 4 * cuts.length) : colOf S P (cuts ++ [y]) g r = colOf S P cuts g r := by
  simp only [colOf]
  split
  · rfl
  · rw [getD_last, if_neg (c := _ = cuts.length) (by omega)]
theorem colOf_new (f : S.Facts) (cuts y c r) (hc : c < 4) (h : cuts.length < S.mixes) :
    colOf S P (cuts ++ [y]) (1 + S.rows + 4 * cuts.length + c) r = cell 4 S.down (P.getD (S.rows + 1 + cuts.length) []) y c r := by
  have := f.columns
  rw [colOf, if_neg (by omega), if_neg (by omega), show 1 + S.rows + 4 * cuts.length + c - 1 - S.rows = 4 * cuts.length + c by omega,
    show (4 * cuts.length + c) / 4 = cuts.length by omega, show (4 * cuts.length + c) % 4 = c by omega, getD_last, if_pos rfl]
theorem upTo_all (cuts g r) : upTo S P cuts S.columns g r = colOf S P cuts g r := by
  rw [upTo]
  split
  · rfl
  · rw [colOf, if_neg (by simp only [Sizes.columns] at *; omega), if_pos (by omega)]

/-! ## The draws, in four parts -/
def rowDraw (w : List F) (f : Flow) (r : ℕ) : Reads (List F) :=
  (fun x => coeffs S.layer (through S.layer (part w (17 * r) 17 ++ x))) <$> many S.points (sample f)
def maskDraw (f : Flow) : Reads (List F) :=
  (fun m => m.set 0 (m.getD 0 0 - (∑ h ∈ range 17, eval m (h + 1 : ℕ)) / 17)) <$> many (S.degree + 1) (sample f)
def polyDraw (w : List F) (f : Flow) : Reads (List (List F) × List (List F)) := fun i => do
  let (blind, i) ← many S.layer (sample f) i
  let (rows, i) ← each (rowDraw S w f) S.rows i
  let (masks, i) ← many S.mixes (maskDraw S f) i
  pure ((blind :: rows, masks), i)
def cutDraw (f : Flow) : Reads (List (List (List F))) := many S.mixes (many (S.wide - 1) (many S.points (sample f)))
/-- The draws after the polynomials. -/
def restDraw (f : Flow) (x : List (List F) × List (List F)) (i : ℕ) : Option (Sealed × ℕ) := do
  let (cuts, i) ← cutDraw S f i
  let (more, i) ← many S.lines (many S.positions (sample f)) i
  let (hide, i) ← many S.tests (many S.span (sample f)) i
  pure (⟨x.1, x.2, cuts, more, hide⟩, i)
theorem sealing_eq (w : List F) (f : Flow) (i : ℕ) : sealing S w f i = polyDraw S w f i >>= fun x => restDraw S f x.1 x.2 := by
  simp only [sealing, polyDraw, restDraw, each_mapM, bind_assoc, pure_bind]
  rfl
theorem polyDraw_sized {w f i x} (h : polyDraw S w f i = some x) : Sized x.1.1 (S.rows + 1) S.layer ∧ Sized x.1.2 S.mixes (S.degree + 1) := by
  simp only [polyDraw, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, e1, b, e2, c, e3, rfl⟩ := h
  obtain ⟨l, q⟩ := each_all (Q := fun _ y => y.length = S.layer) (fun k j r e => by
    rw [rowDraw, Glaze.Argument.reads_map] at e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [coeffs]) e2
  refine ⟨⟨by simp [l], fun y m => ?_⟩, many_length e3, Glaze.Argument.draws_all (Q := fun y => y.length = S.degree + 1) (fun j r e => ?_) e3⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact many_length e1
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m; exact q k hk
  · rw [maskDraw, Glaze.Argument.reads_map] at e
    obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
    simpa using many_length e'
theorem restDraw_sized {f x i y} (h : restDraw S f x i = some y) (hx : Sized x.1 (S.rows + 1) S.layer ∧ Sized x.2 S.mixes (S.degree + 1)) :
    y.1.Sized S ∧ y.1.rows = x.1 ∧ y.1.masks = x.2 := by
  simp only [restDraw, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, e1, b, e2, c, e3, rfl⟩ := h
  exact ⟨⟨hx.1, hx.2, ⟨many_length e1, Glaze.Argument.draws_all (Q := fun y => Sized y (S.wide - 1) S.points) (fun _ _ e => many_sized e) e1⟩,
    many_sized e2, many_sized e3⟩, rfl, rfl⟩

end Refine.GlazeJoined
