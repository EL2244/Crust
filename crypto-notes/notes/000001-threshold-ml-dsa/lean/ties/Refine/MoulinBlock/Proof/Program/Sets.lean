import Refine.MoulinBlock.Proof.Program.Stacks
/-! # The sets of rows of a block by number, and their places -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Pl
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout _root_.Block.Joined.Placing
variable {k : Kind}

def tryRows (a j : ℕ) : ℕ × ℕ × (ℕ → RowId) :=
  if j = 0 then (1, 3201, fun _ => .gate (tn a)) else if j = 1 then (1, 120, fun _ => .cell (tn a))
  else (256, 3, fun r => .digit (tn a) (.ofNat _ r))
/-- Set number s of the 954 sets. The first 715 have fixed places. -/
def setAt (s : ℕ) : ℕ × ℕ × (ℕ → RowId) :=
  if s = 715 then (1, 2946, fun _ => .tag) else if 715 < s then (429, 1, fun r => .cover (tn (s - 716)) (.ofNat _ r))
  else if s = 0 then (982, 9, fun r => .key (.ofNat _ r)) else tryRows ((s - 1) / 3) ((s - 1) % 3)
def cnt (s : ℕ) : ℕ := (setAt s).1 * span .block (setAt s).2.1
def gridAt (a : ℕ) : ℕ := 16384 * ((a + 3) / 12) + 1363 * ((a + 3) % 12)

theorem no_tn {a : ℕ} (h : a < 238) : (tn a).val = a := Nat.mod_eq_of_lt h
theorem tn_no (i : Tn) : tn i.val = i := Fin.ext (no_tn i.2)
theorem setsOf_eq : setsOf = (List.range 954).map setAt := by
  have e : ((List.range 238).flatMap fun a => [(1, 3201, fun _ => RowId.gate (tn a)), (1, 120, fun _ => .cell (tn a)),
      (256, 3, fun r => .digit (tn a) (.ofNat _ r))]) = (List.range (238 * 3)).map fun g => tryRows (g / 3) (g % 3) :=
    three_each tryRows _
  rw [setsOf, e, show 954 = 1 + 238 * 3 + 1 + 238 from rfl, List.range_add, List.range_succ (n := 1 + 238 * 3), List.range_add]
  simp only [List.map_append, List.map_map, List.range_one, List.map_cons, List.cons_append, List.nil_append,
    List.append_assoc]
  refine congrArg₂ _ rfl (congrArg₂ _ (List.map_congr_left fun g hg => ?_) (congrArg₂ _ rfl (List.map_congr_left fun g hg => ?_)))
  · have := List.mem_range.1 hg
    rw [Function.comp, setAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [Function.comp, setAt, if_neg (by omega), if_pos (by omega), show 1 + 238 * 3 + 1 + g - 716 = g by omega]
theorem at_try {a j : ℕ} (ha : a < 238) (hj : j < 3) : setAt (1 + j + 3 * a) = tryRows a j := by
  rw [setAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), show (1 + j + 3 * a - 1) / 3 = a by omega,
    show (1 + j + 3 * a - 1) % 3 = j by omega]
theorem at_cover (a : ℕ) : setAt (716 + a) = (429, 1, fun r => .cover (tn a) (.ofNat _ r)) := by
  rw [setAt, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
/-- The shapes that a set can have. -/
theorem set_cases {s : ℕ} (hs : s < 954) :
    s = 715 ∧ setAt s = (1, 2946, fun _ => .tag) ∨
    (∃ a < 238, s = 716 + a ∧ setAt s = (429, 1, fun r => .cover (tn a) (.ofNat _ r)) ∨
      s = 1 + 3 * a ∧ setAt s = (1, 3201, fun _ => .gate (tn a)) ∨ s = 2 + 3 * a ∧ setAt s = (1, 120, fun _ => .cell (tn a)) ∨
      s = 3 + 3 * a ∧ setAt s = (256, 3, fun r => .digit (tn a) (.ofNat _ r))) ∨
    s = 0 ∧ setAt s = (982, 9, fun r => .key (.ofNat _ r)) := by
  by_cases c1 : s = 715
  · exact .inl ⟨c1, by rw [setAt, if_pos c1]⟩
  by_cases c2 : 715 < s
  · exact .inr (.inl ⟨s - 716, by omega, .inl ⟨by omega, by rw [setAt, if_neg c1, if_pos c2]⟩⟩)
  by_cases c3 : s = 0
  · exact .inr (.inr ⟨c3, by rw [setAt, if_neg c1, if_neg c2, if_pos c3]⟩)
  have e : setAt s = tryRows ((s - 1) / 3) ((s - 1) % 3) := by rw [setAt, if_neg c1, if_neg c2, if_neg c3]
  refine .inr (.inl ⟨(s - 1) / 3, by omega, .inr ?_⟩)
  rw [e, tryRows]
  split_ifs with d1 d2
  exacts [.inl ⟨by omega, rfl⟩, .inr (.inl ⟨by omega, rfl⟩), .inr (.inr ⟨by omega, rfl⟩)]
theorem set_rows (hk : k = .block) {s : ℕ} (hs : s < 954) : let x := setAt s
    (∀ r < x.1, (x.2.2 r).Uses k ∧ (x.2.2 r).size = x.2.1) ∧ (∀ r < x.1, ∀ r' < x.1, x.2.2 r = x.2.2 r' → r = r') ∧
      0 < x.1 ∧ 0 < x.2.1 ∧ x.1 * x.2.1 < 2 ^ 20 := by
  intro x
  subst hk
  rcases set_cases hs with ⟨-, e⟩ | ⟨a, ha, ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩⟩ | ⟨h, e⟩ <;> rw [show x = _ from e] <;> dsimp only <;>
  refine ⟨fun r _ => ⟨?_, rfl⟩, fun r hr r' hr' q => ?_, by decide, by decide, by decide⟩ <;>
  first
    | omega | trivial
    | (simp only [RowId.cover.injEq, RowId.digit.injEq, RowId.key.injEq, Fin.ext_iff, Fin.val_ofNat, true_and] at q; omega)
    | exact nofun
/-- The number of the set that holds a row, and the row's number in it. -/
def setNo : RowId → ℕ × ℕ
  | .tag => (715, 0) | .key b => (0, b) | .gate i => (1 + 3 * i, 0) | .cell i => (2 + 3 * i, 0)
  | .digit i g => (3 + 3 * i, g) | .cover i g => (716 + i, g) | _ => (0, 0)
theorem setNo_at {s : ℕ} (hs : s < 954) (r : ℕ) : (setNo ((setAt s).2.2 r)).1 = s := by
  rcases set_cases hs with ⟨h, e⟩ | ⟨a, ha, ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩⟩ | ⟨h, e⟩ <;> rw [e] <;> simp only [setNo] <;>
  first | omega | (rw [no_tn ha]; omega)
theorem row_in_set (hk : k = .block) {r : RowId} (hr : r.Uses k) :
    (setNo r).1 < 954 ∧ (setNo r).2 < (setAt (setNo r).1).1 ∧ (setAt (setNo r).1).2.2 (setNo r).2 = r := by
  subst hk
  rcases r with _ | b | g | g | _ | ⟨x, y⟩ | i | i | ⟨i, g⟩ | ⟨i, g⟩ <;> simp only [RowId.Uses, Kind.Deals, reduceCtorEq, or_self] at hr
  · simp [setNo, setAt]
  · simp [setNo, setAt]
  all_goals have lt := i.2
  · have e := at_try lt (j := 0) (by decide)
    simp only [setNo, show setAt (1 + 3 * i.val) = _ from e, tryRows, tn_no]
    exact ⟨by omega, by simp⟩
  · have e := at_try lt (j := 1) (by decide)
    simp only [setNo, show setAt (2 + 3 * i.val) = _ from e, tryRows, tn_no]
    exact ⟨by omega, by simp⟩
  · have e := at_try lt (j := 2) (by decide)
    simp only [setNo, show setAt (3 + 3 * i.val) = _ from e, tryRows, tn_no]
    exact ⟨by omega, by simp⟩
  · simp only [setNo, at_cover, tn_no]
    exact ⟨by omega, by simp⟩

/-! ## Places -/
/-- The places of set number s. -/
def placeAt (s i : ℕ) : ℕ := if s = 0 then i else if s < 715 then
    gridAt ((s - 1) / 3) + (if (s - 1) % 3 = 0 then 0 else if (s - 1) % 3 = 1 then 1067 else 1107) + i
  else Kind.block.gap (if s = 715 then i else 982 + 429 * (s - 716) + i)
theorem place_try {a j : ℕ} (ha : a < 238) (hj : j < 3) (i : ℕ) :
    placeAt (1 + j + 3 * a) i = gridAt a + (if j = 0 then 0 else if j = 1 then 1067 else 1107) + i := by
  rw [placeAt, if_neg (by omega), if_pos (by omega), show (1 + j + 3 * a - 1) / 3 = a by omega, show (1 + j + 3 * a - 1) % 3 = j by omega]
theorem place_tag (i : ℕ) : placeAt 715 i = Kind.block.gap i := by
  unfold placeAt; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem cnt_try {a j : ℕ} (ha : a < 238) (hj : j < 3) : cnt (1 + j + 3 * a) = if j = 0 then 1067 else if j = 1 then 40 else 256 := by
  rw [cnt, at_try ha hj]; interval_cases j <;> simp [tryRows, span, Kind.c]
theorem cnt_cover (a : ℕ) : cnt (716 + a) = 429 := by rw [cnt, at_cover]; simp [span, Kind.c]
theorem rowAt_place {s : ℕ} (hs : s < 954) {i : ℕ} (hi : i < cnt s) :
    Kind.block.rowAt ((setAt s).2.2 (i / span .block (setAt s).2.1)) (i % span .block (setAt s).2.1) = placeAt s i := by
  unfold cnt at hi
  rcases set_cases hs with ⟨h, e⟩ | ⟨a, ha, ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩⟩ | ⟨h, e⟩ <;> rw [e] at hi ⊢ <;> dsimp only at hi ⊢ <;> subst h
  · rw [place_tag, Kind.rowAt, Nat.mod_eq_of_lt (one_mul (span .block 2946) ▸ hi)]
  · rw [placeAt, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Kind.rowAt, span, Kind.c, Fin.val_ofNat, no_tn ha] at hi ⊢
    exact congrArg _ (by omega)
  · rw [show placeAt (1 + 3 * a) i = _ from place_try ha (j := 0) (by decide) i]
    simp only [Kind.rowAt, Tn.start, no_tn ha, gridAt, span, Kind.c, if_true] at hi ⊢; omega
  · rw [show placeAt (2 + 3 * a) i = _ from place_try ha (j := 1) (by decide) i, if_neg (by decide)]
    simp only [Kind.rowAt, Tn.start, no_tn ha, gridAt, span, Kind.c, if_true] at hi ⊢; omega
  · rw [show placeAt (3 + 3 * a) i = _ from place_try ha (j := 2) (by decide) i, if_neg (by decide), if_neg (by decide)]
    simp only [Kind.rowAt, Tn.start, no_tn ha, gridAt, span, Kind.c, Fin.val_ofNat] at hi ⊢; omega
  · rw [placeAt, if_pos rfl]
    simp only [Kind.rowAt, span, Kind.c, Fin.val_ofNat, reduceCtorEq, if_false] at hi ⊢; omega
theorem grid_step {a b : ℕ} (h : a < b) : gridAt a + 1363 ≤ gridAt b := by
  have e (j : ℕ) : gridAt j = 1363 * (j + 3) + 28 * ((j + 3) / 12) := by unfold gridAt; omega
  have := Nat.div_le_div_right (c := 12) (show a + 3 ≤ b + 3 by omega)
  rw [e, e]; omega
theorem grid_low (a : ℕ) : 4089 ≤ gridAt a := by unfold gridAt; omega
theorem main_iff_grid (v : ℕ) : Main .block v ↔ v < 2946 ∨ ∃ a < 238, gridAt a ≤ v ∧ v < gridAt a + 1363 := by
  refine ⟨fun h => h.imp_right ?_, ?_⟩
  · rintro ⟨b1, b2, b3⟩
    have d := Nat.div_add_mod v 16384; have d' := Nat.div_add_mod (v % 16384) 1363
    have m := Nat.mod_lt (v % 16384) (show 0 < 1363 by norm_num)
    have σ : v % 16384 / 1363 < 12 := by omega
    generalize v / 16384 = s at *; generalize v % 16384 % 1363 = o at *; generalize v % 16384 / 1363 = z at *
    refine ⟨12 * s + z - 3, by omega, ?_⟩
    rw [gridAt, show 12 * s + z - 3 + 3 = 12 * s + z by omega, show (12 * s + z) / 12 = s by omega, show (12 * s + z) % 12 = z by omega]
    omega
  · rintro (h | ⟨a, ha, l1, l2⟩)
    · exact .inl h
    have m := (main_try (o := v - gridAt a) (tn a) (by omega)).1
    rwa [Tn.start, no_tn ha, ← gridAt, Nat.add_sub_cancel' l1] at m
theorem gap_mono (hk : k = .block) : StrictMono k.gap := by
  subst hk
  refine strictMono_nat_of_lt_succ fun w => ?_
  have a := gap_block w; have b := gap_block (w + 1)
  revert a b
  generalize Kind.block.gap w = g; generalize Kind.block.gap (w + 1) = g'
  omega
theorem gap_lt (hk : k = .block) (w : ℕ) : k.gap w < 16384 * k.stacks ↔ w < k.gaps + 16384 * k.covers := by
  have z := sizes hk
  subst hk
  have a := gap_block w
  revert a
  generalize Kind.block.gap w = g
  omega
theorem not_main_iff (v : ℕ) : ¬ Main k v ↔ ∃ w, k.gap w = v :=
  ⟨fun h => ⟨_, gap_ungap h⟩, by rintro ⟨w, rfl⟩; exact (gap_facts w).1⟩
/-- The places that rows take. -/
def Rowed (k : Kind) (v : ℕ) : Prop := Main k v ∨ ∃ w < k.rowed, k.gap w = v
theorem rowed_ends (hk : k = .block) : (∀ v, Rowed k v → v < 16384 * k.stacks) ∧ ∃ v, Rowed k v ∧ 16384 * (k.stacks - 1) ≤ v := by
  have z := sizes hk
  refine ⟨?_, ?_⟩
  · rintro v (h | ⟨w, hw, rfl⟩)
    · obtain ⟨r, u, hr, hu, rfl, -⟩ := main_row h
      have := (row_lane hr hu (j := 0) ⟨by omega, fun _ => by omega⟩).1
      omega
    · exact (gap_lt hk w).2 (by omega)
  · exact ⟨k.gap (k.rowed - 1), .inr ⟨_, by omega, rfl⟩, by subst hk; decide +kernel⟩
end Refine.MoulinBlock.Prog.Pl
