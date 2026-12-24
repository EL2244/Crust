import NistP.Small.Check.Walk
import NistP.Small.Rust.Taint
/-! # Laws of Seg, Word and Blk -/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint

theorem half (a b : ℕ) : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := rfl
theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl
theorem eighth (a : ℕ) : Nat.shiftRight a 3 = a / 8 := by show a >>> 3 = _; rw [Nat.shiftRight_eq_div_pow]
theorem low (a : ℕ) : Nat.land a 7 = a % 8 := Nat.and_two_pow_sub_one_eq_mod a 3
theorem bif_eq {α : Type} (c : Bool) (a b : α) : (bif c then a else b) = if c = true then a else b := by cases c <;> rfl

macro "plainly" : tactic => `(tactic| simp only [bif_eq, half, eighth, low, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one])
macro "plainly" "at" h:ident : tactic => `(tactic| simp only [bif_eq, half, eighth, low, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one] at $h:ident)

namespace Seg
variable {α : Type}
theorem get_split (p : ℕ) (l r : Seg α) (k : ℕ) : (split p l r).get k = if p ≤ k then r.get k else l.get k := by simp only [get]; plainly
@[simp] theorem get_leaf (a : α) (k : ℕ) : (leaf a).get k = a := rfl

theorem get_carve {t : Seg α} {a b s} {f : ℕ → α} (hs : ∀ x y k, a ≤ x → y ≤ b → x ≤ k → k < y → (s x y).get k = f k) :
    ∀ d lo hi k, lo ≤ k → k < hi → (carve t a b s d lo hi).get k = if a ≤ k ∧ k < b then f k else t.get k
  | 0, lo, hi, k, h1, h2 => by
    simp only [carve, get_split]
    split <;> [split; skip] <;> [rw [if_neg (by omega)]; skip; rw [if_neg (by omega)]]
    rw [if_pos (by omega), hs _ _ _ (by omega) (by omega) (by omega) (by omega)]
  | d + 1, lo, hi, k, h1, h2 => by
    simp only [carve]; plainly
    split
    · rw [if_pos (by omega), hs _ _ _ (by omega) (by omega) h1 h2]
    split
    · rw [if_neg (by omega)]
    rw [get_split]
    split
    · exact get_carve hs d _ _ k ‹_› h2
    · exact get_carve hs d _ _ k h1 (by omega)

theorem get_paste {a b s} {f : ℕ → α} (hs : ∀ x y k, a ≤ x → y ≤ b → x ≤ k → k < y → (s x y).get k = f k) :
    ∀ (t : Seg α) lo hi k, lo ≤ k → k < hi → (paste a b s t lo hi).get k = if a ≤ k ∧ k < b then f k else t.get k
  | leaf x, lo, hi, k, h1, h2 => get_carve hs _ _ _ _ h1 h2
  | split p l r, lo, hi, k, h1, h2 => by
    simp only [paste]; plainly
    split
    · rw [if_pos (by omega), hs _ _ _ (by omega) (by omega) h1 h2]
    split
    · rw [if_neg (by omega)]
    rw [get_split, get_split]
    split
    · exact get_paste hs r _ _ k ‹_› h2
    · exact get_paste hs l _ _ k h1 (by omega)

theorem get_path {t : Seg α} {j x} : ∀ d lo hi k, lo ≤ j → j < hi → lo ≤ k → k < hi → (path t j x d lo hi).get k = if k = j then x else t.get k
  | 0, lo, hi, k, _, _, h1, h2 => by
    simp only [path, get_split, get_leaf]
    split <;> [split; skip] <;> [rw [if_neg (by omega)]; rw [if_pos (by omega)]; rw [if_neg (by omega)]]
  | d + 1, lo, hi, k, g1, g2, h1, h2 => by
    simp only [path]; plainly
    split
    · rw [if_pos (by omega)]; rfl
    split <;> rw [get_split] <;> split
    · exact get_path d _ _ k ‹_› g2 ‹_› h2
    · rw [if_neg (by omega)]
    · rw [if_neg (by omega)]
    · exact get_path d _ _ k g1 (by omega) h1 (by omega)

theorem get_set {j} {x : α} : ∀ (t : Seg α) lo hi k, lo ≤ j → j < hi → lo ≤ k → k < hi → (set j x t lo hi).get k = if k = j then x else t.get k
  | leaf y, lo, hi, k, g1, g2, h1, h2 => by
    simp only [set]; plainly
    split
    · rw [if_pos (by omega)]; rfl
    · exact get_path _ _ _ _ g1 g2 h1 h2
  | split p l r, lo, hi, k, g1, g2, h1, h2 => by
    simp only [set]; plainly
    split <;> rw [get_split, get_split] <;> split
    · exact get_set r _ _ k ‹_› g2 ‹_› h2
    · rw [if_neg (by omega)]
    · rw [if_neg (by omega)]
    · exact get_set l _ _ k g1 (by omega) h1 (by omega)

theorem get_move {s d a b : ℕ} (hs : s ≤ a) : ∀ (t : Seg α) k, a ≤ k → k < b → (move s d a b t).get (k + d - s) = t.get k
  | leaf _, _, _, _ => rfl
  | split p l r, k, h1, h2 => by
    simp only [move]; plainly
    rw [get_split p]
    split
    · rw [if_neg (by omega)]; exact get_move hs l k h1 h2
    split
    · rw [if_pos (by omega)]; exact get_move hs r k h1 h2
    rw [get_split, get_move hs l k h1 h2, get_move hs r k h1 h2]
    exact if_congr (by omega) rfl rfl

theorem of_all {q : α → Bool} {a b : ℕ} : ∀ {t : Seg α}, all q a b t = true → ∀ k, a ≤ k → k < b → q (t.get k) = true
  | leaf _, h, _, _, _ => h
  | split p l r, h, k, h1, h2 => by
    simp only [all] at h; plainly at h
    rw [get_split]
    split at h
    · rw [if_neg (by omega)]; exact of_all h k h1 h2
    split at h
    · rw [if_pos (by omega)]; exact of_all h k h1 h2
    rw [Bool.and_eq_true] at h
    split
    · exact of_all h.2 k h1 h2
    · exact of_all h.1 k h1 h2

theorem get_map (f : α → α) : ∀ (t : Seg α) k, (map f t).get k = f (t.get k)
  | leaf _, _ => rfl
  | split p l r, k => by simp only [map, get_split, get_map f l, get_map f r]; split <;> rfl
end Seg

theorem cells_getD (w : Word) {i} (h : i < 8) : w.cells.getD i .sec = w.cell i := by
  unfold Word.cells
  split <;> obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals rfl
theorem length_cells (w : Word) : w.cells.length = 8 := by unfold Word.cells; split <;> rfl

theorem bytesOf_cell : ∀ {l n}, bytesOf l = some n → ∀ i < l.length, l.getD i .sec = .known (.byte (UInt8.ofNat (n >>> (8 * i))))
  | [], _, _, _, h => nomatch h
  | .known (.byte b) :: r, n, e, i, h => by
    simp only [bytesOf, Option.map_eq_some_iff, Nat.add_eq, Nat.mul_eq] at e
    obtain ⟨m, e, rfl⟩ := e
    have := b.toNat_lt
    cases i with
    | zero => simp only [List.getD_cons_zero, Nat.mul_zero, Nat.shiftRight_zero]; congr 2; apply UInt8.toNat_inj.1; simp
    | succ i =>
      rw [List.getD_cons_succ, bytesOf_cell e i (by simpa using h), Nat.mul_succ, Nat.add_comm (8 * i), Nat.shiftRight_add]
      congr 4; rw [Nat.shiftRight_eq_div_pow]; omega
  | .known (.part ..) :: _, _, e, _, _ | .known .unset :: _, _, e, _, _ | .pub :: _, _, e, _, _ | .sec :: _, _, e, _, _ => nomatch e

theorem cell_pack (l : List (A Cell)) {i} (h : i < 8) : (pack l).cell i = l.getD i .sec := by
  unfold pack; plainly
  split <;> [rename_i n; rfl]
  have m : l.getD i .sec ∈ l := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  split
  · have := List.all_eq_true.1 ‹_› _ m; revert this; cases l.getD i .sec <;> simp [isSec, Word.cell]
  split
  · have := List.all_eq_true.1 ‹_› _ m; revert this; cases l.getD i .sec <;> simp [isPub, Word.cell]
  split
  · exact (bytesOf_cell ‹_› i (by omega)).symm
  · rfl

namespace Blk
theorem cell_eq (B : Blk) (o : ℕ) : B.cell o = if o < B.size then (B.t.get (o / 8)).cell (o % 8) else .sec := by unfold cell; plainly
theorem words_eq (B : Blk) : B.words = (B.size + 7) / 8 := by unfold words; plainly
@[simp] theorem length_read (B : Blk) : ∀ o n, (B.read o n).length = n
  | _, 0 => rfl
  | o, n + 1 => by simp [read, length_read B _ n]
theorem getD_read (B : Blk) : ∀ o n i, i < n → (B.read o n).getD i .sec = B.cell (o + i)
  | _, _ + 1, 0, _ => rfl
  | o, n + 1, i + 1, h => by rw [read, List.getD_cons_succ, getD_read B _ n i (by omega)]; congr 1; omega

/-- The same object but for the cells. -/
def Like (B C : Blk) : Prop := C.size = B.size ∧ C.writable = B.writable ∧ C.align = B.align
theorem Like.trans {A B C : Blk} (h : Like A B) (k : Like B C) : Like A C := ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.trans h.2.2⟩
theorem Like.t (B : Blk) (t) : Like B { B with t } := ⟨rfl, rfl, rfl⟩

/-- C is B with the cells f from o up to e. -/
def Wrote (B C : Blk) (o e : ℕ) (f : ℕ → A Cell) : Prop := Like B C ∧ ∀ j, C.cell j = if o ≤ j ∧ j < e ∧ j < B.size then f j else B.cell j

theorem word_set (B : Blk) (i : ℕ) (w : Word) (h : 8 * i < B.size) : Wrote B { B with t := B.t.set i w 0 B.words } (8 * i) (8 * i + 8) fun j => w.cell (j % 8) := ⟨.t _ _, fun j => by
  simp only [cell_eq]
  split
  · rw [Seg.get_set _ _ _ _ (Nat.zero_le _) (by rw [words_eq]; omega) (Nat.zero_le _) (by rw [words_eq]; omega)]
    by_cases e : j / 8 = i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [if_neg (by omega)]⟩

theorem words_paste (B : Blk) (a b s) (f : ℕ → Word) (hs : ∀ x y k, a ≤ x → y ≤ b → x ≤ k → k < y → (s x y).get k = f k) :
    Wrote B { B with t := B.t.paste a b s 0 B.words } (8 * a) (8 * b) fun j => (f (j / 8)).cell (j % 8) := ⟨.t _ _, fun j => by
  simp only [cell_eq]
  split
  · rw [Seg.get_paste hs _ _ _ _ (Nat.zero_le _) (by rw [words_eq]; omega)]
    by_cases e : a ≤ j / 8 ∧ j / 8 < b
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [if_neg (by omega)]⟩

theorem setCell_wrote (B : Blk) (o x) : Wrote B (B.setCell o x) o (o + 1) fun _ => x := by
  unfold setCell; plainly
  split
  · obtain ⟨l, h⟩ := word_set B (o / 8) (pack ((B.t.get (o / 8)).cells.set (o % 8) x)) (by omega)
    refine ⟨l, fun j => ?_⟩
    rw [h]; dsimp only
    split
    · rw [cell_pack _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_set, length_cells]
      by_cases e : o % 8 = j % 8
      · rw [if_pos e, if_pos (by omega), if_pos (by omega)]; rfl
      · rw [if_neg e, if_neg (by omega), ← List.getD_eq_getElem?_getD, cells_getD _ (by omega), cell_eq, if_pos (by omega), show j / 8 = o / 8 by omega]
    · rw [if_neg (by omega)]
  · exact ⟨⟨rfl, rfl, rfl⟩, fun j => by rw [if_neg (by omega)]⟩

theorem write_wrote : ∀ (l : List (A Cell)) (B : Blk) (o), Wrote B (B.write o l) o (o + l.length) fun j => l.getD (j - o) .sec
  | [], B, o => ⟨⟨rfl, rfl, rfl⟩, fun j => by rw [if_neg (by simp; omega)]; rfl⟩
  | x :: r, B, o => by
    obtain ⟨l1, h1⟩ := setCell_wrote B o x
    obtain ⟨l2, h2⟩ := write_wrote r (B.setCell o x) (o + 1)
    refine ⟨l1.trans l2, fun j => ?_⟩
    rw [write, Nat.succ_eq_add_one, h2, h1, l1.1, List.length_cons]; dsimp only
    by_cases a : o + 1 ≤ j ∧ j < o + 1 + r.length ∧ j < B.size
    · rw [if_pos a, if_pos (by omega), show j - o = j - (o + 1) + 1 by omega]; rfl
    · rw [if_neg a]
      by_cases b : o ≤ j ∧ j < o + 1 ∧ j < B.size
      · rw [if_pos b, if_pos (by omega), show j - o = 0 by omega]; rfl
      · rw [if_neg b, if_neg (by omega)]

theorem fill_wrote (B : Blk) (o n x) {w : Word} (hw : ∀ i < 8, w.cell i = x) : Wrote B (B.fill o n x w) o (o + n) fun _ => x := by
  have rep (k j) (h : j < k) : (List.replicate k x).getD j .sec = x := by simp [h]
  unfold fill; plainly
  split
  · obtain ⟨l1, h1⟩ := words_paste B ((o + 7) / 8) ((o + n) / 8) (fun _ _ => .leaf w) (fun _ => w) fun _ _ _ _ _ _ _ => rfl
    obtain ⟨l2, h2⟩ := write_wrote (.replicate (8 * ((o + 7) / 8) - o) x) _ o
    obtain ⟨l3, h3⟩ := write_wrote (.replicate (o + n - 8 * ((o + n) / 8)) x) _ (8 * ((o + n) / 8))
    refine ⟨(l1.trans l2).trans l3, fun j => ?_⟩
    rw [h3, h2, h1, l2.1, l1.1]
    simp only [List.length_replicate]
    split
    · rw [if_pos (by omega), rep _ _ (by omega)]
    split
    · rw [if_pos (by omega), rep _ _ (by omega)]
    split
    · rw [if_pos (by omega), hw _ (by omega)]
    · rw [if_neg (by omega)]
  · obtain ⟨l, h⟩ := write_wrote (.replicate n x) B o
    refine ⟨l, fun j => ?_⟩
    rw [h, List.length_replicate]; dsimp only
    split
    · exact rep _ _ (by omega)
    · rfl

theorem of_all {B : Blk} {q p o n} (hp : ∀ w : Word, p w = true → ∀ i < 8, q (w.cell i) = true) (h : B.all q p o n = true) : ∀ j, o ≤ j → j < o + n → q (B.cell j) = true := by
  have rd {a k} (h : (B.read a k).all q = true) (j) (h1 : a ≤ j) (h2 : j < a + k) : q (B.cell j) = true := by
    have e := getD_read B a k (j - a) (by omega)
    rw [show a + (j - a) = j by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)] at e
    exact e ▸ List.all_eq_true.1 h _ (List.getElem_mem _)
  intro j h1 h2
  unfold all at h; plainly at h
  split at h
  · simp only [Bool.and_eq_true] at h
    by_cases a : j < 8 * ((o + 7) / 8)
    · exact rd h.1.1 j h1 (by omega)
    by_cases b : 8 * ((o + n) / 8) ≤ j
    · exact rd h.2 j b (by omega)
    rw [cell_eq, if_pos (by omega)]
    exact hp _ (Seg.of_all h.1.2 _ (by omega) (by omega)) _ (by omega)
  · exact rd h j h1 h2

theorem copy_wrote (B C : Blk) (d s n) (hs : s + n ≤ C.size) : Wrote B (B.copy C d s n) d (d + n) fun j => C.cell (s + (j - d)) := by
  unfold copy; plainly
  split
  · rename_i c
    have al : d % 8 = 0 ∧ s % 8 = 0 := by
      have e : (d ||| s) % 2 ^ 3 = 0 := c.1
      rw [Nat.or_mod_two_pow] at e
      exact Nat.or_eq_zero_iff.1 e
    obtain ⟨l1, h1⟩ := words_paste B (d / 8) (d / 8 + n / 8) (fun x y => C.t.move (s / 8) (d / 8) (x + s / 8 - d / 8) (y + s / 8 - d / 8)) (fun k => C.t.get (k + s / 8 - d / 8))
      fun x y k a b c e => by
        have := Seg.get_move (s := s / 8) (d := d / 8) (a := x + s / 8 - d / 8) (b := y + s / 8 - d / 8) (by omega) C.t (k + s / 8 - d / 8) (by omega) (by omega)
        rwa [show k + s / 8 - d / 8 + d / 8 - s / 8 = k by omega] at this
    obtain ⟨l2, h2⟩ := write_wrote (C.read (s + 8 * (n / 8)) (n % 8)) _ (d + 8 * (n / 8))
    refine ⟨l1.trans l2, fun j => ?_⟩
    rw [h2, h1, l1.1, length_read]; dsimp only
    split
    · rw [if_pos (by omega), getD_read _ _ _ _ (by omega)]; congr 1; omega
    split
    · rw [if_pos (by omega), cell_eq, if_pos (by omega), show (s + (j - d)) / 8 = j / 8 + s / 8 - d / 8 by omega, show (s + (j - d)) % 8 = j % 8 by omega]
    · rw [if_neg (by omega)]
  rw [force_eq]
  generalize 8 * _ - s = k
  split
  · rename_i c
    have z := of_all (q := isZero) (fun w h i _ => by cases w <;> first | (cases Nat.eq_of_beq_eq_true h; simp [Word.cell, isZero]) | cases h) c.2
    obtain ⟨l1, h1⟩ := write_wrote (C.read s k) B d
    obtain ⟨l2, h2⟩ := fill_wrote (B.write d (C.read s k)) (d + k) (n - k) (.known (.byte 0)) (w := .num 0) fun i _ => by simp [Word.cell]
    refine ⟨l1.trans l2, fun j => ?_⟩
    rw [h2, h1, l1.1, length_read]; dsimp only
    split
    · have := z (s + (j - d)) (by omega) (by omega)
      rw [if_pos (by omega)]
      revert this; rcases C.cell (s + (j - d)) with (b | _ | _) | _ | _ <;> intro h <;> first | (cases UInt8.toNat_inj.1 (show b.toNat = (0 : UInt8).toNat from Nat.eq_of_beq_eq_true h); rfl) | cases h
    split
    · rw [if_pos (by omega), getD_read _ _ _ _ (by omega)]
    · rw [if_neg (by omega)]
  · obtain ⟨l, h⟩ := write_wrote (C.read s n) B d
    refine ⟨l, fun j => ?_⟩
    rw [h, length_read]; dsimp only
    split
    · exact getD_read _ _ _ _ (by omega)
    · rfl

end Blk

theorem mix_all {q : A Cell → Bool} {l : List (A Cell)} (h : (Nat.beq l.length 8 && l.all q) = true) : ∀ i < 8, q ((Word.mix l).cell i) = true := fun i hi => by
  plainly at h
  show q (l.getD i .sec) = true
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.all_eq_true.1 h.2 _ (List.getElem_mem _)
theorem open_cell (w : Word) (h : w.open = true) : ∀ i < 8, (w.cell i).open = true := by
  cases w <;> first | exact mix_all h | exact fun _ _ => rfl | cases h
theorem older_cell (b) (w : Word) (h : w.older b = true) : ∀ i < 8, older b (w.cell i) = true := by
  cases w <;> first | exact mix_all h | exact fun _ _ => rfl | exact fun _ _ => h | (intro i _; simp only [Word.cell]; cases Nat.testBit _ i <;> rfl) | cases h

end NistP.Small.Step
