import Refine.GlazeJoined.Proof.Commit.Cells
/-! # Columns in a row -/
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

/-- The words of l hold N columns of L values each. -/
def Flat (l : List Fp) (N L : ℕ) (G : ℕ → ℕ → F) : Prop := Fn l (N * L) fun p => G (p / L) (p % L)
namespace Flat
variable {l : List Fp} {N L : ℕ} {G G' : ℕ → ℕ → F} (h : Flat l N L G)
include h
theorem length : l.length = N * L := Fn.length h
theorem get {g r p : ℕ} (hr : r < L) (e : p = g * L + r) (hp : p < l.length) : Canon l[p] ∧ fp l[p] = G g r := by
  have := Fn.get h hp
  rwa [((at_iff p g r hr).1 e).1, ((at_iff p g r hr).1 e).2] at this
theorem congr (e : ∀ g < N, ∀ r < L, G g r = G' g r) : Flat l N L G' := Fn.congr h fun p hp => by
  have : 0 < L := Nat.pos_of_ne_zero fun z => by simp [z] at hp
  exact e _ ((Nat.div_lt_iff_lt_mul this).2 hp) _ (Nat.mod_lt _ this)
theorem set {g r p : ℕ} (hr : r < L) (e : p = g * L + r) {w : Fp} (c : Canon w) :
    Flat (l.set p w) N L fun g' r' => if g' = g ∧ r' = r then fp w else G g' r' := (Fn.set h p c rfl).congr fun q _ => by
  beta_reduce
  by_cases z : q = p
  · rw [z, Function.update_self, if_pos ((at_iff p g r hr).1 e)]
  · rw [Function.update_of_ne z, if_neg fun y => z (e ▸ (at_iff q g r hr).2 y)]
theorem column {g : ℕ} (hg : g < N) {y : List Fp} {a : ℕ → F} (hy : Fn y L a) :
    Flat (l.setSlice! (g * L) y) N L fun g' r => if g' = g then a r else G g' r := by
  have l1 := h.length
  have l2 := hy.length
  have up : g * L + L ≤ N * L := by rw [← add_one_mul]; exact Nat.mul_le_mul_right _ hg
  refine Fn.of (by simpa using l1) fun p hp => ?_
  have hp' : p < l.length := by simpa using hp
  have pos : 0 < L := Nat.pos_of_ne_zero fun z => by simp [z] at l1; simp [l1] at hp'
  have e := Nat.div_add_mod p L
  have m := Nat.mod_lt p pos
  rw [← getElem!_pos _ p hp]
  beta_reduce
  by_cases q : p / L = g
  · rw [q, mul_comm] at e
    rw [if_pos q, List.getElem!_setSlice!_middle _ _ _ _ (by omega), show p - g * L = p % L by omega, getElem!_pos _ _ (by omega)]
    exact hy.get _
  · have : p < g * L ∨ g * L + L ≤ p := by
      rcases lt_or_gt_of_ne q with c | c
      · left; have := Nat.mul_le_mul_left L (show p / L + 1 ≤ g from c); rw [mul_add_one, mul_comm L g] at this; omega
      · right; have := Nat.mul_le_mul_left L (show g + 1 ≤ p / L from c); rw [mul_add_one, mul_comm L g] at this; omega
    rw [if_neg q]
    rcases this with c | c
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, getElem!_pos l p hp']; exact Fn.get h hp'
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), getElem!_pos l p hp']; exact Fn.get h hp'
end Flat

theorem cell_nil (W D c r) : cell W D [] [] c r = 0 := by simp [cell, hid]
/-- One more coefficient of a mask. -/
theorem cell_take {S : Sizes} (fs : S.Facts) (a : List F) (i : ℕ) (hi : i ≤ S.degree) (ha : a.length = S.degree + 1) (c r : ℕ) (hc : c < 4) :
    cell 4 S.down (a.take (i + 1)) [] c r = if c = min (i / 17) 3 ∧ r = i - 17 * min (i / 17) 3 + (if min (i / 17) 3 = 3 then S.down else 0)
      then a.getD i 0 else cell 4 S.down (a.take i) [] c r := by
  have := fs.down; have := fs.degree; have := fs.points
  have l : (a.take i).length = i := by simp; omega
  rw [Glaze.Argument.take_push a (by omega)]
  simp only [cell, hid, List.getD_nil, ite_self, add_zero, sub_zero, getD_push, l]
  generalize hl : (if c + 1 < 4 then 0 else S.down) = low
  have : c + 1 < 4 ∧ low = 0 ∨ c = 3 ∧ low = S.down := by split at hl <;> omega
  generalize hd : (if min (i / 17) 3 = 3 then S.down else 0) = d
  have : min (i / 17) 3 = 3 ∧ d = S.down ∨ min (i / 17) 3 < 3 ∧ d = 0 := by split at hd <;> omega
  by_cases q : c = min (i / 17) 3 ∧ r = i - 17 * min (i / 17) 3 + d
  · rw [if_pos q, if_pos (by omega), if_pos (by omega), List.getD_eq_default _ _ (by omega), zero_add]
  · rw [if_neg q]
    split
    · rw [if_neg (by omega), add_zero]
    · rfl
variable (S : Sizes) (P : List (List F))
/-- The columns while a mask with the coefficients a and the cuts y is laid out after those of xs. -/
def mid (xs : List (List (List F))) (a : List F) (y : List (List F)) (g r : ℕ) : F :=
  let n := 1 + S.rows + 4 * xs.length
  if g < n then colOf S P xs g r else if g < n + 4 then cell 4 S.down a y (g - n) r else 0
theorem mid_start (xs g r) : upTo S P xs (1 + S.rows + 4 * xs.length) g r = mid S P xs [] [] g r := by simp [upTo, mid, cell_nil]
theorem mid_end (fs : S.Facts) (xs y g r) (h : xs.length < S.mixes) : mid S P xs (P.getD (S.rows + 1 + xs.length) []) y g r =
    upTo S P (xs ++ [y]) (1 + S.rows + 4 * (xs ++ [y]).length) g r := by
  simp only [mid, upTo, List.length_append, List.length_singleton]
  split
  · rw [if_pos (by omega), colOf_push _ _ _ _ _ _ ‹_›]
  · split
    · rw [if_pos (by omega), ← colOf_new S P fs xs y _ r (by omega) h]; congr 1; omega
    · rw [if_neg (by omega)]
theorem cell_cut (W D a) (ys : List (List F)) (zs : List F) (x : F) (h : ys.length + 1 < W) {d : ℕ} (hd : (if ys.length + 2 < W then 0 else D) = d)
    (c r : ℕ) : cell W D a (ys ++ [zs ++ [x]]) c r = if c = ys.length + 1 ∧ r = d + zs.length then cell W D a (ys ++ [zs]) c r - x else
      if c = ys.length ∧ r = 17 + zs.length then cell W D a (ys ++ [zs]) c r + x else cell W D a (ys ++ [zs]) c r := by
  rw [cell_push W D a ys zs x h, hd]
  by_cases q1 : c = ys.length + 1 ∧ r = d + zs.length
  · rw [if_pos q1, if_pos q1, if_neg (by omega), add_zero]
  · rw [if_neg q1, if_neg q1, sub_zero]
    split <;> simp
theorem mid_cut (xs a) (ys : List (List F)) (zs : List F) (x : F) (h : ys.length + 1 < 4) {d : ℕ} (hd : (if ys.length + 2 < 4 then 0 else S.down) = d)
    (g r : ℕ) : let n := 1 + S.rows + 4 * xs.length; let G := mid S P xs a (ys ++ [zs])
    mid S P xs a (ys ++ [zs ++ [x]]) g r = if g = n + (ys.length + 1) ∧ r = d + zs.length then G g r - x else
      if g = n + ys.length ∧ r = 17 + zs.length then G g r + x else G g r := by
  simp only [mid]
  by_cases q1 : g < 1 + S.rows + 4 * xs.length
  · rw [if_pos q1, if_pos q1, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg q1, if_neg q1]
    by_cases q2 : g < 1 + S.rows + 4 * xs.length + 4
    · rw [if_pos q2, if_pos q2, cell_cut 4 _ a ys zs x h hd]
      exact if_congr (by omega) rfl (if_congr (by omega) rfl rfl)
    · rw [if_neg q2, if_neg q2, if_neg (by omega), if_neg (by omega)]

end Refine.GlazeJoined
