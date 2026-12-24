import KeyMoves.Proof.ShiftDefs
import KeyMoves.Proof.Plain

/-! # Values of the code that reads the table, and how they add -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T) (t δ : Pos T → Val T) {M : Type} [AddCommGroup M]

theorem val_dealt (R : Rings T) (seed : Key T) (f f' : ℕ) (l : Role) : val t (dealt D R seed f f' l) = some (dealtV D t R seed f f' l) := by
  unfold dealt dealtV
  cases l.new
  · simp only [Bool.false_eq_true, if_false, val_bind, val_map, val_read, val_pure, Option.map_some, Option.bind_some]
    rw [val_mapM t _ _ (fun a => (t (some seed, D.H (.low a))).1) fun _ _ => by simp, val_mapM t _ _ (fun a => (t (some seed, D.H (.coin a))).1.2) fun _ _ => by simp]
    rfl
  · simp only [if_true, val_bind, val_pure]
    rw [val_mapM t _ _ (fun b => poly ((List.range (f' + 1)).map fun a => (t (some seed, D.H (.coef (min a b) (max a b)))).1) (R.pt l.index)) fun b _ => by
      rw [val_map, val_mapM t _ _ (fun a => (t (some seed, D.H (.coef (min a b) (max a b)))).1) fun _ _ => by simp]; rfl]
    rfl
theorem val_pads (r : Run T) (l i j : Role) (c : ℕ) : val t (r.pads D l i j c) = some (r.padsV D t l i j c) := by
  unfold Run.pads Run.padsV
  simp only [val_bind, val_read, val_pure, Option.bind_some]
  rw [val_mapM t _ _ (fun h => (t (some (r.key D l), D.H (.deal r.rid i j h))).1) fun _ _ => by simp]
  rfl
theorem val_drawn [Module T.A M] (s : Setup T) (R : Rings T) (su : T.Name) (y : Layout) (j : ℕ) (use : Use T) (part : Val T → M) :
    val t (s.drawn D R su y j use part) = some (s.drawnV D t R su y j use part) := val_sumOver t _ _ _ fun _ _ => by simp
theorem val_padding (s : Setup T) (su : T.Name) (P : List ℕ) (j : ℕ) (use : PairUse T) (part : Val T → M) :
    val t (s.padding D su P j use part) = some (s.paddingV D t su P j use part) := val_sumOver t _ _ _ fun _ _ => by simp

theorem zipWith_map_same {X Y Z W : Type} (f : Y → Z → W) (l : List X) (a : X → Y) (b : X → Z) :
    List.zipWith f (l.map a) (l.map b) = l.map fun x => f (a x) (b x) := by simp
theorem poly_map_add [Module T.A M] {X : Type} (l : List X) (a b : X → M) (x : T.A) :
    poly (l.map fun y => a y + b y) x = poly (l.map a) x + poly (l.map b) x := by
  rw [← poly_zipWith_add (by simp), zipWith_map_same]
theorem length_dealtV (R : Rings T) (seed : Key T) (f f' : ℕ) (l : Role) : (dealtV D t R seed f f' l).1.length = if l.new then f' + 1 else 1 := by
  unfold dealtV; cases l.new <;> simp
theorem length_padsV (r : Run T) (l i j : Role) (c : ℕ) : (r.padsV D t l i j c).1.length = c := by simp [Run.padsV]
theorem dealtV_add (R : Rings T) (seed : Key T) (f f' : ℕ) (l : Role) : dealtV D (t + δ) R seed f f' l =
    (List.zipWith (· + ·) (dealtV D t R seed f f' l).1 (dealtV D δ R seed f f' l).1, (dealtV D t R seed f f' l).2 + (dealtV D δ R seed f f' l).2) := by
  unfold dealtV
  cases l.new
  · simp only [Bool.false_eq_true, if_false, Pi.add_apply, Prod.fst_add, Prod.snd_add, poly_map_add, poly_cons, List.zipWith_cons_cons,
      List.zipWith_nil_left, smul_add, add_add_add_comm]
  · simp only [if_true, Pi.add_apply, Prod.fst_add, poly_map_add, zipWith_map_same, add_zero]
theorem Run.padsV_add (r : Run T) (l i j : Role) (c : ℕ) : r.padsV D (t + δ) l i j c =
    (List.zipWith (· + ·) (r.padsV D t l i j c).1 (r.padsV D δ l i j c).1, (r.padsV D t l i j c).2 + (r.padsV D δ l i j c).2) := by
  simp only [Run.padsV, Pi.add_apply, Prod.fst_add, Prod.snd_add, zipWith_map_same]
theorem Setup.drawnV_add [Module T.A M] (s : Setup T) (R : Rings T) (su : T.Name) (y : Layout) (j : ℕ) (use : Use T) {part : Val T → M}
    (h : ∀ a b, part (a + b) = part a + part b) : s.drawnV D (t + δ) R su y j use part = s.drawnV D t R su y j use part + s.drawnV D δ R su y j use part := by
  simp only [Setup.drawnV, Pi.add_apply, h, smul_add, List.sum_map_add]
theorem Setup.paddingV_add (s : Setup T) (su : T.Name) (P : List ℕ) (j : ℕ) (use : PairUse T) {part : Val T → M}
    (h : ∀ a b, part (a + b) = part a + part b) : s.paddingV D (t + δ) su P j use part = s.paddingV D t su P j use part + s.paddingV D δ su P j use part := by
  simp only [Setup.paddingV, Pi.add_apply, h, ← List.sum_map_add]
  congr 2; funext l; split <;> abel

end KeyMoves
