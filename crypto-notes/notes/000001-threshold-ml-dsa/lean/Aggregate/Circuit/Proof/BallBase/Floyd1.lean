import Aggregate.Circuit.Statement.BallBase

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

def bSteps (bin : ℕ) : List ℕ := (List.range' 1 48).filter fun t => (place t).1 = bin

def bMask (bin : ℕ) : W := (bSteps bin).foldl (fun a t => a ||| low t <<< (place t).2) 0

def bInner (bin : ℕ) : W := (bSteps bin).foldl (fun a t => a ||| low (t - 1) <<< (place t).2) 0

variable (L : SibLayout)

def bSame (bin b : ℕ) : WordExpr := (bSteps bin).foldl (fun a t =>
  a ^^^ ((wd (L.sibOut + b)).mask (low t)).rot ((place t).2 : ℤ) ^^^ jbit L t b (low t <<< (place t).2)) (kc ones)

def bDiff (bin lev : ℕ) : WordExpr := wd (eqWd L lev bin) ^^^ ((wd (eqWd L lev bin)).mask (bInner bin)).rot 1

def bOld (bin : ℕ) : WordExpr := (bSteps bin).foldl (fun a t => a ^^^ (sigma L (t - 1)).rot ((place t).2 : ℤ)) (kc 0)

def bS (bin : ℕ) : WordExpr := (bSteps bin).foldl (fun a t => a ^^^ sp (L.xofW 0) t (low t <<< (place t).2)) (kc 0)

def binRowList (bin : ℕ) : List AndW :=
  let m := bMask bin
  [((bSame L bin 0).mask m, (bSame L bin 1).mask m, (wd (eqWd L 0 bin)).mask m, m),
   ((bSame L bin 2).mask m, (bSame L bin 3).mask m, (wd (eqWd L 1 bin)).mask m, m),
   ((bSame L bin 4).mask m, (bSame L bin 5).mask m, (wd (eqWd L 2 bin)).mask m, m),
   ((bSame L bin 6).mask m, (bSame L bin 7).mask m, (wd (eqWd L 3 bin)).mask m, m),
   ((wd (eqWd L 0 bin)).mask m, (wd (eqWd L 1 bin)).mask m, (wd (eqWd L 4 bin)).mask m, m),
   ((wd (eqWd L 2 bin)).mask m, (wd (eqWd L 3 bin)).mask m, (wd (eqWd L 5 bin)).mask m, m),
   ((wd (eqWd L 4 bin)).mask m, (wd (eqWd L 5 bin)).mask m, (bDiff L bin 6).mask m, m),
   ((bDiff L bin 6).mask m, (bOld L bin ^^^ bS L bin).mask m, (bOld L bin ^^^ bDiff L bin 7).mask m, m)]

theorem binRows_eq (acc : List AndW) (bin : ℕ) : binRows L acc bin = acc ++ binRowList L bin := by
  simp only [binRows, binRowList, bSame, bMask, bInner, bDiff, bOld, bS, bSteps, push, List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.append_assoc, List.singleton_append, List.cons_append, Nat.reduceMul, Nat.reduceAdd]

def planeRow (b : ℕ) : AndW :=
  let ib : W := BitVec.ofNat 64 ((List.range 49).foldl (fun a t => a + ((207 + t) / 2 ^ b % 2) * 2 ^ t) 0)
  let jp := (List.range 49).foldl (fun a t => a ^^^ jbit L t b (1#64 <<< t)) (kc ib)
  ((wd L.col ^^^ kc ones).mask (low 49), jp.mask (low 49), (wd (L.sibOut + b) ^^^ kc ib).mask (low 49), low 49)

theorem foldl_push_map (f : ℕ → AndW) : ∀ (l : List ℕ) (acc : List AndW),
    l.foldl (fun acc b => acc ++ [f b]) acc = acc ++ l.map f
  | [], acc => by simp
  | b :: l, acc => by simp [foldl_push_map f l, List.append_assoc]

theorem step4Planes_eq (acc : List AndW) : step4Planes L acc = acc ++ (List.range 8).map (planeRow L) := by
  unfold step4Planes
  exact foldl_push_map (planeRow L) _ acc

theorem step4_eq : step4 L = (List.range 8).map (planeRow L) ++ (List.range 19).flatMap (binRowList L) := by
  unfold step4
  rw [step4Planes_eq, List.nil_append]
  generalize (List.range 8).map (planeRow L) = a
  have : ∀ (l : List ℕ) (acc : List AndW), l.foldl (binRows L) acc = acc ++ l.flatMap (binRowList L) := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => intro acc; simp [List.foldl_cons, binRows_eq, ih, List.append_assoc]
  exact this _ a

theorem place_run : ∀ t : Fin 49, 1 ≤ (t : ℕ) → (place t).2 + t ≤ 64 := by decide +kernel

theorem place_bin : ∀ t : Fin 49, 1 ≤ (t : ℕ) → (place t).1 < 19 := by decide +kernel

theorem place_disj : ∀ t t' : Fin 49, 1 ≤ (t : ℕ) → 1 ≤ (t' : ℕ) → t ≠ t' → (place t).1 = (place t').1 →
    (place t).2 + t ≤ (place t').2 ∨ (place t').2 + t' ≤ (place t).2 := by decide +kernel

theorem inner_before : ∀ t : Fin 49, 1 ≤ (t : ℕ) →
    (bInner (place t).1).getLsbD (((place t).2 + 63) % 64) = false := by decide +kernel

end Aggregate.Circuit.Rounds.Circ
