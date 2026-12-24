import Refine.MoulinMajorityFull.Proof.CircuitPath
import Refine.MoulinMajorityFull.Proof.Game.Run.Shows
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority

theorem masksAt_cursor (pts : Bool → ℕ → Fp) (c : List (Relation Fp)) (n : Bool → ℕ) :
    (masksAt pts c n).1.length = c.length := by
  induction c generalizing n with
  | nil => rfl
  | cons x c ih => simp [masksAt, ih]

theorem masksAt_eq (pts : Bool → ℕ → Fp) (plain kept : Array Fp) (hp : pts false = rd' plain) (hk : pts true = rd' kept)
    (c : List (Relation Fp)) (n : Bool → ℕ) (acc : Array Fp) :
    masksC plain kept c (acc, n false, n true) = (acc ++ (masksAt pts c n).1.toArray, (masksAt pts c n).2 false, (masksAt pts c n).2 true) := by
  induction c generalizing n acc with
  | nil => simp [masksC, masksAt]
  | cons x c ih =>
    have ih' := ih (fun b => if x.mask = some b then n b + 1 else n b)
    unfold masksC at ih' ⊢
    rcases hx : x.mask with _ | _ | _ <;> simp only [hx] at ih' <;>
      simp only [List.foldl_cons, masksAt, hx] <;> simp at ih' <;> simp [ih', hp, hk]

namespace Prog
variable (m : Prog) (pts : Bool → ℕ → Fp) (ys : Ys)
theorem boarding_eq : m.boarding ys = ((m.board ys).drop m.landed).map fun y => (y.1.map fun p => p.1 * p.2).sum + y.2 := by
  simp [Prog.boarding, Prog.board, List.map_drop, Function.comp_def, List.map_map]

theorem boarding_of_boards {m' : Prog} {c : List (Relation Fp)} (h : Boards pts ys m m' c) (hl : m'.landed = m.count)
    (hc : (m.board ys).length = m.count) :
    m'.boarding ys = (valuesC (lowC c (masksAt pts c m.taken).1.toArray)).toList := by
  rw [boarding_eq, h.1, hl, List.drop_left' hc]
  simp only [valuesC, lowC, Array.toList_map, Array.toList_zip]
  generalize (masksAt pts c m.taken).1 = ms
  clear h hl hc
  induction c generalizing ms with
  | nil => simp
  | cons x c ih => cases ms with
    | nil => simp
    | cons r ms => simp [ih]
theorem reply_eq (c : List (Relation Fp)) (y : Array Fp) (hs : y.size = c.length) (hy : ∀ j (h : j < y.size), y[j] = ys (m.count + j)) :
    reply pts ys m c = resultsC (masksAt pts c m.taken).1.toArray y := by
  have hl := masksAt_cursor pts c m.taken
  apply List.ext_getElem
  · simp [reply, resultsC, hl, hs]
  · intro j h1 h2
    simp only [reply, List.getElem_map, List.getElem_zipIdx, resultsC, Array.toList_map, Array.toList_zip,
      List.getElem_zip, Array.getElem_toList]
    have : j < y.size := by simp [reply, hl] at h1; omega
    rw [hy j this]; simp
end Prog
end Refine.MoulinMajorityFull
