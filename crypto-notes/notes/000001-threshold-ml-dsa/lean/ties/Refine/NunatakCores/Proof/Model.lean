import Refine.NunatakCores.Statement.Model
import Refine.NunatakCores.Proof.Profile.Facts
import MoulinCores.Proof.Lift.Rank
/-! # The chains are those of the model -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
open _root_.MoulinCores (Engine)
open _root_.MoulinCores.Lift (detOf survives rank_of_check)

theorem addUp_eq (x a : List ℤ) : MoulinCores.addUp x (a.map term) = addUp x a := by
  unfold MoulinCores.addUp addUp
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun w _ => ?_)
  simp only [Function.comp, term, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split
  · show _ = -x[w.natAbs]?.getD 0 - 1
    norm_num; ring
  · show _ = x[w.natAbs]?.getD 0
    norm_num
theorem line_eq {e : Engine} {c : Adds} (h : ReadsAs e c) (x : Fin e.dealers → ℤ) (l : Fin e.lines) : e.line x l = c.out (List.ofFn x) l := by
  have hl : c.lines.length = e.lines := by simpa using (congrArg List.length h.2.2).symm
  have e1 : e.last l = (c.lines[l.val]!).map term := by
    have := List.getElem_of_eq h.2.2 (i := l.val) (by simp)
    rw [getElem!_pos c.lines _ (by have := l.isLt; omega)]
    simpa using this
  rw [Engine.line, Adds.out, h.2.1, e1, addUp_eq, List.foldl_map]
  simp only [addUp_eq]
theorem lost_eq {e : Engine} {c : Adds} (h : ReadsAs e c) (l : Fin e.lines) : e.lost l = c.lost l := by
  rw [Engine.lost, Adds.lost, line_eq h, ← h.1]
  congr 2
  exact List.ofFn_const ..
theorem row_eq {e : Engine} {c : Adds} (h : ReadsAs e c) (l : Fin e.lines) : List.ofFn (e.matrix l) = c.row l := by
  rw [Adds.row, ← h.1]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Engine.matrix, line_eq h, lost_eq h]
  congr 2
  refine List.ext_getElem (by simp) fun j g1 g2 => ?_
  simp only [List.getElem_ofFn, List.getElem_set, List.getElem_replicate, Pi.single_apply, Fin.mk.injEq, eq_comm]

/-- For each chain its distinct columns, the kind of each column, and the minors that do not vanish. -/
def columns : ℕ → Bool → Bool → List (List ℤ) × List ℕ × List (List ℕ)
  | 4, false, _ => ([[0, 0, 1], [0, 1, -1], [0, 1, 0], [1, -1, 0], [1, 0, 0], [1, 0, 1]], [0, 1, 1, 2, 3, 3, 4, 5, 5],
      [[0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 3, 4], [0, 3, 5], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 3, 4], [1, 3, 5], [1, 4,
      5], [2, 3, 5], [2, 4, 5], [3, 4, 5]])
  | 6, false, _ => ([[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 1], [1, 0, 0, 1], [1, 0, 1, 0], [1, 1, -1, -1], [1, 1, -1, 0], [1, 1, 0, 0]], [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9],
      [[0, 1, 2, 5], [0, 1, 2, 6], [0, 1, 2, 7], [0, 1, 2, 8], [0, 1, 2, 9], [0, 1, 3, 5], [0, 1, 3, 6], [0, 1, 3, 7], [0, 1, 3, 8], [0, 1, 3, 9], [0, 1, 4,
      5], [0, 1, 4, 6], [0, 1, 4, 7], [0, 1, 4, 8], [0, 1, 4, 9], [0, 1, 5, 7], [0, 1, 5, 8], [0, 1, 5, 9], [0, 1, 6, 7], [0, 1, 6, 8], [0, 1, 6, 9], [0, 2,
      4, 5], [0, 2, 4, 6], [0, 2, 4, 7], [0, 2, 4, 8], [0, 2, 4, 9], [0, 2, 5, 6], [0, 2, 5, 7], [0, 2, 5, 8], [0, 2, 6, 7], [0, 2, 6, 8], [0, 2, 6, 9], [0,
      2, 7, 9], [0, 2, 8, 9], [0, 3, 4, 5], [0, 3, 4, 6], [0, 3, 4, 7], [0, 3, 4, 8], [0, 3, 4, 9], [0, 3, 5, 6], [0, 3, 5, 7], [0, 3, 5, 8], [0, 3, 6, 7],
      [0, 3, 6, 8], [0, 3, 6, 9], [0, 3, 7, 9], [0, 3, 8, 9], [0, 4, 5, 6], [0, 4, 5, 7], [0, 4, 5, 8], [0, 4, 5, 9], [0, 4, 6, 7], [0, 4, 6, 8], [0, 4, 6,
      9], [0, 4, 7, 9], [0, 4, 8, 9], [0, 5, 6, 7], [0, 5, 6, 8], [0, 5, 6, 9], [0, 5, 7, 9], [0, 5, 8, 9], [0, 6, 7, 9], [0, 6, 8, 9], [1, 2, 3, 5], [1, 2,
      3, 6], [1, 2, 3, 7], [1, 2, 3, 8], [1, 2, 3, 9], [1, 2, 4, 5], [1, 2, 4, 6], [1, 2, 4, 7], [1, 2, 4, 8], [1, 2, 4, 9], [1, 2, 5, 6], [1, 2, 5, 7], [1,
      2, 5, 8], [1, 2, 5, 9], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 7, 9], [1, 3, 5, 6], [1, 3, 5, 7], [1, 3, 5, 8], [1, 3, 5, 9], [1, 3, 6, 7], [1, 3, 6, 8],
      [1, 3, 6, 9], [1, 3, 7, 8], [1, 3, 7, 9], [1, 4, 5, 6], [1, 4, 5, 7], [1, 4, 5, 8], [1, 4, 5, 9], [1, 4, 6, 7], [1, 4, 6, 8], [1, 4, 6, 9], [1, 4, 7,
      8], [1, 4, 7, 9], [1, 5, 6, 7], [1, 5, 6, 8], [1, 5, 6, 9], [1, 5, 7, 8], [1, 5, 7, 9], [1, 6, 7, 8], [1, 6, 7, 9], [2, 3, 4, 5], [2, 3, 4, 6], [2, 3,
      4, 7], [2, 3, 4, 8], [2, 3, 4, 9], [2, 3, 5, 6], [2, 3, 5, 7], [2, 3, 5, 8], [2, 3, 6, 7], [2, 3, 6, 8], [2, 3, 6, 9], [2, 3, 7, 9], [2, 3, 8, 9], [2,
      4, 5, 6], [2, 4, 5, 7], [2, 4, 5, 9], [2, 4, 6, 7], [2, 4, 6, 8], [2, 4, 6, 9], [2, 4, 7, 8], [2, 4, 8, 9], [2, 5, 6, 7], [2, 5, 6, 8], [2, 5, 6, 9],
      [2, 5, 7, 8], [2, 5, 7, 9], [2, 5, 8, 9], [2, 6, 7, 8], [2, 6, 7, 9], [2, 7, 8, 9], [3, 4, 5, 6], [3, 4, 5, 7], [3, 4, 5, 8], [3, 4, 5, 9], [3, 4, 6,
      7], [3, 4, 6, 8], [3, 4, 6, 9], [3, 4, 7, 8], [3, 4, 7, 9], [3, 5, 6, 7], [3, 5, 6, 8], [3, 5, 6, 9], [3, 5, 7, 8], [3, 5, 7, 9], [3, 5, 8, 9], [3, 6,
      7, 8], [3, 6, 8, 9], [3, 7, 8, 9], [4, 5, 6, 7], [4, 5, 6, 8], [4, 5, 6, 9], [4, 5, 7, 8], [4, 5, 7, 9], [4, 5, 8, 9], [4, 6, 7, 8], [4, 6, 7, 9], [4,
      6, 8, 9], [4, 7, 8, 9], [5, 6, 7, 8], [5, 6, 7, 9], [5, 6, 8, 9], [5, 7, 8, 9], [6, 7, 8, 9]])
  | 8, false, _ => ([[0, 0, 1, -1], [0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 0, 1], [1, -1, 1, 1], [1, 0, -1, 1], [1, 0, 0, 0], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0, 0]], [0, 0, 1, 1, 2, 3, 3, 3, 4, 4, 5, 6, 7, 8, 9, 9, 9],
      [[0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 6], [0, 1, 2, 7], [0, 1, 2, 8], [0, 1, 2, 9], [0, 1, 3, 4], [0, 1, 3, 5], [0, 1, 3, 6], [0, 1, 3, 7], [0, 1, 3,
      8], [0, 1, 3, 9], [0, 1, 4, 5], [0, 1, 4, 6], [0, 1, 4, 7], [0, 1, 4, 8], [0, 1, 4, 9], [0, 1, 5, 9], [0, 1, 6, 9], [0, 1, 7, 9], [0, 1, 8, 9], [0, 2,
      3, 4], [0, 2, 3, 5], [0, 2, 3, 6], [0, 2, 3, 7], [0, 2, 3, 8], [0, 2, 3, 9], [0, 2, 4, 5], [0, 2, 4, 6], [0, 2, 4, 7], [0, 2, 4, 9], [0, 2, 5, 7], [0,
      2, 5, 8], [0, 2, 6, 7], [0, 2, 6, 8], [0, 2, 7, 8], [0, 2, 7, 9], [0, 2, 8, 9], [0, 3, 4, 5], [0, 3, 4, 6], [0, 3, 4, 7], [0, 3, 4, 8], [0, 3, 4, 9],
      [0, 3, 5, 7], [0, 3, 5, 8], [0, 3, 5, 9], [0, 3, 6, 7], [0, 3, 6, 8], [0, 3, 6, 9], [0, 3, 7, 8], [0, 3, 7, 9], [0, 3, 8, 9], [0, 4, 5, 7], [0, 4, 5,
      8], [0, 4, 5, 9], [0, 4, 6, 7], [0, 4, 6, 8], [0, 4, 6, 9], [0, 4, 7, 8], [0, 4, 8, 9], [0, 5, 7, 9], [0, 5, 8, 9], [0, 6, 7, 9], [0, 6, 8, 9], [0, 7,
      8, 9], [1, 2, 3, 4], [1, 2, 3, 5], [1, 2, 3, 6], [1, 2, 3, 7], [1, 2, 3, 8], [1, 2, 3, 9], [1, 2, 4, 6], [1, 2, 4, 7], [1, 2, 4, 9], [1, 2, 5, 6], [1,
      2, 5, 7], [1, 2, 5, 9], [1, 2, 6, 8], [1, 2, 7, 8], [1, 2, 8, 9], [1, 3, 4, 5], [1, 3, 4, 6], [1, 3, 4, 7], [1, 3, 4, 8], [1, 3, 4, 9], [1, 3, 5, 6],
      [1, 3, 5, 7], [1, 3, 5, 9], [1, 3, 6, 8], [1, 3, 6, 9], [1, 3, 7, 8], [1, 3, 7, 9], [1, 3, 8, 9], [1, 4, 5, 6], [1, 4, 5, 7], [1, 4, 5, 9], [1, 4, 6,
      8], [1, 4, 6, 9], [1, 4, 7, 8], [1, 4, 7, 9], [1, 4, 8, 9], [1, 5, 6, 9], [1, 5, 7, 9], [1, 6, 8, 9], [1, 7, 8, 9], [2, 3, 4, 5], [2, 3, 4, 6], [2, 3,
      4, 9], [2, 3, 5, 6], [2, 3, 5, 7], [2, 3, 5, 8], [2, 3, 5, 9], [2, 3, 6, 7], [2, 3, 6, 8], [2, 3, 7, 9], [2, 3, 8, 9], [2, 4, 5, 6], [2, 4, 5, 7], [2,
      4, 5, 9], [2, 4, 6, 7], [2, 4, 7, 9], [2, 5, 6, 7], [2, 5, 6, 8], [2, 5, 7, 8], [2, 5, 7, 9], [2, 5, 8, 9], [2, 6, 7, 8], [2, 7, 8, 9], [3, 4, 5, 6],
      [3, 4, 5, 7], [3, 4, 5, 8], [3, 4, 5, 9], [3, 4, 6, 7], [3, 4, 6, 8], [3, 4, 6, 9], [3, 4, 7, 9], [3, 4, 8, 9], [3, 5, 6, 7], [3, 5, 6, 8], [3, 5, 6,
      9], [3, 5, 7, 8], [3, 5, 7, 9], [3, 5, 8, 9], [3, 6, 7, 8], [3, 6, 7, 9], [3, 6, 8, 9], [3, 7, 8, 9], [4, 5, 6, 7], [4, 5, 6, 8], [4, 5, 6, 9], [4, 5,
      7, 8], [4, 5, 7, 9], [4, 5, 8, 9], [4, 6, 7, 8], [4, 6, 7, 9], [4, 7, 8, 9], [5, 6, 7, 9], [5, 6, 8, 9], [5, 7, 8, 9], [6, 7, 8, 9]])
  | 2, true, false => ([[0, 1], [1, -1], [1, 0], [1, 1]], [0, 1, 2, 3],
      [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]])
  | 3, true, false => ([[0, 1], [1, -1], [1, 0]], [0, 0, 1, 1, 2, 2],
      [[0, 1], [0, 2], [1, 2]])
  | 4, true, false => ([[0, 1], [1, -1], [1, 0], [1, 1]], [0, 0, 1, 1, 2, 2, 3],
      [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]])
  | 8, true, _ => ([[0, 0, 1], [0, 1, -1], [0, 1, 0], [1, -1, -1], [1, -1, 0], [1, 0, 0], [1, 0, 1], [1, 1, 1]], [0, 1, 1, 1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7],
      [[0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 3, 5], [0, 3, 6], [0, 3, 7], [0, 4,
      5], [0, 4, 6], [0, 4, 7], [0, 5, 7], [0, 6, 7], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1,
      4, 5], [1, 4, 6], [1, 4, 7], [1, 5, 6], [1, 5, 7], [1, 6, 7], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 4, 6], [2, 4, 7], [2, 5, 6], [2, 5, 7],
      [3, 4, 5], [3, 4, 6], [3, 4, 7], [3, 5, 6], [3, 6, 7], [4, 5, 6], [4, 5, 7], [4, 6, 7], [5, 6, 7]])
  | f, _, _ => ([[1]], List.replicate (f + 1) 0, [[0]])
/-- The same for profiles with no nonce. -/
def wideColumns : ℕ → List (List ℤ) × List ℕ × List (List ℕ)
  | 3 => columns 3 true false
  | 8 => ([[0, 0, 0, 1, -1], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 1, -1, 1, -1], [0, 1, 0, 0, 0], [0, 1, 0, 0, 1], [1, -1, 0, -1, 1], [1, 0, -1, 0, -1], [1, 0, 0, 0, -1], [1, 0, 1, 0, 0], [1, 0, 1, 1, 0]], [0, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10, 10, 10],
      [[2, 3, 4, 5, 10], [1, 4, 6, 7, 10], [0, 2, 3, 6, 7], [0, 4, 8, 9, 10], [1, 2, 5, 6, 8], [3, 4, 5, 7, 9], [2, 5, 7, 9, 10], [0, 3, 5, 6, 10], [1, 3, 7,
      8, 10], [0, 1, 2, 4, 10], [3, 4, 6, 8, 9], [0, 4, 5, 6, 7], [2, 4, 6, 8, 10], [1, 2, 3, 4, 7], [0, 3, 4, 7, 10], [1, 2, 4, 5, 9], [0, 2, 6, 9, 10], [1,
      4, 5, 8, 10], [5, 6, 7, 8, 10], [0, 1, 3, 4, 6], [2, 3, 8, 9, 10], [0, 2, 4, 5, 8], [2, 4, 6, 7, 9], [1, 3, 5, 6, 10], [0, 1, 5, 7, 10], [2, 3, 4, 5,
      6], [4, 5, 6, 9, 10], [2, 3, 4, 6, 10], [3, 6, 7, 9, 10], [0, 3, 5, 7, 8], [2, 4, 5, 7, 10], [2, 4, 7, 9, 10], [0, 1, 2, 3, 10], [0, 3, 4, 5, 10], [1,
      2, 6, 7, 10], [1, 4, 5, 6, 7], [2, 3, 5, 7, 10], [3, 4, 5, 7, 10], [3, 4, 6, 8, 10], [0, 4, 5, 6, 10], [0, 4, 7, 8, 10], [2, 3, 4, 8, 10], [4, 5, 7, 9,
      10], [0, 2, 4, 6, 7], [0, 2, 4, 9, 10], [0, 4, 6, 9, 10], [1, 2, 4, 6, 10], [2, 3, 4, 5, 7], [2, 3, 5, 6, 7], [2, 3, 5, 6, 10], [3, 4, 5, 9, 10], [3,
      4, 6, 7, 8], [3, 4, 7, 8, 9], [0, 2, 5, 6, 7], [1, 2, 3, 4, 9], [1, 2, 4, 7, 10], [1, 3, 4, 6, 9], [1, 3, 4, 7, 9], [2, 3, 4, 7, 10], [2, 3, 6, 7, 10],
      [2, 4, 5, 6, 7], [2, 4, 5, 6, 10], [2, 4, 5, 8, 10], [2, 4, 6, 7, 10], [3, 4, 5, 6, 10], [3, 4, 6, 7, 10], [4, 5, 6, 7, 10], [4, 6, 7, 8, 9]])
  | f => columns f false false
/-- The test on a chain. -/
def Checked (f : ℕ) (c : Adds) (d : List (List ℤ) × List ℕ × List (List ℕ)) : Prop :=
  (∀ l < c.lines.length, c.row l = d.2.1.map fun κ => (d.1.getD κ []).getD l 0) ∧
  (∀ κ < d.1.length, (Finset.univ.filter fun p : Fin c.D => d.2.1.getD p 0 = κ).card = d.2.1.count κ) ∧
  (∀ m ∈ d.2.2, (∀ j : Fin c.lines.length, m.getD j 0 < d.1.length ∧ m.getD j 0 ∈ m) ∧
    detOf c.lines.length (fun l j => (d.1.getD (m.getD j 0) []).getD l 0) % Common.q ≠ 0) ∧
  survives (d.2.1.count ·) d.1.length f d.2.2 = true
theorem checked : ∀ x ∈ allRows, ∀ a : Bool, Checked x.2.2.1 (chainOf x.2.2.1 (1 < x.2.1) a) (columns x.2.2.1 (1 < x.2.1) a) := by
  unfold Checked
  decide +kernel
theorem wide_checked : ∀ x ∈ wideRows, Checked x.2 (wideChain x.2) (wideColumns x.2) := by
  unfold Checked
  decide +kernel
theorem rank_of {e : Engine} {c : Adds} {d} (h : ReadsAs e c) (k : Checked e.f c d) (bad : Finset (Fin e.dealers)) (hb : bad.card ≤ e.f) :
    ∃ x, e.Spans bad x := by
  have hl : e.lines = c.lines.length := by simpa using congrArg List.length h.2.2
  have hr := row_eq h
  obtain ⟨f, b, dealers, lines, groups, inner, last, seat, cuts⟩ := e
  obtain rfl : dealers = c.D := h.1
  obtain rfl : lines = c.lines.length := hl
  refine rank_of_check _ d.1.length (d.2.1.getD · 0) (fun κ l => (d.1.getD κ []).getD l 0) (d.2.1.count ·) d.2.2 (fun l p => ?_) k.2.1 k.2.2.1
    k.2.2.2 bad hb
  have e := (hr l).trans (k.1 l l.isLt)
  have hp : p.val < d.2.1.length := by
    have := congrArg List.length e
    rw [List.length_ofFn, List.length_map] at this
    exact this ▸ p.isLt
  have := List.getElem_of_eq e (i := p.val) (by simp)
  simpa [hp] using this

theorem modelled_holds : Modelled := by
  intro p h e he hf
  obtain ⟨d, k⟩ : ∃ d, Checked p.f.val (chain p) d :=
    h.onChain (P := fun _ f c => ∃ d, Checked f c d) (fun x hx a => ⟨_, checked x hx a⟩) fun x hx => ⟨_, wide_checked x hx⟩
  refine ⟨rank_of he (by rw [hf]; exact k), fun l => ⟨row_eq he l, lost_eq he l, fun hb => ?_⟩⟩
  have hl : l.val < (chain p).lines.length := by
    have : e.lines = (chain p).lines.length := by simpa using congrArg List.length he.2.2
    omega
  have pl : e.plus l = ((chain p).row l |>.map (max · 0)).sum := by rw [← row_eq he, List.map_ofFn, List.sum_ofFn]; rfl
  have mi : e.minus l = ((chain p).row l |>.map fun x => max (-x) 0).sum := by rw [← row_eq he, List.map_ofFn, List.sum_ofFn]; rfl
  have pos : 0 ≤ ((chain p).kappas l e.b).1 + 16 ∧ 0 ≤ ((chain p).kappas l e.b).2 := by
    rw [kappas_eq]
    rcases h with h | h
    · obtain ⟨a, b, -⟩ := const_eq p
      have := (by decide +kernel : ∀ x ∈ allRows, ∀ a : Bool, ∀ r < (chainOf x.2.2.1 (1 < x.2.1) a).lines.length, ∀ i < 2,
        let c := chainOf x.2.2.1 (1 < x.2.1) a
        0 ≤ (kap (plusOf c r) (minusOf c r) (c.lost r) x.2.2.2[i]!).1 + 16 ∧ 0 ≤ (kap (plusOf c r) (minusOf c r) (c.lost r) x.2.2.2[i]!).2)
        _ h.mem _ l (h.chain_eq ▸ hl)
      rw [h.chain_eq]
      rcases hb with ⟨-, u⟩ | u <;> rw [u]
      · exact a ▸ this 0 (by omega)
      · exact b ▸ this 1 (by omega)
    · have u : e.b ∈ [18, 19] := by
        have := h.numbers
        have := h.bare.1
        rcases hb with ⟨r, -⟩ | u
        · have := r.digits.1; omega
        · simp; omega
      rw [h.chain_eq] at hl ⊢
      exact (by decide +kernel : ∀ x ∈ wideRows, ∀ r < (wideChain x.2).lines.length, ∀ b ∈ [18, 19], let c := wideChain x.2
        0 ≤ (kap (plusOf c r) (minusOf c r) (c.lost r) b).1 + 16 ∧ 0 ≤ (kap (plusOf c r) (minusOf c r) (c.lost r) b).2) _ h.numbers.1 l hl _ u
  rw [Engine.below, Engine.above, pl, mi, lost_eq he]
  exact ⟨Int.toNat_of_nonneg pos.1, Int.toNat_of_nonneg pos.2⟩

theorem coarseOk_holds : CoarseOk := by
  intro p h x e re f b cuts
  have m := modelled_holds p (.inl h) e re f
  have d := h.digits
  have c := h.coarse x
  have eq (l : Fin e.lines) : (e.below l : ℤ) = (onLine p l).block.1 ∧ (e.above l : ℤ) = (onLine p l).block.2 := by
    have := (m.2 l).2.2 (.inr b)
    rw [this.1, this.2, b]; unfold onLine; simp [x]
  have ln : e.lines = lines p := by have := congrArg List.length re.2.2; simpa [lines] using this
  refine ⟨⟨by omega, m.1, fun l => ?_⟩, eq⟩
  have s := Cores.block_small (.inl h) (r := l) (ln ▸ l.2)
  have := eq l
  have a := abs_lt.1 s.1
  have a' := abs_lt.1 s.2
  simp only [Common.q]
  omega

end Refine.NunatakCores.Proof
