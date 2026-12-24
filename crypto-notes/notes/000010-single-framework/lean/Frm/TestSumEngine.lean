import Frm.TestProg
import Frm.GatServe
import Frm.GatEx
/-! Tests of the conditions on weights for sums and products. -/
namespace Frm.Test.SumEngine
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Sum Frm.Lss

/-- Party i of committee i / 10 holds the value at its last digit t of the line x + ρ t. The visible part fixes the row of digit 3. -/
def line : Par Nat Nat Rat := ⟨(· / 10), fun i => [i % 10], fun _ _ => 1, fun _ k _ => k, fun _ => 1, fun _ _ => -1 / 3⟩
/-- The weights a, b and c for the digits 1, 2 and 3. -/
def wt (a b c : Rat) (p : Nat × Nat) : Rat := if p.2 = 1 then a else if p.2 = 2 then b else c
abbrev Rq := GReq Nat Nat Rat Rat
def rq (l : Nat) (W : List Nat := [1, 2, 3]) (G : List Nat := [1, 2]) (gate : Bool := false) : Rq := ⟨⟨l, W, G, fun v => v 1 + 100 * v 2⟩, [], gate⟩

/-- Sums need plain requests, sets without repeats in one committee and weights that recover the value. -/
theorem sumSets_sides :
    let S (a b c : Rat) (x : Rq) := SumSets line (fun _ => wt a b c) (· = x)
    S 2 (-1) 0 (rq 0 [1, 2]) ∧ ¬ S 2 (-1) 0 (rq 0 [1, 2] (gate := true)) ∧ ¬ S 1 (-1) 0 (rq 0 [1, 1, 2]) ∧ ¬ S 2 (-1) 0 (rq 0 [1, 12]) ∧
      ¬ S 1 0 0 (rq 0 [1, 2]) ∧ SumSets line (fun _ => wt 0 0 0) (fun _ : Rq => False) := by
  simp +decide [SumSets, Par.Recovers, line, rq, allRows, ksum, wt]
  decide +kernel

/-- Products need weights that recover values and cancel all products of two coins, and constants that are their own shares. -/
theorem mult_sides :
    let B := [(1, 1), (2, 2), (3, 3)]
    let two (m : Nat → Nat → Rat) : Par Nat Nat Rat := { line with dim := fun _ => 2, mat := fun _ => m }
    Mult line 0 B (wt 3 (-3) 1) ∧ ¬ Mult line 0 B (wt 2 (-1) 0) ∧ ¬ Mult line 0 B (wt 6 (-6) 2) ∧ ¬ Mult line 0 B (wt (4 / 3) (-1 / 3) 0) ∧
      ¬ Mult { line with one := fun _ k => if k = 4 then 2 else 1 } 0 B (wt 3 (-3) 1) ∧
      Mult { line with mat := fun _ k j => if j = 0 then k else k * k } 0 B (wt 3 (-3) 1) ∧
      ¬ Mult (two fun k j => if j = 0 then 0 else k) 0 B (wt 2 (-1) 0) ∧
      ¬ Mult (two fun k j => if k = 0 then 0 else if k = 4 ∨ k = j + 1 then -1 else 1) 0 [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)] (wt (-1) (-1) 1) := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel⟩, fun _ => rfl, fun j j' a b => ?_⟩, fun h => absurd (h.2.2 0 0 Nat.one_pos Nat.one_pos) (by decide +kernel),
    fun h => absurd h.1.1 (by decide +kernel), fun h => absurd (h.1.2 0 Nat.one_pos) (by decide +kernel), fun h => absurd (h.2.1 4) (by decide +kernel),
    ⟨⟨by decide +kernel, by decide +kernel⟩, fun _ => rfl, fun j j' a b => ?_⟩, fun h => absurd (h.2.2 1 1 Nat.one_lt_two Nat.one_lt_two) (by decide +kernel),
    fun h => absurd (h.2.2 0 1 Nat.two_pos Nat.one_lt_two) (by decide +kernel)⟩ <;>
    rw [show j = 0 from Nat.lt_one_iff.1 a, show j' = 0 from Nat.lt_one_iff.1 b] <;> decide +kernel

/-- Sets for products have no repeats, lie in one committee and have such weights. -/
theorem multSets_sides :
    let S (a b c : Rat) (x : Rq) := MultSets line (fun _ => wt a b c) (· = x)
    S 3 (-3) 1 (rq 0) ∧ ¬ S 3 (-3) (1 / 2) (rq 0 [1, 2, 3, 3]) ∧ ¬ S 3 (-3) 1 (rq 0 [1, 2, 13]) ∧ ¬ S 2 (-1) 0 (rq 0) := by
  simp +decide [MultSets, Mult, Par.Recovers, line, rq, allRows, ksum, wt]
  decide +kernel

/-- The chosen weights are the only ones for two parties, or three for products, and 0 for sets that have none. -/
theorem chosen : (coOf line [1, 2] (1, 1) = 2 ∧ coOf line [1] (1, 1) = 0 ∧ coOf line [1, 12] (1, 1) = 0) ∧
    coM line [1, 2, 3] (1, 1) = 3 ∧ coM line [1, 2] (1, 1) = 0 ∧ coM line [1, 2, 13] (1, 1) = 0 := by
  have a : ∃ a c, (∀ j ∈ [1, 2], line.com j = c) ∧ line.Recovers c (allRows line [1, 2]) a := (sumSets_sides.1 _ rfl).2.2.elim fun c h => ⟨_, c, h⟩
  have b : ∃ a c, (∀ j ∈ [1, 2, 3], line.com j = c) ∧ Mult line c (allRows line [1, 2, 3]) a := (multSets_sides.1 _ rfl).2.elim fun c h => ⟨_, c, h⟩
  have ha := Classical.choose_spec a
  have hb := Classical.choose_spec b
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [coOf, dif_pos a]; generalize Classical.choose a = w at ha; simp [Par.Recovers, line, allRows, ksum] at ha; grind
  · rw [coOf, dif_neg]; simp [Par.Recovers, line, allRows, ksum]; grind
  · rw [coOf, dif_neg]; simp [line]
  · rw [coM, dif_pos b]; generalize Classical.choose b = w at hb; simp [Mult, Par.Recovers, line, allRows, ksum] at hb; grind
  · rw [coM, dif_neg]; simp [Mult, Par.Recovers, line, allRows, ksum]; grind
  · rw [coM, dif_neg]; simp [line]

end Frm.Test.SumEngine
