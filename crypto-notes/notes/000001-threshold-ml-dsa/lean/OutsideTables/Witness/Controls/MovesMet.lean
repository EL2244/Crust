import OutsideTables.Witness.Controls.MovesRows
import OutsideTables.Witness.Rings
import MoulinTables.Witness.Steady
import MoulinTables.Proof.Honest.Point

/-! # The premises of the controls on moves can be met -/
noncomputable section
namespace OutsideTables.Wire.Controls
open Common Common.KeyOnly SeedEngine Function Classical
open Finset hiding image
open MoulinTables (Name Item KeyTest Plus Fp firstRank prime)
open MoulinCores (bits)
open OutsideTables.Witness (row row_ok)

/-- Ten helpers with three corrupt, five and six makers, and 17 of 25 holders. -/
abbrev ten : Profile := row 9 3 25 17 5 6 16
theorem shifted {ι : Type} [Nonempty ι] {m : ℕ} (v : ι → Fin (m + 1) → ZMod 2) : v ≠ fun t => v t + 1 := fun h => by
  simpa using congrFun (congrFun h (Classical.arbitrary ι)) 0

theorem wide_zero : ∀ a : Fin 10, a ∈ MoulinTables.Witness.turned 9 5 0 ↔ a.val < 5 := by decide
theorem narrow_zero : ∀ a : Fin 10, a ∈ MoulinTables.Witness.turned 9 6 0 ↔ a.val < 6 := by decide
theorem keeper_zero : ∀ t : Fin 4, Fin.ofNat 10 t + Fin.ofNat 10 0 ≠ 4 := by decide

attribute [local irreducible] firstRank sampleInBall w1Encode take in
/-- Witness: beside ten helpers with three corrupt and 17 of 25 holders with 15 corrupt, rings at the fields of proofs/outside-tables.md, a stock key that passes its test, fixed oracles
and written states, which are not shown to come from a run, meet the premises of the controls on moves. The sides with `T` corrupt holders or with corrupt keepers
at all places are not covered. -/
theorem moves_met : ∃ (R : Rings ten) (C : Finset ten.Helper) (Cs S : Finset ten.Holder) (key : Key) (H : Bytes → Out) (g : (z : Table R) → z.Val),
    #Cs = 15 ∧ Fintype.card R.K = 2 ^ 256 ∧ Fintype.card R.L = prime ^ 4 ∧ Fintype.card R.Tok = prime ^ 6 ∧
    Fine C C Cs R (bits 256) (1 / prime ^ 4) ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ #S = ten.T ∧ Cs ⊆ S ∧ (∃ j ∈ S \ Cs, ∃ i, i ∈ (S \ Cs).erase j) ∧
    (∃ a ∈ ten.wide 0 \ C, (¬ ∃ t, ten.keeper (.attempt 0) t = a) ∧ ∃ l, l ∈ (ten.wide 0 \ C).erase a) ∧
    (∃ a ∈ ten.narrow 0 \ C, a ∉ ten.wide 0 ∧ ∃ l, l ∈ (ten.narrow 0 \ C).erase a) ∧
    (∃ (W : Desk R) (V : Vault ten) (j : ten.Holder) (o : Open ten) (e : Seeds ten) (y : Plus) (π : Pick), W.book.key = some key.pub ∧ W.book.lists j 0 = some o ∧
      o.seeds = none ∧ o.picks = [] ∧ o.list.positions ≠ [] ∧ V.shifts (e, o.list, 0) = some y ∧ pickOn H key.pub o.list 0 y = some π ∧
      opened g 0 e ≠ o.list.sealed) ∧
    (∃ (W : Desk R) (j : ten.Holder) (o : Open ten) (π : Pick) (v : Fp) (κ : ten.Place → R.K), Between W key.pub j 0 0 o π v ∧
      shows g (o.list.at 0).attempt false κ ≠ keptAt W.book j (o.list.at 0).attempt false) ∧
    ∃ (W : Desk R) (j : ten.Holder) (a : ten.Helper) (x : Order ten), 0 ∈ W.book.live j ∧ Passed C W key.pub a 0 x ∧ (a, 0) ∈ W.handed ∧ 0 < x.attempts := by
  obtain ⟨R, -, cK, cL, cT, hR⟩ := Witness.rings_exist ten 3 (by decide) (by decide)
  obtain ⟨H, key, m, -, -, c, hs, hk, -, -, -, hc, -⟩ := MoulinTables.Witness.steady_met
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 17) (by simp)
  obtain ⟨Cs, sub, h15⟩ := exists_subset_card_eq (s := S) (n := 15) (by omega)
  obtain ⟨j, i, hj, hi, ne⟩ := one_lt_card_iff.1 (show 1 < #(S \ Cs) by rw [card_sdiff_of_subset sub]; omega)
  let g : (z : Table R) → z.Val := fun z => z.law.support_nonempty.some
  let C : Finset (Fin 10) := {0, 1, 2}
  have out : ∀ a : Fin 10, 3 ≤ a.val → a ∉ C := by decide
  let l : Listing ten := ⟨S, m, 0, fun t => opened g 0 0 t + 1, [⟨0, 0, 0⟩, ⟨1, 0, 1⟩]⟩
  have pick : ∃ π, pickOn H key.pub l 0 0 = some π := by
    have e (w) : sampleInBall (H (take 48 (H (muOf H key.pub.pk l.msg ++ w1Encode w)))) = c := hc.2 w
    simp only [pickOn, e, MoulinTables.Honest.firstRank_zero (c := fun _ => c) hc.1]
    exact ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ := pick
  refine ⟨R, C, Cs, S, key, H, g, h15, cK, cL, cT, ⟨row_ok (by decide) (by decide) (by decide) (by decide), hR, Subset.rfl, rfl, h15.trans_lt (by decide)⟩, hs, hk, hS, sub,
    ⟨j, hj, i, mem_erase.2 ⟨ne.symm, hi⟩⟩, ⟨(4 : Fin 10), mem_sdiff.2 ⟨(wide_zero 4).2 (by decide), out 4 (by decide)⟩,
      fun ⟨t, e⟩ => keeper_zero t e, (3 : Fin 10), mem_erase.2 ⟨(by decide : (3 : Fin 10) ≠ 4), mem_sdiff.2 ⟨(wide_zero 3).2 (by decide), out 3 (by decide)⟩⟩⟩,
    ⟨(5 : Fin 10), mem_sdiff.2 ⟨(narrow_zero 5).2 (by decide), out 5 (by decide)⟩, fun e => absurd ((wide_zero 5).1 e) (by decide), (3 : Fin 10),
      mem_erase.2 ⟨(by decide : (3 : Fin 10) ≠ 5), mem_sdiff.2 ⟨(narrow_zero 3).2 (by decide), out 3 (by decide)⟩⟩⟩,
    ⟨{ book := { key := some key.pub, lists _ _ := some { list := l } } }, { shifts _ := some 0 }, j, { list := l }, 0, 0, π, rfl, rfl, rfl, rfl, by simp [l], rfl, hπ,
      shifted _⟩,
    ⟨{ book := { key := some key.pub, kept _ _ := (fun _ t b => shows g 0 b 0 t + 1, 0)
                 lists _ _ := some { list := l, picks := [π, π], told _ := some 0, answered := {0} } } }, j, _, π, 0, 0,
      ⟨rfl, rfl, rfl, id, rfl, rfl, by simp⟩, shifted _⟩,
    { book := { key := some key.pub, made := Set.univ, committed := Set.univ, orders _ := some ⟨S, 1, 1, 1, 0⟩, live _ := Set.univ }, handed := Set.univ },
    j, (3 : Fin 10), ⟨S, 1, 1, 1, 0⟩, trivial, ⟨rfl, rfl, out 3 le_rfl, ⟨hS, (by decide : 1 ≤ 16), (by decide : 1 ≤ 16), (by decide : 1 ≤ 16)⟩, fun _ _ _ => trivial, fun _ _ => trivial⟩, trivial,
    one_pos⟩

end OutsideTables.Wire.Controls
