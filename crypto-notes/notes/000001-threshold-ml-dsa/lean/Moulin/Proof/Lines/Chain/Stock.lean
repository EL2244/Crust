import Common.Smoothing.Good.W9182x1193
import Common.Smoothing.Good.W9716x1050
import Moulin.Proof.Lines.Chain.DitherNum
import Moulin.Proof.Lines.Chain.GateMat
import Moulin.Proof.Lines.Chain.SpecLaw
import Moulin.Proof.Lines.Chain.TestedStock
open Common Common.Smoothing Moulin.Proof.Lines.Test Moulin.Proof.Window Moulin.Sampler
noncomputable section
namespace Moulin.Proof.Lines.Stock
open Classical Shared.Games Moulin.Proof.Lines Moulin.Proof.Lines.Chain

@[reducible] def kit : Kit where
  Pub := Unit
  Sec := Block
  dmPub := ⟨fun s => s.toFinite.measurableSet⟩
  m := 4
  src := ⟨fun _ b i => slice b.nonce i, 472433829120, 160⟩
  var_pos := by norm_num
  split_pos := by norm_num
  th := stockTh
  base := id
  win c := (c.stock.wlo, c.stock.whi)
  dith c := (c.stock.d1, c.stock.d2)
  floors | .c32 => (9182, 1193) | .c128 => (9716, 1050)

attribute [local instance] kit

theorem row_eq (cls : Class) : cls.row = cls.stock := by cases cls <;> rfl

theorem fits : Fits := by
  have h (d : ℕ × ℕ) (lift floor : ℕ) (H : 0 < floor ∧ 0 < lift ∧
      4000 * 160 * (floor * P) ^ 2 + 4000 * 472433829120 * (q * lift) ^ 2 ≤ 160 * 160 * 66 ^ 2 * Dither.squares d ∧
      (1 ≤ d.1 ∧ d.2 ≤ w (d.1 + 1)) ∧ (weights d.1 d.2).length ≤ 21) :
      0 < (floor : ℝ) ∧ (floor : ℝ) ^ 2 + gain lift ^ 2 ≤ width d ^ 2 ∧ 1 ≤ d.1 ∧ d.2 ≤ w (d.1 + 1) ∧
        (weights d.1 d.2).length ≤ 21 :=
    let a := Dither.fit_of (v := 472433829120) (s := 160) rfl rfl (d := d) (lift := lift) (floor := floor) H
    ⟨a.floor_pos, a.room, a.chain.1, a.chain.2, a.short⟩
  intro cls
  cases cls
  · exact ⟨h Class.c32.stock.d1 Class.c32.stock.lift1 9182 (by decide +kernel),
      h Class.c32.stock.d2 Class.c32.stock.lift2 1193 (by decide +kernel)⟩
  · exact ⟨h Class.c128.stock.d1 Class.c128.stock.lift1 9716 (by decide +kernel),
      h Class.c128.stock.d2 Class.c128.stock.lift2 1050 (by decide +kernel)⟩

theorem matrices : Matrices := matrices_of fun cls => by
  cases cls
  · exact chance_of_ratio _ _ _ good_9182_1193
  · exact chance_of_ratio _ _ _ good_9716_1050

theorem tested : Tested law21 :=
  tested_stock (hth := ⟨funext fun i => by fin_cases i <;> rfl, rfl⟩) (hv := rfl) row_eq law21
    (by norm_num [law21, NumA.bS64]) (by norm_num [law21, NumA.bS128]) (by simp [law21])
end Moulin.Proof.Lines.Stock
