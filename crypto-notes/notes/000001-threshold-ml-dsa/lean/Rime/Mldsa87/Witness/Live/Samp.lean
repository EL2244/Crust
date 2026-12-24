import Rime.Mldsa87.Proof.Figures.NumSpec
import Rime.Mldsa87.Witness.Live.SampBase
namespace Rime.Mldsa87.Live
open Rime.Lemmas.Sampler (ladder)
set_option maxRecDepth 100000
abbrev Width := (ℕ × ℕ) × ℕ × ℕ
abbrev _root_.Rime.Mldsa87.Row.vp1 (ρ : Row) := ρ.dist.v₁
abbrev _root_.Rime.Mldsa87.Row.vp2 (ρ : Row) := ρ.dist.v₂
def pieceWidth (ρ : Row) : Width := ((ρ.vp1, 256), ρ.vp2, 256)
def coreWidth (ρ : Row) : Width := ((32 * ρ.V, 1), ρ.V, 1)
def freeWidth (ρ : Row) : Width := ((ρ.vx1, 1), ρ.vx2, 1)
def columnWidth (ρ : Row) : Width := ((ρ.vc1, 1), ρ.vc2, 1)
def slotWidth (ρ : Row) (j : ℕ) : Width := (((ρ.width j).1, 1), (ρ.width j).2, 1)
def rowAt (i : Fin 2) : Row := (Num.table[i.val]'(i.2.trans_le (by decide))).row
abbrev Zeroed (v : Width) : Prop := ∃ X, gaussianSample v.1 v.2 X = some 0
theorem zeroed (v : Width) (h₁ : Rime.Live.Even v.1 (ladder v.1.1 v.1.2)) (h₂ : Rime.Live.Even v.2 (ladder v.2.1 v.2.2))
    (h : Flat (ladder v.1.1 v.1.2) (ladder v.2.1 v.2.2)) : Zeroed v := ⟨_, samp_of _ _ _ _ h₁ h₂ h⟩
theorem zero₁ : Zeroed (pieceWidth (rowAt 0)) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₂ : Zeroed (coreWidth (rowAt 0)) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₃ : Zeroed (freeWidth (rowAt 0)) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₄ : Zeroed (columnWidth (rowAt 0)) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₅ : Zeroed (pieceWidth (rowAt 1)) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₆ : Zeroed (coreWidth (rowAt 1)) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₇ : Zeroed (freeWidth (rowAt 1)) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero₈ : Zeroed (columnWidth (rowAt 1)) :=
  zeroed _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def widths : List Width := [pieceWidth (rowAt 0), coreWidth (rowAt 0), freeWidth (rowAt 0), columnWidth (rowAt 0),
  pieceWidth (rowAt 1), coreWidth (rowAt 1), freeWidth (rowAt 1), columnWidth (rowAt 1)]
theorem samp_zero : ∀ v ∈ widths, ∃ X, gaussianSample v.1 v.2 X = some 0 := by
  simp only [widths, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨zero₁, zero₂, zero₃, zero₄, zero₅, zero₆, zero₇, zero₈⟩
theorem piece_mem : ∀ e ∈ Num.table, e ∈ Num.table.take 2 ∨ e.row.n = e.row.t → pieceWidth e.row ∈ widths := by
  have : ∀ e ∈ Num.table, e.row.n ≤ 3 ∧ e.row.t = 2 ∨ e.row.n = e.row.t → pieceWidth e.row ∈ widths := by decide +kernel
  have two : ∀ e ∈ Num.table.take 2, e.row.n ≤ 3 ∧ e.row.t = 2 := by decide +kernel
  exact fun e he h => this e he (h.imp_left (two e))
theorem gauss_rows : ∀ e ∈ Num.table, 0 < e.row.dist.v₁ := by decide +kernel
theorem slot_mem {e : Num.Sheet} (h : e ∈ Num.table.take 2) (j : ℕ) : slotWidth e.row j ∈ widths := by
  have : ∀ e ∈ Num.table.take 2, ((32 * e.row.V, 1), e.row.V, 1) ∈ widths ∧ ((e.row.vx1, 1), e.row.vx2, 1) ∈ widths ∧
      ((e.row.vc1, 1), e.row.vc2, 1) ∈ widths := by decide +kernel
  obtain ⟨a, b, c⟩ := this e h
  unfold slotWidth Row.width; split_ifs; exacts [a, b, c]
theorem first_rows : ∀ e ∈ Num.table.take 2, (∀ j : Fin 64, e.row.lnMZ.testBit j → (0 : ℤ) < (powers e.row.Z 64 192).getD j 0) ∧
    0 < e.row.off ∧ 1309 ≤ e.row.filt ∧ 1 ≤ e.row.t ∧ e.row.t ≤ e.row.n ∧ e.row.n ≤ 99 := by decide +kernel
end Rime.Mldsa87.Live
