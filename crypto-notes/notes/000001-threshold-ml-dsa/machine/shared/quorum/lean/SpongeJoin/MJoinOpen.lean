import MoulinBinary.JoinOpen
import SpongeJoin.JRelDef
/-! What depends on ML-KEM or on the pad in MoulinBinary/JoinOpen, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Threshold.Moulin.On
open Skel Lang Processor
variable [Kit]

theorem refines_opened0 {code : Entry → Lang.Proc} {room Rep} (h : Refines code room Rep) : Refines (fun e => opened (code e)) room Rep where
  make O coins n hc := by have k := h.make O coins n hc; rw [← marks_opened] at k; exact k
  start W g O o t n d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 := by
    have k := h.start W g O o t n d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [← marks_opened] at k; exact k
  call W g O o t n e he inp msg s h1 h2 := by have k := h.call W g O o t n e he inp msg s h1 h2; rw [← marks_opened] at k; exact k
  hear W O o g t d i x inp h1 h2 h3 h4 := by have k := h.hear W O o g t d i x inp h1 h2 h3 h4; rw [← marks_opened] at k; exact k
  checked e := by
    obtain ⟨a, b, c⟩ := h.checked e
    exact ⟨by simpa [Lang.Proc.entryChecked, Lang.Proc.checked, opened, showLens, Stmt.ok, Expr.pub, Expr.ok, Expr.hi] using a,
      by simpa [opened, showLens, noPatch] using b, c⟩
  cost e := by simpa [Lang.Proc.cost, opened, showLens, Lang.cost] using h.cost e
end Threshold.Moulin.Ora
