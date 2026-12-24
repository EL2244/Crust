import Gyre.Async.Statement.Game.Values
open Common

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical

variable {L : Type} [Field L] [Algebra Fq L] (k : Key)

theorem good_lengths₂ {c : Ctx Fq (V L) ℕ} (hG : c.Good) (n : Sid ℕ (V L) → List Shape → ℕ)
    (n' : Sid ℕ (V L) → Shape → Step → ℕ) (n'' : Sid ℕ (V L) → List Shape → Step → ℕ)
    (hn : ∀ s i prev N ro x, (c.masked s i prev N ro x).length = n s prev)
    (hn' : ∀ s η pub st j dg u x, (c.chkMasked s η pub st j dg u x).length = n' s η st)
    (hn'' : ∀ s ys pub st j hs ts x, (c.mulMasked s ys pub st j hs ts x).length = n'' s ys st) :
    Ctx.Good { c with
      forms := fun s i prev N ro ms e => if ms.length = n s prev then c.forms s i prev N ro ms e
        else ⟨0, if e = 2 then 1 else 0⟩
      chkForms := fun s η pub st j pf e => if pf.masked.length = n' s η st then c.chkForms s η pub st j pf e
        else ⟨0, if e = 2 then 1 else 0⟩
      mulForms := fun s ys pub st j pf e => if pf.masked.length = n'' s ys st then c.mulForms s ys pub st j pf e
        else ⟨0, if e = 2 then 1 else 0⟩ } :=
  { hG with
    complete := fun s i prev N ro x h => by simpa only [hn, if_true] using hG.complete s i prev N ro x h
    forms_dealt := fun s i prev N ro ms e x y h => by
      by_cases hl : ms.length = n s prev
      · simpa only [hl, if_true] using hG.forms_dealt s i prev N ro ms e x y h
      · simp only [hl, if_false]
        rfl
    chkComplete := fun s η pub j' j dg x hm hp => by
      have := hG.chkComplete s η pub j' j dg x hm hp
      simp only [Ctx.chkEnds, Ctx.mkCheck, hp, if_true, hn'] at this ⊢
      exact this
    mulComplete := fun s ys pub k j x salts hm => by
      have := hG.mulComplete s ys pub k j x salts hm
      simp only [Ctx.endVals, Ctx.mkProof, hn'', if_true] at this ⊢
      exact this }

end Gyre.Async.Base
