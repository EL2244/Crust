import Refine.Nilas.Statement.Raw
import Refine.Nilas.Witness.Stock
import Refine.Nilas.Proof.Stock.Top
/-! # The premises of the game on bytes can be met -/
noncomputable section
namespace Refine.Nilas.Raw
open Common Fips204 Fips204.Derived
open Refine.Nilas.Code

/-- With FIPS 204 as the identity scheme, calls exist that obey the laws of the game and run on each value of the bytes. -/
def Lives : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout), Y.K.Standard G Λ (Mldsa.par Y.ids) →
  ∃ (S : Stock Y G Λ) (C : Calls Y), C.toOutside = S.toOutside ∧ Open C.toOutside
theorem lives : Lives := fun Y G Λ hK => by
  have : ∃ S : Stock Y G Λ, Open S.toOutside := by
    refine ⟨⟨outsideWith _ (fun g a => standardAnswers (xofOf (Λ.long fun x => g (.h x)) (setG G a)))
      (fun g a x hx => out_long _ (setG G a) hx) (fun g a => ?_) (fun g a => standard_short _ g a _), setG G, setAt_setG G,
      fun g a => standard_is _ g a _⟩, fun g a _ =>
        ⟨Witness.calls_run _ (standard_short _ g a _), fun _ _ => Witness.calls_run _ (standard_short _ g a _)⟩⟩
    obtain ⟨A, hA, e⟩ := (setAt_setG G a).1
    show matrixOf (setG G a) _ _ = _
    rw [matrixOf, Option.mem_def.1 hA]; exact e
  obtain ⟨S, o⟩ := this
  obtain ⟨C, hC, -⟩ := stockCalls _ G Λ S hK
  exact ⟨S, C, hC, hC ▸ o⟩
end Refine.Nilas.Raw
