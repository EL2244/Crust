import Common.Tools.Prog
open Common

noncomputable section
namespace Shared.Games.Listed
open Classical Finset Function
open scoped ENNReal
set_option linter.unusedSimpArgs false

variable {Q Q' Q'' α β σ : Type} {R' : Q' → Type}

theorem via_digest (h : Bytes → Prog Q' R' Out) (k : PK) (m : Bytes) :
    (digest (call : Bytes → P Out) k m).via h = digest h k m := by
  simp only [digest, via_bind, via_call, via_pure]
theorem via_verify (h : Bytes → Prog Q' R' Out) (k : PK) (m : Bytes) (sg : Sig) :
    (verify (call : Bytes → P Out) k m sg).via h = verify h k m sg := by
  simp only [verify, recompute, via_bind, via_digest, via_call, via_pure]

end Shared.Games.Listed
