import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common.Hop
noncomputable section
namespace Shared.Gauss.Core
open Classical Finset Function Common
variable {α : Type} {c : Bytes → Bool}
section Hash
variable {Q : Type} {R : Q → Type} {c : Q → Bool} {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1)
include h
theorem calls_recompute (k m y) : Law.Calls c (recompute H k m y) 3 :=
  calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (h _) fun _ => calls_add (m := 0) (h _) fun _ => trivial)
    fun _ => calls_add (m := 0) (h _) fun _ => trivial
end Hash
theorem calls_through {Q' : Type} {R' : Q' → Type} {p : P α} {n : ℕ} (r : Bytes → Prog Q' R' Out)
    (hr : ∀ y, Law.Calls (fun _ => true) (r y) 1) (h : Law.Calls (fun _ => true) p n) : Law.Calls (fun _ => true) (p.via r) n :=
  Law.calls_mono (calls_via (k := 1) h hr) (by omega)
end Shared.Gauss.Core
