import Common.Hops.Proof.Basic
import Common.Tools.Prog
noncomputable section
namespace Rime.Estimates.Keygen.Shape
open Classical Function Common
variable {Q α β ι : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ}
def Few (c : Q → Bool) (n : ℕ) (p : OptionT (Prog Q R) α) : Prop := Law.Calls c p.run n
variable {p q : OptionT (Prog Q R) α}
theorem calls_map {p : Prog Q R α} {g : α → β} (h : Law.Calls c p n) : Law.Calls c (g <$> p) n := Hop.calls_add (m := 0) h fun _ => trivial

end Rime.Estimates.Keygen.Shape
