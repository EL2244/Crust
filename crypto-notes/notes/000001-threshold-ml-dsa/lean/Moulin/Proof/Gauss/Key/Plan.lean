import Common.Layer
import Moulin.Proof.Gauss.Key.Box
noncomputable section
namespace Shared.Gauss.Keygen
open Classical Finset Function Common
variable {G : Setting} {T : Signer G}
def Barred (i : Seat G) {P : Type} : Ask G P → Bool
  | .own (.id ..) | .pair _ (.id ..) => true | .pair j _ => ¬ G.pairs ∨ j = i | _ => false
structure Fit (T : Signer G) (C' : Part G) (ld : Seat G) (w : ℕ) : Prop where
  (pos : 1 ≤ G.t) (le : G.t ≤ G.n) (honest : Honest G.W.h) (sub : G.W.C ⊆ C'.1) (lead : lead C' = some ld)
  (small : G.W.Ni ≤ 2 ^ 256)
  (count : ∀ x, Countable (T.A x))
  (sound : ∀ x c m rnd s, G.W.L.sign (G.W.L.gen x).2 c m rnd = some s → G.W.L.verify (G.W.L.gen x).1 c m s)
  (work : ∀ g a r x l, Law.Calls (fun _ => true) (T.step g a r x l) w ∧ Law.Calls (Barred a.i) (T.step g a r x l) 0)
def width (G : Setting) : ℕ := max 2 (#G.W.C + 1)

abbrev Bottom (T : Signer G) := Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output

end Shared.Gauss.Keygen
