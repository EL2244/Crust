import Sylvanite.Spec.Uc.Functionality
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-! A simulator moved from one ideal world to another. -/
namespace Sylvanite.Final.Uc
open Model _root_.Sylvanite.Comp
variable {Q O Leak α : Type} {R : Q → Type} {M : Model Q R} {W W' : World Q R O}
/-- `up` carries the calls of a simulator from `W` to `W'`, and `down` carries programs back. -/
structure Carry (W W' : World Q R O) where
  up : ∀ q : (W.M.E ⊕ (Q ⊕ Point)) ⊕ Triple, W'.M.Adv Triple (fun _ => Option O)
    (SumR (SumR W.M.RE (SumR R fun _ => O)) (fun _ => Option O) q)
  down : ∀ q : W'.M.E ⊕ (Q ⊕ Point), W.M.Prog (SumR W'.M.RE (SumR R fun _ => O) q)
  bytes : W'.bytes = W.bytes
  hash : ∀ q, (Uc.hash (W := W') q).subst down = Uc.hash q
  read : ∀ p, (Uc.read (W := W') p).subst down = Uc.read p
  access : ∀ x f, ((up x).sim access f).subst down = access x f
  run : ∀ {α : Type} (c : W'.M.Prog α), W'.M.run c = W.M.run (c.subst down)

variable (C : Carry W W') (X : Simulator M W Leak)

abbrev Carry.sim : Simulator M W' Leak where
  σ := X.σ
  init := X.init
  step q s := (X.step q s).subst C.up

end Sylvanite.Final.Uc
