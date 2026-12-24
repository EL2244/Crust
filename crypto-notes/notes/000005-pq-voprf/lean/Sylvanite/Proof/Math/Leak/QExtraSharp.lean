import Sylvanite.Spec.Final.QClaimsSharp
import Sylvanite.Proof.Math.Leak.QExtraMain
/-!
Lemma for carrying the claims with separate counts over to `S.addLeak E`: the servers game of `S.addLeak E` against
`A` is that of `S` against `toldFirst E A`.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Tell Quantum
variable {Z : Suite} [Nonempty (Fin Z.P.m)] {Leak Leak' : Type}
  {E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')} {c : ℕ} (hE : Completes E c)
  {S : Scheme Bytes (RB Bytes Block) Leak} {k : Numbers} {r : Count → ℕ} {good} {M : Reg Bytes}
include hE

theorem Completes.servers_first (A : (Qrom M).Adv Srv (Srv.Ans Leak') Bool) :
    ((S.addLeak E).play good (Qrom M)).servers A = (S.play good (Qrom M)).servers (toldFirst E A) :=
  congrArg (fun p : PMF Bool => p true)
    (real_toldFirst (S := S) (M := Qrom M) (qpointwise M) (fun H _ => hE.det H) A)

end Sylvanite.Final
