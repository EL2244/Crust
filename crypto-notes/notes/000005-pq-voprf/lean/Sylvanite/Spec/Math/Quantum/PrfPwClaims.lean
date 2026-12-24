import Sylvanite.Spec.Math.Quantum.PrfPwMain
import Sylvanite.Spec.Final.QClaimsSearch
import Sylvanite.Spec.Math.Quantum.PrfClaims
import Sylvanite.Spec.Math.Final.Secure
/-! `pwPrf` without the test on the law of the password, and the rest of a slim adversary on independent oracles. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf
open Quantum
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000

open Classical in
/-- `pwPrf` without the test on the law of the password. -/
noncomputable def Scheme.pwPlain {Q R Leak} {S : Scheme Q R Leak} {M : Model Q R} (X : S.ClientSim)
    (g : ℕ) (A : M.Adv Pw (Pw.Ans Leak) Bytes) : M.Adv Srv (Srv.Ans Leak) Bool :=
  (fun o => decide (o.2.pw.map Prod.fst = some o.1 ∧ X.mute.guesses o.2.book o.2.stolen ≤ g ∧
    ∀ k ∈ o.2.stolen, k.1 ∉ o.2.book.corrupt)) <$> wrap (blankVictim X) A {}

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}
  {α : Type}

namespace Setting

noncomputable abbrev rest (D : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) : Rest (T.regI M) α :=
  T.sch.slimRest T.lst T.sim (echo T.W T.Good) (T.hat D)

end Setting
end Sylvanite.Final
