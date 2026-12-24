import Sylvanite.Proof.Math.Protocol.PoprfStep
import Sylvanite.Proof.Math.Oracle.Bets
import Sylvanite.Proof.Math.Protocol.Bytes.KidClient
/-!
Lemmas for watching honest sessions: programs lifted from the client-proof and key-proof oracles keep their query
bounds.
-/
open PMF ENNReal
namespace Sylvanite.Suite
open Privacy Poprf
open Sylvanite.Comp hiding pure
variable {S : Suite} {α : Type}

namespace Watch

theorem qb_cl {c : Comp S.cl.Q S.cl.R α} {n} (h : c.QBound n) : (liftCl c).QBound n :=
  Cost.subst (fun _ => Cost.ask _) h
theorem qb_pk {c : Comp S.pk.Q S.pk.R α} {n} (h : c.QBound n) : (liftPk c).QBound n :=
  Cost.subst (fun _ => Cost.ask _) h

end Watch
end Sylvanite.Suite
