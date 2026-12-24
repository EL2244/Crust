import Rime.Estimates.Repair.Proof.Forgery.SessA
import Rime.Estimates.Repair.Proof.Forgery.SessB
namespace Rime.Estimates.Repair.Model.Plan
theorem request_of (r : Room) (lg : Logged) : Request := fun ρ W g k u m y => by
  have r := r ρ W g k u
  cases y with
  | offer => exact Sess.offer lg r.1 (fun l l' gid e => (r.2.2 l l' gid e).1) m
  | commit hd salt =>
    exact Sess.commit lg r.1 (fun l l' gid e => (r.2.2 l l' gid e).1) (fun l l' gid e => (r.2.2 l l' gid e).2.1) m hd salt
  | reveal hd S cms sum ctx msg => exact Sess.reveal lg r.1 (fun l l' gid e => (r.2.2 l l' gid e).2.2) m hd S cms sum ctx msg
  | sign hd sd => exact Sess.sign lg m hd sd
  | answer hd want => exact Sess.respond lg m hd want
end Rime.Estimates.Repair.Model.Plan
