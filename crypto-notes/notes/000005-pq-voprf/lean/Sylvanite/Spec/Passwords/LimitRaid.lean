import Sylvanite.Spec.Passwords.Front
import Sylvanite.Spec.Passwords.Limit
import Sylvanite.Spec.Passwords.HardenRaid
/-! The web server's ledgers in the hardening games, kept by the adversary from the answers that it sees. -/
namespace Sylvanite.Pw
open Final Limit

variable (shape : Bytes → Option Shape) (r : Rate) (u t₀ t₁ : ℕ)

namespace Raid
variable [Channel]

/-- The open calls with tenant, message and whether they enrol; the tenants of the records; the references of the
service's keys and of the corrupt ones. -/
structure Seen where
  jobs : List (Option (Bytes × Bytes × Bool)) := []
  (made own corrupt : List Bytes := [])

namespace Seen
variable (w : Seen)
def begin (tenant : Bytes) (enrols : Bool) (a : Except Err Bytes) : Seen :=
  { w with jobs := w.jobs ++ [a.toOption.map (tenant, ·, enrols)] }
def finish (j : ℕ) (a : Except Err Unit) : Seen :=
  { w with jobs := w.jobs.set j none
           made := w.made ++ (w.jobs[j]?.join.filter fun x => x.2.2 && a.isOk).toList.map (·.1) }
def note : ∀ q : Op, q.Ans → Seen
  | .key, a => { w with own := w.own ++ a.toList.map (·.2) }
  | .corrupt i, _ => { w with corrupt := w.own[i]?.toList ++ w.corrupt }
  | .enrol c .., a | .rekey c _, a => w.begin c.tenant true a
  | .verify c .., a => w.begin c.tenant false a
  | .again _ i _, a => w.made[i]?.elim w (w.begin · false a)
  | _, _ => w
/-- The adversary may reply to this message. -/
def lets (msg : Bytes) : Bool :=
  let kref := (msg.drop 33).take (msg.getD 32 0).toNat
  (kref ∈ w.corrupt ∨ kref ∉ w.own) ∨ (shape kref).any Channel.lets
end Seen

/-- Without a unit, the service still gets the message, the reply is not read, and the call stays open. -/
def front : Front Op Op.Ans (Timed Op u t₀ t₁) (·.1.Ans) where
  ω := Seen × (Fin u → Limit.Ledger)
  init := ({}, fun _ _ => 0)
  step
    | (.deliver j n, l, now), (w, L) => match w.jobs[j]?.join, reserve r now (L l) 0 with
      | none, _ => pure (.error .malformed, w, L)
      | some x, .error e => (fun a => (a.map (·, .error e), w, L)) <$> Comp.ask (R := Op.Ans) (.send x.1 x.2.1 n)
      | some _, .ok L' => (fun
        | .error e => (.error e, w, L)
        | .ok a => (.ok a, w.finish j a.2, Function.update L l (settle r L' 0 (bad a.2)))) <$>
        Comp.ask (R := Op.Ans) (.deliver j n)
    | (.reply j resp, l, now), (w, L) => match w.jobs[j]?.join.filter (w.lets shape ·.2.1), reserve r now (L l) 0 with
      | none, _ => pure (.error .malformed, w, L)
      | some _, .error e => pure (.error e, w, L)
      | some _, .ok L' => (fun a => (a, w.finish j a, Function.update L l (settle r L' 0 (bad a)))) <$>
        Comp.ask (R := Op.Ans) (.reply j resp)
    | (q, _), (w, L) => (fun a => (a, w.note q a, L)) <$> Comp.ask (R := Op.Ans) q
end Raid

/-- The state says which calls are open. -/
def Harden.rogueFront : Front Harden.Rogue Harden.Rogue.Ans (Timed Harden.Rogue u t₀ t₁) (·.1.Ans) where
  ω := List Bool × (Fin u → Limit.Ledger)
  init := ([], fun _ _ => 0)
  step
    | (.load pk kref, _), w => (·, w) <$> Comp.ask (R := Harden.Rogue.Ans) (.load pk kref)
    | (.finish j resp, l, now), (w, L) => match w.getD j false, reserve r now (L l) 0 with
      | false, _ => pure (.error .malformed, w, L)
      | true, .error e => pure (.error e, w, L)
      | true, .ok L' => (fun a => (a, w.set j false, Function.update L l (settle r L' 0 (bad a)))) <$>
        Comp.ask (R := Harden.Rogue.Ans) (.finish j resp)
    | (.enrol c a pw x, _), (w, L) => (fun a => (a, w ++ [a.isOk], L)) <$> Comp.ask (R := Harden.Rogue.Ans) (.enrol c a pw x)
    | (.verify c a pw x, _), (w, L) => (fun a => (a, w ++ [a.isOk], L)) <$> Comp.ask (R := Harden.Rogue.Ans) (.verify c a pw x)
    | (.rekey c i, _), (w, L) => (fun a => (a, w ++ [a.isOk], L)) <$> Comp.ask (R := Harden.Rogue.Ans) (.rekey c i)

end Sylvanite.Pw
