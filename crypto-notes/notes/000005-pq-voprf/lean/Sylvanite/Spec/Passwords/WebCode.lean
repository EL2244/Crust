import Sylvanite.Gen.Pw.Porter
import Sylvanite.Spec.Passwords.Web
import Sylvanite.Spec.Passwords.Ind
import Sylvanite.Spec.Code.Pw.HardenPlay
import Sylvanite.Spec.Code.Pw.Faults
/-! The host of Spec/Passwords/Web on machine values. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.WebPlay
open Sylvanite.Pw Sylvanite.Pw.Web Harden HardenPlay Ind

variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)

/-- The host `I`, whose generator and Argon2id fail where the list says so. -/
def flaky : host.Host (η × List Bool) K St SK where
  rand h n := if h.2.headD false then .ok (.Err .Host, h.1, h.2.tail) else do
    let (r, h') ← I.rand h.1 n; .ok (r, h', h.2.tail)
  hard h c s y := if h.2.headD false then .ok (.Err .Host, h.1, h.2.tail) else do
    let (r, h') ← I.hard h.1 c s y; .ok (r, h', h.2.tail)
  shape h kref := I.shape h.1 kref
  blind h k t x := do let (r, h') ← I.blind h.1 k t x; .ok (r, h', h.2)
  finalize h st b := do let (r, h') ← I.finalize h.1 st b; .ok (r, h', h.2)
  evaluate h k t b := do let (r, h') ← I.evaluate h.1 k t b; .ok (r, h', h.2)

/-- The results to come, and the numbers written. -/
def ledger : limit.Ledger (List (Option U64) × List U64) where
  read t _ := .ok (okOr t.1.head?.join, t.1.tail, t.2)
  write t _ x := .ok (doneOr t.1.head?.join.isSome, t.1.tail, t.2 ++ [x])

structure Shelf where
  (get swap : Luck)
  records : Bytes → Option Buf
  stored : Bool := false

def shelf : porter.Records Shelf where
  get s a := .ok (match s.get with
    | .works => .Ok (s.records (sV a))
    | .fails => .Err .Host
    | .odd => .Ok ((s.records (sV a)).map fun _ => .new U8), s)
  swap s a old new := .ok <|
    if s.swap = .fails then (.Err .Host, s) else if (s.records (sV a)).map bV ≠ old.map bV then (.Err .Conflict, s) else
    (doneOr (s.swap = .works), { s with records := Function.update s.records (sV a) (some ⟨new⟩), stored := true })

def errC : Why → fail.Error
  | none => .Host
  | some .malformed => .Malformed | some .denied => .Denied | some (.limited s) => .Limited (u64 s)
  | some .unknownKey => .UnknownKey | some .conflict => .Conflict
  | some .badServer => .BadServer | some .oprf => .Oprf

def answerC : Except Why Bytes → Res Buf
  | .ok r => .Ok (buf r)
  | .error e => .Err (errC e)

abbrev Lim := limit.Limit (List (Option U64) × List U64)

def okDesk (d : Desk) : Prop :=
  d.rate.burst < 2 ^ 64 ∧ d.rate.every < 2 ^ 64 ∧ d.now < 2 ^ 64 ∧ ∀ x, some x ∈ d.ledger → x < 2 ^ 64

end Sylvanite.Impl.Pw.WebPlay
