import Sylvanite.Spec.Passwords.HardenGame
/-! The calls of an adversary that steals records in the game of password hardening, their answers, and the state. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final

variable {K SK : Type}
/-- The adversary's calls. The web server talks to the service over an authentic channel, in view. A new record is
stolen at once, or never. -/
inductive Thief
  /-- The service makes a key and the web server validates it. -/
  | key
  | corrupt (i : ℕ)
  /-- Draws the password. Only the first call counts. -/
  | draw (D : PMF Bytes)
  /-- Any message to the service, as any tenant. -/
  | send (tenant msg : Bytes) (net : Net)
  /-- The web server sets the password with the data key `s_b`. -/
  | enrol (c : Cfg) (account s₀ s₁ : Bytes) (stolen : Bool) (net : Net)
  /-- The web server checks the password against any record. -/
  | verify (c : Cfg) (account : Bytes) (record : Option Bytes) (net : Net)
  /-- The web server moves a record that has opened. -/
  | rekey (c : Cfg) (i : ℕ) (stolen : Bool) (net : Net)
  /-- A check against the record number `i` that the web server made, under that record's tenant and account. -/
  | again (c : Cfg) (i : ℕ) (net : Net)

/-- The message, the reply, and the web server's result. -/
abbrev Seen (α : Type) := Except Err (Bytes × Except Err (Bytes × Except Err α))

abbrev Thief.Ans : Thief → Type
  | .key => Option (Bytes × Bytes)
  | .corrupt _ => Option Bytes
  | .draw _ => Unit
  | .send .. => Except Err Bytes
  | .enrol .. => Seen (Option Bytes)
  | .verify .. => Seen Unit
  | .rekey .. => Seen (Option Bytes)
  | .again .. => Seen Unit

structure Site (K SK : Type) where
  keys : List (Bytes × SK × K) := []
  pw : Option (PMF Bytes × Bytes) := none
  cache : List (Bytes × Bytes) := []
  quota : Quota := fun _ => (0, 0)
  opened : List Opened := []
  /-- The requests that the service evaluated, and those that the web server made on the password. -/
  (asked mine : List Ask := [])
  /-- The keys and tags of stolen records and of checks against records that the adversary names. -/
  exposed : List (Bytes × Bytes) := []
  /-- Corrupt keys, with the adversary's hash queries since. -/
  corrupt : List (Bytes × ℕ) := []
  /-- Tenants and accounts with the records and data keys that the web server made for them. -/
  made : List (Bytes × Bytes × Bytes × Bytes) := []
  /-- The service answered, and an enrolment failed or a check against such a record did not give the
  data key. -/
  failed : Bool := false

namespace Site
/-- The web server's result, if it got that far. -/
def result {α} (r : Seen α) : Option (Except Err α) := r.toOption.bind (·.2.toOption.map Prod.snd)
def shown {α β} (f : α → β) (r : Seen α) : Seen β := r.map (Prod.map id (·.map (Prod.map id (·.map f))))

end Site

end Sylvanite.Pw.Harden
