import Sylvanite.Spec.Passwords.YardQuota
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Impl.Pw.Defs
/-! With a weakened rule, a new handle at each move, one enrolment exposes two tags. -/
namespace Sylvanite.Witness.PwYardQuota
open Final Pw Pw.Yard Pw.Web Pw.Harden
open Impl.Pw (exec)
local instance : Raid.Channel := .closed

/-- A constant hash function, a counter for coins, and an OPRF with empty messages. -/
def ans : ∀ q : Call Unit Unit ℕ, ℕ → q.Ans × ℕ
  | .block _, n => (fun _ => 0, n)
  | .rand k, n => (List.replicate k (BitVec.ofNat 8 n), n + 1)
  | .hard .., n => ([], n)
  | .oprf (.blind ..), n => (some ([], ()), n)
  | .oprf (.finalize ..), n => (some [], n)
  | .oprf (.evaluate ..), n => (some [], n)
  | .oprf (.validate ..), n => (some (), n)
  | .oprf .gen, n => (some (n, [], [BitVec.ofNat 8 n]), n + 1)
  | .oprf (.corrupt _), n => ([], n)

def shape : Bytes → Option Shape := fun _ => some ⟨true, 0, 0, 0⟩
def rates : Rate × Rate := (⟨9, 1⟩, ⟨9, 1⟩)
def desk : Desk := { rate := ⟨1, 1⟩, now := 0, ledger := List.replicate 4 (some 0), get := .works, swap := .works, faults := [] }
def cfg (k : ℕ) (older : List ℕ) : Cfg := ⟨[], k, older, ⟨19456, 2, 1⟩, List.replicate 32 1⟩
def reply (j : ℕ) : Op := .answer desk j (.service ⟨[0, 1], 0, false, fun _ => true⟩) false

/-- Enrol, steal, log in under a newer key, move, steal. -/
def calls : List Op := [.key, .key, .enrol (cfg 0 []) desk [] none, reply 0, .steal [],
  .check (cfg 1 [0]) desk [] none, reply 1, .renew (cfg 1 [0]) desk 0, reply 2, .steal []]

/-- `old` forgets the handle of every renewal before each call. -/
noncomputable def run (old : Bool) : List Op → State Unit Unit ℕ × ℕ → Hon Unit Unit ℕ (State Unit Unit ℕ × ℕ)
  | [], s => pure s
  | q :: l, s => do
    let s := if old then ({ s.1 with renewals := s.1.renewals.map (·.map fun n => ({ n.1 with handle := none }, n.2)) }, s.2) else s
    run old l (← (overdrawing shape rates []).step q s).2

/-- The count, the exposed tags, the records stored, and whether the claims lapsed. -/
noncomputable def result (old : Bool) : Option (ℕ × ℕ × ℕ × Bool) :=
  (exec ans (run old calls ({ book.pw := some (.pure [7], [7]) }, 0)) 0).map fun o =>
    (o.1.2, (o.1.1.book.exposed.map (·.2)).dedup.length, o.1.1.past.length, o.1.1.book.lost)

theorem moves_overdraw : result true = some (1, 2, 2, false) ∧ result false = some (1, 1, 2, false) := by
  decide +kernel

end Sylvanite.Witness.PwYardQuota
